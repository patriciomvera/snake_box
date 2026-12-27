import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14440 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 972867686445547556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040452263) (lf 1099008066820260036) (lf 8486457120597125791768)) (node (lf 1433759) (lf 3959775259) (lf 2007221) (lf 105564659515436)) (node (lf 1261056275853262856) (lf 44535388872717) (lf 3359067) (lf 131953610063926)) (node (lf 11611185285) (lf 66526963769429) (lf 1026919680415924276) (lf 123159530176596))) (node (node (node (lf 4630618117) (lf 972891881070067792) (lf 4630618117) (lf 4630618117)) (lf 8855301943827497320592) (lf 66528037642341) (lf 8264952078723155656732)) (node (lf 14027202705) (lf 12953575583) (lf 206716307161176) (lf 8265096202707324796972)) (node (lf 10537312397) (lf 16040714443) (lf 3457383) (lf 105560230330426)) (node (lf 12282355879) (lf 999920078253801626) (lf 1080969473014235200) (lf 125359358771296))) (node (node (lf 1630343) (lf 1098977826827436180) (lf 16175194319) (lf 85767678803996)) (node (lf 99516071190675) (lf 14161633475) (lf 3482023) (lf 123157382692916)) (node (lf 15100780689) (lf 1080987069898670224) (lf 3424633) (lf 112163071557696)) (node (lf 101166882259080) (lf 12913153249393488019486) (lf 8486204919017992585240) (lf 1080980466318360660))) (node (node (lf 81000834017446539126980612) (lf 101717107974297) (lf 974931) (lf 10469851164)) (node (lf 7822122132367603810436) (lf 12027664488512300269574) (lf 3211569) (lf 12214288438)) (node (lf 15235063971) (lf 119311307415701) (lf 819749699509993516) (lf 105560230510656)) (node (lf 130303739076749) (lf 15101272273) (lf 83569997725720) (lf 828747003898052630)))) (node (node (node (node (lf 1597573) (lf 7969786166841337839658) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 1099008066820014244) (lf 6715389547731715719196)) (node (lf 1140957193) (lf 483357) (lf 8121147447) (lf 864785693569187884)) (node (lf 14563877013) (lf 8117504253868195217548) (lf 3490139) (lf 8412670160794827784246)) (node (lf 15369281669) (lf 123709622493337) (lf 100064886734902) (lf 131955623329876))) (node (node (node (lf 13221568645) (lf 936856481612562500) (lf 13221568645) (lf 13221568645)) (lf 3959873587) (lf 16175177957) (lf 819740897981153308)) (node (lf 10403094675) (lf 1581121) (lf 1121531563521802424) (lf 1008905279020417076)) (node (lf 1302679) (lf 1712209) (lf 3408241) (lf 14630469690)) (node (lf 11879637157) (lf 14832853197) (lf 1138774) (lf 126459138850916))) (node (node (lf 684626317392527492) (lf 105015777091751) (lf 1080995317645164718) (lf 864776896133988380)) (node (lf 117110136283283) (lf 11953940561512599404548) (lf 3195149) (lf 131953475846196)) (node (lf 15101075601) (lf 6107603027) (lf 3539321) (lf 123158187999296)) (node (lf 783720904639398026) (lf 15101321375) (lf 94568200896536) (lf 7305586267904576503816))) (node (node (lf 112711552966797) (lf 16711622839) (lf 2007251) (lf 7084360466799689891884)) (node (lf 1237015) (lf 1663051) (lf 3547567) (lf 7527136373262611120182)) (node (lf 12013887651) (lf 9003002017000365523092) (lf 11543863340) (lf 9150620994035402981440)) (node (lf 1062944631225090188) (lf 7181492323) (lf 864774698452910104) (lf 7969885235038023893014)))) (node (node (node (node (lf 1597587) (lf 972870984980430890) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 1108016365720846502) (lf 774704903586414620)) (node (lf 9731940489) (lf 434221) (lf 16712130791) (lf 119858310889516)) (node (lf 120407060603027) (lf 8707854109071898083468) (lf 3440993) (lf 100062672371766)) (node (lf 125906229436549) (lf 136354006204568) (lf 116557561364538) (lf 15435874390))) (node (node (node (lf 13221798021) (lf 8781623065464292442182) (lf 13221798021) (lf 13221798021)) (lf 12282388643) (lf 15906676909) (lf 7822239228152575868956)) (node (lf 12013756563) (lf 106115624272048) (lf 16040845503) (lf 864790090273521716)) (node (lf 14966579355) (lf 123709085573325) (lf 3359091) (lf 868410)) (node (lf 11879637129) (lf 15101304989) (lf 1138794) (lf 15435907174))) (node (node (lf 614411) (lf 7010591510958326464662) (lf 1657386792662138960) (lf 8855301932278463594524)) (node (lf 99516071190661) (lf 125908377247941) (lf 3162383) (lf 8265096207105371308084)) (node (lf 1008911880251736208) (lf 14295916691) (lf 3383707) (lf 131954281152576)) (node (lf 26941055131685) (lf 1843297) (lf 7084360455804573614104) (lf 7969759128750899150860))) (node (node (lf 81605370723245044590002182) (lf 12416622745) (lf 2023603) (lf 100067101294636)) (node (lf 100615985504407) (lf 120410416455883) (lf 3162443) (lf 8412580088802280210486)) (node (lf 10773132750418740527108) (lf 103367511432038939215151126) (lf 981879286095626284) (lf 119860458373196)) (node (lf 3288719399) (lf 15504007363) (lf 10201251864) (lf 972862188887408666)))) (node (node (node (node (lf 1409359877) (lf 972874283515314224) (lf 1409359877) (lf 1409359877)) (lf 132503030833297) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 11879456905) (lf 35738356244535) (lf 16577781943) (lf 11543593004)) (node (lf 981871590588432522) (lf 14027448523) (lf 3391845) (lf 954868679756480570)) (node (lf 56628540203047) (lf 1558295504352788506) (lf 136348770959418) (lf 125358956118106))) (node (node (node (lf 581639) (lf 1071975465952804952) (lf 581639) (lf 581639)) (lf 1387137825643986964) (lf 62129856929895) (lf 819740901202378780)) (node (lf 46731190542357) (lf 13356277955) (lf 15973728446) (lf 112162266251316)) (node (lf 15100797085) (lf 132506252353681) (lf 3506547) (lf 7114244154)) (node (lf 101166882275492) (lf 1826911) (lf 6346382606463792283672) (lf 136355548954736))) (node (node (lf 1663115) (lf 9076653869361651826838) (lf 1085498367919390896) (lf 119857237147676)) (node (lf 117108525670533) (lf 1026937276964839618) (lf 3227941) (lf 1080962874132316212)) (node (lf 2617548835) (lf 1531270608053633044) (lf 774704907143184412) (lf 8412670166292385923136)) (node (lf 24741897609229) (lf 193520556769360) (lf 864774695634288664) (lf 972878683977744396))) (node (node (lf 1695889) (lf 16711622809) (lf 1108019663920054450) (lf 954857684640153644)) (node (lf 819742003801809030) (lf 981897982089117834) (lf 3424597) (lf 12214517814)) (node (lf 99517413499043) (lf 48934106603545) (lf 98965375107124) (lf 131955086458956)) (node (lf 11745452199) (lf 1603338648727339044) (lf 131951596797976) (lf 7969876235535350530084))))) (node (node (node (node (node (lf 1138821) (lf 972878685722574886) (lf 1138821) (lf 1138821)) (lf 16040583343) (lf 1099008066820260004) (lf 8855392002071987912728)) (node (lf 1695903) (lf 532539) (lf 2023543) (lf 7822284272944942678060)) (node (lf 10268893333) (lf 130305886871749) (lf 3391835) (lf 136351656640566)) (node (lf 15369347237) (lf 66526426865689) (lf 98965375500340) (lf 125358553464916))) (node (node (node (lf 9463472261) (lf 118759604682840) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 1630363545429098570) (lf 8486313007608072929308)) (node (lf 1543675923) (lf 12819292335) (lf 206716307046488) (lf 100067638165556)) (node (lf 990878240020267148) (lf 14966972615) (lf 3391851) (lf 13690830906)) (node (lf 15503646887) (lf 990912328639266970) (lf 1116998270033264704) (lf 126458870415456))) (node (node (lf 1188959098322862084) (lf 1098979476296204436) (lf 16175194287) (lf 1026906483658801180)) (node (lf 117108257235091) (lf 15235375299) (lf 3514795) (lf 125356405981236)) (node (lf 15101075613) (lf 1080987069898653840) (lf 3449251) (lf 116561118134336)) (node (lf 1400875) (lf 123710025195727) (lf 6641602569237720039448) (lf 1117009263874195540))) (node (node (lf 95118293082253) (lf 12953526455) (lf 811091) (lf 131951865233436)) (node (lf 7822230220957885309074) (lf 12027736546106338197510) (lf 3522869) (lf 100061329965110)) (node (lf 11476983971) (lf 121510330671253) (lf 94567328596012) (lf 1116998268757917760)) (node (lf 792728653582860428) (lf 1013431976714764496) (lf 105563317338136) (lf 7969732112650693017622)))) (node (node (node (node (lf 1204363) (lf 7453367404769078444074) (lf 1204363) (lf 1204363)) (lf 11879702701) (lf 1892455) (lf 7084324429206577840156)) (node (lf 3288473613) (lf 532533) (lf 7986798647) (lf 112161729380396)) (node (lf 14564139161) (lf 8707800064226900869260) (lf 3318163) (lf 954863183674900534)) (node (lf 99517413499013) (lf 136354476007636) (lf 12214919222) (lf 136353669906516))) (node (node (node (lf 10000375941) (lf 972885278631592004) (lf 10000375941) (lf 10000375941)) (lf 12282405043) (lf 16175177933) (lf 7084369465202851627036)) (node (lf 12013707411) (lf 12953575609) (lf 1941725) (lf 98963160514612)) (node (lf 1564831) (lf 62128917192781) (lf 3441009) (lf 15033172026)) (node (lf 12416508069) (lf 14832853149) (lf 15033491552) (lf 15301689444))) (node (node (lf 106507) (lf 105015777091735) (lf 1974385) (lf 8412580074508629049372)) (node (lf 86321931657349) (lf 117111747289283) (lf 3244301) (lf 136351522422836)) (node (lf 864778000343957648) (lf 6107619411) (lf 3187075) (lf 125357211287616)) (node (lf 95669055742090) (lf 14967070927) (lf 7822194189957278826520) (lf 7969885227341442498568))) (node (node (lf 6346382602072256233604) (lf 12953526453) (lf 2007219) (lf 98967589650476)) (node (lf 47832447000599) (lf 50033081294923) (lf 3227973) (lf 7822284278442500816950)) (node (lf 15235113123) (lf 9003002018649834291348) (lf 918828891312324652) (lf 9150666030031676768320)) (node (lf 1062946280693858444) (lf 15504023779) (lf 9150449835259330035736) (lf 7969930271034297679894)))) (node (node (node (node (lf 1597603) (lf 972878686393663536) (lf 1597603) (lf 1597603)) (lf 11879686289) (lf 1071983720075411622) (lf 8412490002516081475612)) (node (lf 1187981) (lf 434205) (lf 16712130743) (lf 123156845821996)) (node (lf 711654513434574986) (lf 5436465227) (lf 3490145) (lf 1008906379203444790)) (node (lf 8412526040113556504708) (lf 136354476007576) (lf 9328836666) (lf 868438))) (node (node (node (lf 73735) (lf 972888577166475338) (lf 73735) (lf 73735)) (lf 12282388627) (lf 15906480301) (lf 819740899860201500)) (node (lf 7748434236364146507923) (lf 4765294659) (lf 16510730462) (lf 8486367063997741006900)) (node (lf 12819095703) (lf 132505178595533) (lf 3391859) (lf 16107044922)) (node (lf 11879620745) (lf 14832804045) (lf 16107266160) (lf 131956831289446))) (node (node (lf 1155211) (lf 9076653869361651925158) (lf 1657386792662138928) (lf 112160655638556)) (node (lf 117108257235077) (lf 117111747289221) (lf 3293455) (lf 8486457135990288580660)) (node (lf 1008911880251703440) (lf 14698569875) (lf 774702708119928856) (lf 136352327729216)) (node (lf 3288703019) (lf 53332690018385) (lf 98966247473176) (lf 7969786150348663422988))) (node (node (lf 1187979) (lf 16711622837) (lf 1859795) (lf 819749695953223724)) (node (lf 6715326495144419672198) (lf 927853687049044106) (lf 3342673) (lf 864791191127326774)) (node (lf 10773348923200854310916) (lf 1777753) (lf 1008900883859898412) (lf 125358016593996)) (node (lf 3154468903) (lf 1876069) (lf 123155503644696) (lf 7969759141945038684196)))) (node (node (node (node (lf 2483101701) (lf 972881985465417790) (lf 2483101701) (lf 2483101701)) (lf 12953460881) (lf 62129454243941) (lf 7527082315773431414812)) (node (lf 14026940553) (lf 106115691372703) (lf 2039929) (lf 131952938975276)) (node (lf 1286173) (lf 14966989007) (lf 3424613) (lf 105558888153146)) (node (lf 10847144907794593103878) (lf 122610245066955) (lf 12886007872) (lf 126458467762266))) (node (node (lf 1122439) (lf 101716973625493) (lf 62129856897071) (lf 864776894657544220)) (node (lf 46732801155093) (lf 13624713411) (lf 135255903944894) (lf 116560312827956)) (node (lf 12953297049) (lf 1080987069898670284) (lf 3252619) (lf 1117018059967332410)) (node (lf 96768164659336) (lf 53332690034775) (lf 702645108646051864) (lf 954875276960628812))) (node (node (lf 1155085) (lf 9076653868811560468630) (lf 132507124760752) (lf 123155772080156)) (node (lf 117110136348821) (lf 954875284410613892) (lf 3309861) (lf 8486511179185817124916)) (node (lf 2886000675) (lf 1531272257522401300) (lf 85771235573788) (lf 9150539929242110165056)) (node (lf 3288703013) (lf 15101321437) (lf 10201022488) (lf 7969876222341210996748))) (node (node (lf 1302667) (lf 9150449853405433594008) (lf 2040053) (lf 94563771826220)) (node (lf 819742003734659206) (lf 1679437) (lf 3473749) (lf 125356540198966)) (node (lf 125905692565667) (lf 66526963769431) (lf 864790093830291508) (lf 136353133035596)) (node (lf 12819226795) (lf 1603338648727093284) (lf 136349643374616) (lf 7969885242734605287460))))) (node (node (node (node (node (lf 1204357) (lf 7969885243834116915238) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 1099004218327990436) (lf 9150539907251877609496)) (node (lf 1695919) (lf 483381) (lf 8121147495) (lf 864785692227010604)) (node (lf 10268893321) (lf 114912724033677) (lf 3440987) (lf 918834386655871030)) (node (lf 12148056197) (lf 66526963769369) (lf 1080962875944468532) (lf 126458065109076))) (node (node (node (lf 10000343173) (lf 882809987549134910) (lf 10000343173) (lf 10000343173)) (lf 3691421747) (lf 1630363545429098538) (lf 810733701947621404)) (node (lf 1812127763) (lf 12819292319) (lf 136905708437720) (lf 864790088797077556)) (node (lf 6375596055) (lf 16040714439) (lf 3441003) (lf 14227767354)) (node (lf 127005875298467) (lf 15101305051) (lf 13691347020) (lf 15033253984))) (node (node (lf 10268778629) (lf 34638307581975) (lf 16040911055) (lf 105563585773596)) (node (lf 99516339626131) (lf 1613893) (lf 3227913) (lf 126455917625396)) (node (lf 15100747921) (lf 1728595) (lf 3473785) (lf 12885606464)) (node (lf 58827831877675) (lf 15101321435) (lf 774702702684110872) (lf 9150593983432754987092))) (node (node (lf 95118293049477) (lf 106115288719513) (lf 1666396739890462770) (lf 136349911810076)) (node (lf 7822230218758660702340) (lf 113263053914246) (lf 3359031) (lf 100062672142390)) (node (lf 12013854883) (lf 9003002018649834406084) (lf 864785695783780396) (lf 8412724209487914467392)) (node (lf 1062946280693907620) (lf 6913040483) (lf 7822284261949826400280) (lf 972878684648833046)))) (node (node (node (node (lf 1335435) (lf 7969876238833885413418) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 65428391796839) (lf 94568469331996)) (node (lf 5435957261) (lf 532525) (lf 7986667575) (lf 116559775957036)) (node (lf 7969822186296669536392) (lf 8707854109071898132620) (lf 3342687) (lf 1026920777310191670)) (node (lf 125906229502117) (lf 123159866671256) (lf 1105978) (lf 14630469718))) (node (node (node (lf 13221601413) (lf 7969903275824812474438) (lf 13221601413) (lf 13221601413)) (lf 12148170915) (lf 16175177901) (lf 100066027552796)) (node (lf 14161191059) (lf 12953575601) (lf 16376496348) (lf 105565196386356)) (node (lf 1826975) (lf 12396644407632502292496) (lf 3457393) (lf 15301640250)) (node (lf 11208532105) (lf 15101305045) (lf 15301959780) (lf 131956697071716))) (node (node (lf 221195) (lf 105015642841255) (lf 62129856913489) (lf 8486367050803601473564)) (node (lf 99516339658901) (lf 125907840311491) (lf 3293453) (lf 7822338320538517733428)) (node (lf 1008893188419813520) (lf 14698586323) (lf 3219847) (lf 126456722931776)) (node (lf 95668988559498) (lf 14967070879) (lf 774702704563159064) (lf 972852293282758664))) (node (node (lf 7526974222789667537028) (lf 106115288703129) (lf 2023651) (lf 819749694074175532)) (node (lf 84023517438318590189256710) (lf 58829979623499) (lf 3211591) (lf 864791189785149494)) (node (lf 8338730055520019054755) (lf 52232775720983) (lf 954857688331354156) (lf 116561923440716)) (node (lf 1433647) (lf 15369789635) (lf 112160387203096) (lf 972859989864153110)))) (node (node (node (node (lf 7158066364012550996100) (lf 7969876242132420296752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16174686381) (lf 1108012517094375590) (lf 810733698726395932)) (node (lf 14026940557) (lf 368669) (lf 2023655) (lf 125355869110316)) (node (lf 981871590655615114) (lf 5436465223) (lf 3514795) (lf 1026920777712959542)) (node (lf 1368103) (lf 1558297154224275530) (lf 119856096297018) (lf 16107044950))) (node (node (node (lf 188423) (lf 972891875701358672) (lf 188423) (lf 188423)) (lf 819754100241744018) (lf 1080994217999302828) (lf 8264961085922410414108)) (node (lf 1220629) (lf 5033730115) (lf 16510730430) (lf 864790091615698996)) (node (lf 14966579351) (lf 132506252353741) (lf 3424627) (lf 16643981370)) (node (lf 12416589961) (lf 14832803997) (lf 16644104312) (lf 136354877866086))) (node (node (lf 1269899) (lf 9076653869361651925142) (lf 132507124990160) (lf 116558702215196)) (node (lf 117110136316053) (lf 125907840311429) (lf 3326231) (lf 8855392017465150701620)) (node (lf 1008911880117485712) (lf 1531272257522516036) (lf 83572212318232) (lf 954868679890862144)) (node (lf 26941055131661) (lf 1585320401457315920) (lf 8486313005409049673752) (lf 882806691430170636))) (node (node (lf 1302673) (lf 12953526425) (lf 1859763) (lf 864785690750566444)) (node (lf 711652314142883974) (lf 981897982156300426) (lf 3375445) (lf 112162400469046)) (node (lf 12148056227) (lf 53332287348821) (lf 1116987274916986924) (lf 126457528238156)) (node (lf 12819243183) (lf 57731139018789) (lf 125354526933016) (lf 7969786163542802956324)))) (node (node (node (node (lf 4630585349) (lf 909834889216999492) (lf 4630585349) (lf 4630585349)) (lf 16174817457) (lf 66527500755045) (lf 810733700605444124)) (node (lf 1450129) (lf 12953575607) (lf 1693419988264484952) (lf 136350985551916)) (node (lf 1946378261) (lf 16040730831) (lf 3457381) (lf 1008911876090232890)) (node (lf 12282290339) (lf 999920078253867210) (lf 12886040640) (lf 14630600794))) (node (node (lf 1237127) (lf 1098979476296319140) (lf 61030076833839) (lf 10469457948)) (node (lf 46732801187861) (lf 14161584323) (lf 3227907) (lf 12080300084)) (node (lf 15100780697) (lf 1008921229322190992) (lf 3375481) (lf 1117019159478976570)) (node (lf 101166211170440) (lf 53332690034719) (lf 7084252369413516525592) (lf 1026937269984608340))) (node (node (lf 80999653353768227677749252) (lf 106115288719541) (lf 132506990543024) (lf 125354795368476)) (node (lf 117110136283269) (lf 1026932878448541828) (lf 3309863) (lf 8855446060660679245876)) (node (lf 11476967587) (lf 119311307530389) (lf 10470088732) (lf 1008911876090413120)) (node (lf 26941055082509) (lf 15101321433) (lf 954846689523875864) (lf 972854492306014220))) (node (node (lf 1695883) (lf 4228341787) (lf 2007269) (lf 1026915279751823404)) (node (lf 48929945346069) (lf 44535388921925) (lf 3490133) (lf 126456051843126)) (node (lf 125906229436579) (lf 53332287348761) (lf 12080701492) (lf 14227783764)) (node (lf 16040452267) (lf 130307497681093) (lf 7822338305145354944536) (lf 7969930278730879074340))))) (node (node (node (node (node (lf 1335429) (lf 972868785957175334) (lf 1335429) (lf 1335429)) (lf 62126769446957) (lf 9003074083391570215076) (lf 6641602571436743295004)) (node (lf 7600842271574581133446) (lf 483373) (lf 8121147479) (lf 8412580083304722071596)) (node (lf 10268876937) (lf 130305886822541) (lf 3473755) (lf 954863182332723254)) (node (lf 15369412773) (lf 136904298930389) (lf 1116991672963498036) (lf 14227947604))) (node (node (node (lf 11074084997) (lf 7969930296323065118788) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 1630361895557480490) (lf 8855247889082935050268)) (node (lf 10134659219) (lf 864796144030826654) (lf 136905708437688) (lf 12080070708)) (node (lf 1302683) (lf 16040845519) (lf 3457387) (lf 704570)) (node (lf 8486322024707295297670) (lf 14832853205) (lf 14228217940) (lf 136354475212896))) (node (node (lf 10268844169) (lf 11437512784544503578646) (lf 16040911023) (lf 7822284264148849655836)) (node (lf 117108525670547) (lf 55531042086981) (lf 3178765) (lf 12080463924)) (node (lf 15101075609) (lf 5839167571) (lf 3506553) (lf 119859653066816)) (node (lf 90067113590792198824411146) (lf 15101321423) (lf 7084324427007554584600) (lf 1103500669115629636))) (node (node (lf 112711552835717) (lf 12416639129) (lf 2023669) (lf 8486457122796149047324)) (node (lf 7822230220957885309060) (lf 126457193447558) (lf 3350935) (lf 105565330604086)) (node (lf 15235080355) (lf 9003002018649834406036) (lf 11543830572) (lf 9150611986836148224064)) (node (lf 1062946280693907596) (lf 7181475939) (lf 864774697110732824) (lf 882787997316579350)))) (node (node (node (node (lf 1335443) (lf 7969885246033140170794) (lf 1335443) (lf 1335443)) (lf 16174686383) (lf 108203214782563847118798886) (lf 7822194192156302082076)) (node (lf 5435957257) (lf 532509) (lf 2040055) (lf 11543429164)) (node (lf 50031738724379) (lf 8707854107422429315212) (lf 3408225) (lf 1035927976699150390)) (node (lf 125905692565637) (lf 1117015867454554264) (lf 1138746) (lf 15033172054))) (node (node (node (lf 13221666949) (lf 972886378143219782) (lf 13221666949) (lf 13221666949)) (lf 12148170899) (lf 15906676941) (lf 7527091322972686172188)) (node (lf 10403111059) (lf 12953526449) (lf 16577847487) (lf 7822284277342989189172)) (node (lf 10671579287) (lf 12396716465226540220432) (lf 3482023) (lf 15435874362)) (node (lf 12416589991) (lf 15101305037) (lf 15436177510) (lf 136354743648356))) (node (node (lf 352267) (lf 105015642742935) (lf 62129454063665) (lf 864776897476165660)) (node (lf 117108525703317) (lf 125908377182403) (lf 3326221) (lf 918833285802065972)) (node (lf 1008911880251736216) (lf 14295916739) (lf 3416479) (lf 12885770304)) (node (lf 1417261) (lf 1008928926708908190) (lf 810731499703140376) (lf 7969732107153134878732))) (node (node (lf 7527046280383705464964) (lf 136902151184565) (lf 2023635) (lf 7084369473998944649260)) (node (lf 100615582834835) (lf 99739700883462732043010058) (lf 3227975) (lf 8265006136212335362102)) (node (lf 1351717) (lf 52232641372183) (lf 94567328825388) (lf 13690912844)) (node (lf 3288719403) (lf 15369789603) (lf 116558433779736) (lf 882790196339834906)))) (node (node (node (node (lf 872488965) (lf 7969885249331675054128) (lf 872488965) (lf 872488965)) (lf 132504104607917) (lf 1108016365720617126) (lf 7084360458003596869660)) (node (lf 1187977) (lf 1564735) (lf 2023607) (lf 126455380754476)) (node (lf 981870491076804746) (lf 6376005711) (lf 3375461) (lf 12885426234)) (node (lf 56628540137507) (lf 1558297154224275482) (lf 123154631229498) (lf 16643981398))) (node (node (node (lf 319495) (lf 999917871512141912) (lf 319495) (lf 319495)) (lf 1482805) (lf 1957999) (lf 8412535038512355262492)) (node (lf 29139004497941) (lf 5033746499) (lf 16510599358) (lf 8855301945472603127860)) (node (lf 14966841503) (lf 132505178579089) (lf 3473779) (lf 116554004594746)) (node (lf 828759099600830600) (lf 14832738461) (lf 16644137080) (lf 16643981418))) (node (node (lf 1400971) (lf 9076626847213796245654) (lf 132507124990128) (lf 10469687324)) (node (lf 99516339626117) (lf 125908377182341) (lf 3490073) (lf 1008905279020646452)) (node (lf 1335331) (lf 1531272257522515988) (lf 10201653272) (lf 8265096213702441074752)) (node (lf 3020251173) (lf 193520556818520) (lf 819738702179123224) (lf 909828289194442764))) (node (node (lf 1433745) (lf 16711688377) (lf 1728691) (lf 11543199788)) (node (lf 819738705199775878) (lf 981896882577490058) (lf 3391829) (lf 116560447045686)) (node (lf 15369281699) (lf 66526426882133) (lf 819754097556504628) (lf 13691076684)) (node (lf 16040468655) (lf 1603338648727339076) (lf 126454038577176) (lf 972878685588357156)))) (node (node (node (node (lf 2483134469) (lf 936859785516154954) (lf 2483134469) (lf 2483134469)) (lf 16174686353) (lf 66528037642343) (lf 8043591149838238384156)) (node (lf 1712273) (lf 12953575599) (lf 206716307161192) (lf 954857684774584364)) (node (lf 10537361557) (lf 14966972619) (lf 3506533) (lf 1026926274868150330)) (node (lf 15503515811) (lf 999920078253867162) (lf 1026926277485690944) (lf 136354072559706))) (node (node (lf 1368199) (lf 1098979476296319124) (lf 16175194343) (lf 954848888547131420)) (node (lf 86321931657363) (lf 15235326147) (lf 3318163) (lf 119858847760436)) (node (lf 12953297041) (lf 1080978823360118928) (lf 3408249) (lf 1117024657037197370)) (node (lf 101166882275464) (lf 53332690001951) (lf 85772107743256) (lf 1035944469373567060))) (node (node (lf 81000833945388945089052676) (lf 12416639157) (lf 974947) (lf 126454307012636)) (node (lf 6641530511650192507012) (lf 1026937276964839556) (lf 3244331) (lf 864791188308705334)) (node (lf 12013838499) (lf 117112149942421) (lf 810742500255236140) (lf 1026926274868330560)) (node (lf 97318390292645) (lf 15101321425) (lf 83568655548440) (lf 972878684514615316))) (node (node (lf 1695879) (lf 3959840795) (lf 2007253) (lf 94565114003500)) (node (lf 1261056275853262868) (lf 44535388921869) (lf 3408215) (lf 12214681654)) (node (lf 12148121765) (lf 66526426882073) (lf 12080734260) (lf 119860995244116)) (node (lf 12819226791) (lf 125909316706469) (lf 8412670144302153367576) (lf 8191327236412815376420))))))
set_option maxRecDepth 524288 in
private def p14440 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ec2c08583119a15c402a85530aee156408787e101d615ba2bbc05300aa048c06d85768b07160402980550512156406781228b030ed42a4c2890ab108e613b88c111aa08e42a4826b0aef0a142af455b80b201541a28349074615c2186c42b0619152610882af00a6015c0f381e30862152413582850b0915260b7826b0ab6152429f8519050a160c46385808ab712242bb4549893e138e21085ac8477060c0f1423991aa158c13b88c10b1208e411d855a855f014c02b8217119108ee13588be8473050c465859702de0abc05a823b0af2089411c84e30a92213c13a8554855f014c02b805502460abc25581e691ab0a1c13582910af10c3602c8053066a0c32469c3e707f10e8602c8055078a0e82468c4750481233602c8055074e2332123c48d048d230646085988aeb0a1c2ba48cf87ce07141768426918309ac46048cd869a0e8a465c05300ae0abc0f148c9885a079a463c3e708420fe2462c17f03d1230e1a0830c8aef0a142bb48c1850a161a07dc00b00f603ea45fc2930af105a60b4816b08f105c60ac817081a309b4068824287a70f4c1e048bd8256021a45dc09d025a021a45cc12b03ea0ab415348b788421eca45ac41f083a1eb2459c349072d22c63a9828d0d3922be21083fb115b212424f48ab907e06ea454c8790849229e22984c10a89229629f84f706ad228e2b2828b0abd02c60588870914318fc14787188a230dd4288489f87ca0fe244ec27710b1039e0bf823c81c7039c00280e28a1f140c28783d691370d341b2489987ee13c6278852485bf10a422e42d985b2002416f489788ea101a44ac3a7069a0d9a449c4f70a320fdc231835491230d341b4488f831a0902446c1870485222e168840691131204256488787de0052442c3ef07da005210cc38106aa0b14188832907b1083610682189107110c22081388283110c0434139828204e4043488181b6090243fc0cf06cd21f60c3823c90f709ac12148798a5a149243bc211056115461f3842687330d241cc44ed805a01b2264c4c909d9153e011806c8a9710cc187411f8152049c08f81128a870234010830100c104ce09980f48a770ed425645398a2a14141ca4535888212ca298c22b047914be01e854e8a4f10b40f4451b83ea04dc25e43f581320122177c0e101ce02ac11e42e185660b82171c01305b905ce1fa8172857f0afc153415f82be064a013c02700910afe10184b2857b0acc17142598a020e52045c2bf057a11e202ec1f10116007c0ee805c84a3027c19e419b84a211c412c405d8096017201bc0370335010e019804280c3012c03042e380720b8a170c03905c103b601a80ec80a30144177405f8096017a28ac5430a6913c62a1851a89b314ec26c40718a9601c2274c54b09e1138e27484e28a27145428945098a2a142227ec51509f9148629785268a3b14bc290450d8a5e1472285c5510a61139e273850c89e7139c27944db8a16136a232c53908c914de29b84648a6314c423241c980ae072242bc09f10ad01be029806e880711f4201424189020902179c05905e50bde02c82f6834f00fc0d341cd80ae07320e5c05703950d9e23f836681e700f407940fb807a03ea036c05300d903d601e80f4880311f4200440988fa1022202c47d0809101e23e840686d711fc1b5436588fe0d921b4c47f06d108fe240823e84871204121423d890208f2254c47b0951044e02a8112822f015408b42e780820b9a41fc03f107d21d605380f7807a03da07cc129007a03e2439c43303c9212e011803b10e5153e094808689a3015c42540498076012225ec0a106370c6c0434001800212f426544bf841e021a17ac05905e9086610c808685f3016417c44bd8a7612f2038c4d100e1066e25f819a8a67153c299846490db00f409a80f489d714ec27541f980ae07e20e3c04f038d1aae14582830d5507e60b181f9039915361a4838310d9130e26184fc8a830cec1eb45038a9e140a296c5430a8113de2a784f68a4706a4129406b812601aa277c31d010d131629d84c48993153426444e188ca148c28b42098a7613ba0b0c02502c1017602e820909921534270406b80a60484035411580aa0452291c5510a61137602b852c89a7153c29144bf89ba01c425f84d28a5b07ec0e5411980aa02bc08c406b805601aa260c4c10a5921ce048804890bb061c42e487180aa04620b3c43f096905960b2816708f121be24784a788f609dc25346138512184a436c35710d713f425084c38986151a434c481045608fa343c687050619f2433c47b094d129623d84a48a230f5c1a3851109f20d5a272c55109c9091e07582468a6b14d423244f98a8613e226bc4c309ad219627a85018aa214021b8c48d06fa03ac1b841c983f207221a1c3d5067715042a1851080f30cec03c834290c711f420084ab06c921861a3835490bf001400882da90bb1204135823c85cb010417241618076025c083804880ff01f403f801482bf057c0b0847882ab04b41e7414f82aa01d40a7485b886612b242cc47b091e12a242bc3df06360d0242ac09d0441214e240818708110f6e1ed84ac90a306440be8014909f12241c284a0909b0edc256484b83fa072a424c53f0a33153c28c484785da0e62422c48706fe1282421c489094121061a78351002920fe0b181f9034d20f61dd834b072920ee3a2837b0e91) (q (ReplayFast.packedGroup 6 0x266e201847504792666201847507da0fbc12080c50029265e116822f002926561678994846308c44cb433d863a0cf24cbc2330029265606d89938b06090411680148bcf17942f34991876a210400a80c706cd263e06682428ec71d0c1c08748815b12c409a819a815702ac05684788a970edc2a5475b87560e723aac18303d117ae1d884ac8bcf17ac3ad45e58bca0ddc2f283830bcd12a61b984a88bcb1d541bf85e486f31e2c2fd83790f2d17ae3b183790bd5263614886c88b9b26341bb83830b99263634f837f0b95262e3c383770f252626148857c930f070c1748426930b0f8c1e3813885cf0ae4173498387ce108a4c0c1bf004e06e24bfc0eb0fc925f60ba823c92f70b1c3bd40e5800603944a34979858e1dc2441c8830965074e20d843903a525de1da8366917f22fc423497589ea0d5a4b9c2cb06d125c621b84b290930e4c1b3417582ea061400a41d7887e20f422b851b08a9074e0e985290a32134c46981d7084913c624e884911a5076e28c84f711a6076c1ab4453886a12b212cc2590a2d076e05a816f0481074e1f3845303a6076c278842587ce10924b7c39912db22fc211496b925e24ec356492f851624ba4b4c0b506b5259e04582dc92cb09cc2b6460b858e182a4b1c0830679185e21b83b90c2d0f3e04281fd079e12e217ac31f05e925860c3840492bf035c0c8824092bb00b40914207840e114a4adc31f05e525661f58404894310a4204434386861282489c00700260b6a483c0290375230e0c4840891530b3420345f387020e0c2f947c59152127a3e1c05300b201cc03e88c28f1f1e3c48389130f1518163c78907129a18143e287c28f1f1e043d383770f1d255e07a819a92ab0fbc0bb840686f70dec35e495385ea0c7c190861692a30fa421c8424929f0c9c0aa494d870a0dec2f8494b80e601ec0a949498be60dfc3c7494780aa014c09149458912121c376493d876a24f41b249438246024c0a9431186220c3a2a9c47d0aa5250624c81a307d6104249fc1a5082b10542088325864a0b92495c5250a5a24aa49ec369019e0e4a49dc2910d0124e6424849c915b0fbc0bb84028cd322b42c4460b8b1215662ac851e8c0f181c14582930c15181e3348606926f0a2c3a04935858e224a48cc3af123124ce194845a910f102420182d5110d24c605d85be925f0a3433544bf843e12fa30bc48f0965182e148860a8c0f181c1468616925712144954669851e0a543344597883a165a496c54f03d51936145864c9257107424f4929858e2182493c18303c90c6618c83e2924b0a2430c492380b221041b283670576031c00a492188421b221ebc4210cc50c4617c831906210cee1eb833b0939226644c828b050a1c5a48fc069123b0e0410c84a292370e0424e853f0432146423183f902de1ada48cc33507c5245e10a81ea84330edc29f854709ee144c10c48e987d21214474487989fa147a20cc495083105ae0b5815d08051ace24288790b011946311828f0d65189e3288626922b14fc24f48b78a7e128a312c8b70c491946149828b0ca1244e1bd877c90d721ac1ad49118102054a35bc21103d5189e313828f0d6d063e16a818f080d243e28a8524921b0f8c0a3839089e313c41fc490b87021eba35ac53f09391a9631d86a48c4b189414786b49213123c25b490787020dd43cb427984f20e32482c12702a118ee1458293050a18ea45bc28b0526193a352c6a50c2b0a3c14186148d4b185c14486a491331ab414186a687bf107444c43d3862e0f4a0b8c3ad07bd006e00d81708627107445b41c986260722472c3b711c92236135888c92070cac1ea44c389862112248c491094d240614e88c690f321e425048ff864207f422448a1850a0a0c2e8464791420a0c14486468c930a0c144864891fb0eb41b348fb8bf6107c2fb48f9883610843da48b58f5e22d43d4454f8122153a0e4c2b505fa01420b1c163039123de1d888ea8f8b0de41be837f0f89226624283e51132127a474c8e9093d23d61d9836891e70ebc256435586920d5215bc4a30a8e144c1ec4001856e0002478c389029523be239836891db10a41f5840082b7121c250403782b600da475c42d095923a6285853c91cf0fac201441789022132209c41708da104a472c43300d20c42020c4950081124e1d384ac84d309a424948e388521002470c3e507ed237e1d4888891bb0a142c648db891e1292249c49310cd0106020803f087e105a46cc3ab0959235e218818d112e08f246ac48f04f2219a465c3eb0829231e24b84b491830c8416182f2917f148428348998a7e14641fb483d887e1f8624a84b28b2f121424e44a9892609a4254458987ce0fda1f0c497053a12da1efc34d07be0f841cf811f112916161f388990845160e11780c90481160621c83e90845079e219806903cd15de05a82428aeb15c407d457380a6015c218818d03d115c60298057042215be0bf81e2847305fc12140fb8b1e03ec11c857482cf12540b34239847215b624788668ad7124443340fb850e03ea186c3af0619158621b84b88ab711942acc4fd06a9154e21484ac8a930bb441e40fb8472158407d856d0aa615221d0c3a50741154e24481430ae6154c1a4855b075615c22a9c38100b2014c02a84a10a7e151c27b851306ae0d5405a83d902460edc2b5830105fa1f5a07dc5610472) (ReplayFast.packedGroup 6 0xac424984b4822f044c08b8131073902ee36186b9058e1aea05bc0bb016e02e405e85d4816f180405b86d28ad3125425b42bf857e12da2b2c27301cd158e216806e812722140c684e280db06344c9402b812600ac0364363831a12ac1b188970481157e138898e85ef0cac22842c385860bda0c0c42d0302245a107c20f134115564cb82408a9b2344202452f85a623d207fc4a301fe135c2a34527816a223a291c17f0a6113b621981ea83e708ac18d825d0a460ac206fc2830e8d0026008800901bd00de0f9803686c70b3c16b83631325138e218840688bb0ddc49443fb88e211bc06d899f04820b141fd431f8316037412043138862060c47342c1840622f215ec8b5062623e43dc401d803a010a12ac3150579023e04e852e8087023c02140f1863e0b02027c0f104a900de0278036843f087c22e809b03810f6e1428718870f10b410a89a286af0a0c33c430f851624ea0c9c8a10bb20a2c2e7414d878e14d20a5c135026202ca05dc5c10cce02ec3114107851e0a0c31e405585161b12029c28d051e1832001c1930006052c029830f0ad1014e0c984ed0006064c157881b00a9000e1ab856905220e1c0c98003029a16742bf80530aea09b410e81a3020e06fa1ecc21d03810e1e1ab8283051a158a130c0db04c10d5e46a819383261d542b482870b1d0c3e146859c84c30ed44a3423b84c208ac43e414d829a16b20c9c38709c616ca0a9c32b07b1052e10a823a80f70d1c1bb8356801710bc005405784be21a2029c8030ae9003602980571189002e1d982d1061d000e00185b3001615fc1c38421083e16b42d783eb0f92003202ac00d0295000e005807b00e6000c0a982af00aa052e2af82870af1015603d80730006054c157800d850a0a442b140038296002c0c9805500060f6c02980570a4d000e001800d0b45064e02a800b000600342a688c9032515360a5800b00a6015c0f183db91460a44146857a82970abc07d821d0006002c02a800d055e064c039804904c6070202ac055055e03ec214847d07b60f8202ac07b00e6052c21483b108fa12b2005c05500f601cc005814b02a60ec44a380db0ae202d42a68555050e23542b2457180aa002c03d807302a6052c1d88947016a036c2a6857105060e1c2cf84210b4115c602a807b00e6002c0a581530762251c06d8573016a15344d3855580aa002c03d807302a6052c1d88947016a036c141854d870e16442aa85950a9a121c2c9400b8aea0c6c12e89a900f6002c15681a912ad05361c3841d0b5d015603d807300aa0e840a6405587420152072c5cd051a179202ac05500b20eac1d1847708de01ec00580f5119a01cc0a980e50ae203ec12e829d04a9168e10a81928b330bb44b683948b0f10cc42643878b6e0e1c2c389650b31161e1c38575050625942d1456b84e615aa1c3c3870b0e0a142cc48d5842a2326029805711910e1e46a89ab10de01ec03981530762002c247838701c926ae437807b00e6052a3e1c42f0f8526a614e82b08eab10c402980570ea9269e14385648477014c02b823a8b6f09a42db4887885e221a4d2c42f080123be0bf898e90270ecc16888ef102524e649c858887870bc41e1839c934705fc0f244ed855e03ea270c4e107ed0c1618284ec9343110c22b47c587c2124c480439b87d210e420f87c480c7018c0f542f988fe14ea160c2c107360be243bc29d10ed1f6644986b485c7001c17147c9830610c42014493864e1f62019c033006a00e43e4406f88fe124a011c02300dd09661a483e7058e0fdc1768258933f0ed41b4453184be14c24cac449064e12da0fec1fd0399136e15084b6894b027c1f14387870e1292266c4db0999258e24484870df108d6002801105b9004e0098011046a022a4a1c1291285256e42581b6929b10b40f2431987860c641ce40c1932e0054060823e873f11cc1cf83a30586256a46ec0db1129206e0c3831a90070974434431b84ba14c2051c12506da028a09bc09b007604dc18d42459006091440d41998332103a43fc3b510fd15f646e857c9297088c28548a5914a127244dc42d042e115a445c1690399152e034854a831f10cc0c74813885e222a209c28b0c2905ee218817a86170e9c44d4309861612ac18440e1805e217c07042e5882610441f882e48de700bc16d422f845e08fa277c09f09dd1b9637288130de50fee0b783fa8dcb0a0c372491182920a820a2c1450281230e214840291770e2447e414188820502409c1430c720a2437247f7854212d425b82b10fb307dc45d42a185420a7c043405d90261fdc3ec805d10050c3e0298059061d06ae12a81ab04b521c6077825685ab10a416a88c2812312640d1841480df0244037481587da0b3c200480d8812100c1f682da901310a416b88c288db11d423682548feb087409f833c8fe7011c0df47db85ae26523e9c3b5128e033c4a5417b87de05ec201416b82d607323e8c07712211d6e093887083bb06444a641d98e860ddc3a241d5859e0d3c1b441d1901a20540ea87da81e703cc40487d303b21fd2079c0f303a207743e840f38f9e07543f9407580ea258a057c12f015e03ca076c72b07021c92051c0a301d90bce1d5835302220bcc4ad83a285e70eac3ad839f05e6044403f433d88ba0cf422b494d90a2265c4a6499d893208c423c494d818a08fa4a4c94d1291))) (q (q (ReplayFast.packedGroup 6 0x13f422e878c81470b640518119056a0a0c1758287050a0a2418b842108220acc34e4317858e125418b82ed04b309644688584862f00ec24a85b10f6e1b1c33081310dfe12242e081430f490bae163874f0ea60bb4210858504b20b8621b83b90fc10ad6141874b050e0a1434a86c3056705fc108826b048605840e0427d807612543f08493096e080c09c41198e621cb439487330e6a0d2421080350c15028e15e82eb062e0b1c05187b90f66167c3ca40a3858e028c3cf83df0f35028e16382b50692028c3d887b50c160e0414482b281470d24163889704fa1fbc05181190fcd0ad615a82830e8e0a0c3a782ed05c10c5e3cc87ab0f5e1eb43d4834905da10e435983e90af2242c1c1810f0f4217d409e865c85d71cc439687290e661cbc17682c705c310e42c2412592ca2262051c51f09fa145c280834907320d541cb835905d60db409280a309aa139c1e083d307a201e441441df8e5a077c39242c9926a22da0b9c2c702e50ab614182850e8209bc35c422385060a143a1826f0d75077e16387290e661cbc15688970446147c27e835506e622740ef8565113109f61f288e104fa145a15ac2830e9909f613f827d0a162094242848b053a1c0a159c65f02861e8a156c3490e5a1ccc39782c708360f9444b84e10a3e122c27e86e109520d5213cc72d0e6a1b8439584890b8109763bf879f0f3625e42cf878c84ab0a1444486ba848b0a14361421b8e660826143869a83e30a1c34b41ef83be07b614382830d01077e33b828d0e2d072601d87f7043609720d9c72f02e7167c393408f811e1c8a0b8c08d0e490566038872c82530a1c34540e9850e1a4204ec725050e1a32047c2830e810236141874280e30a0c3a5405b85121ca202cc8db04f215b2028c78b12f61eba025c03b078a0e84369803f878a12ca01ec03b12f900e61ba860c806f0e941e2837307c605c401ac72706ee1c92010c5870ced0076010804b062e150c180808d0996131c267820909d613a42798035003a00e4170825505660cb4197840b05920eec1df844b08360144038843b03da1fb4419883900b20c8447f808f102207bc40c401d807600d42a184cf09e6131c27484cb09d61364262808d06020c5c1948021058a016c3f4882f00060cb4197844d089e20c440b809d025207dc043801d06422014184882d02b21a2c15a81c90ff60b241de81df083600dc40740358a86133c27984cb09b21314263808d06020c5c010805b009600d4092803d00e200fc402801d862e20bc197844f102e06c400e87ca807f03a40f8881706520b141dc801d0f9606cc01f882f02b305640b9403f8ff61fe43e787e30ffa1ffc01ec36f05c100ee2cd803b0afa09bc3f2858c8077166c2ae81430b3600ec108803d04d626242b3403d9182155c01d859b055a23042d585b5070a00f401f819b0b160e4c01f803d048916362b382870b1923560c6843113352306460855c807715f42cd803f007609ac0df455d8aba0a242c648d1877225c2466c3470a65232606d888108ee267a462c0db110211dc1b348c18276166a3f2c59b007e00ec10887e48aef05bc2bb4891874e224245fc439040d22f622484b28b47107c2d142f988620be207fc37f01fd22d606d88028b47121421c85a289db01a427647e582fe06da122c2450fc9229e06d899f08ee08fa2cdc59b05061632451c42d1111228621c8450912f0f9420d83f68cfb00bc4ae4673890e122433982950c6509d613a8239027619f42bdc2870af521fe143869490fb18f443cc2950ced21de391832b0e6519f613680d5047221da321c67d052a190a43bc6770276213614a863c90370354136823890070ed41b546678872199c22847eb87161e3c41147d990820da23aac09d055a0882096c12d07c51b4e25b809f07c50e6e242839a8d430a2c36444c982c61374129435386a602ca170c2e10992150a333c2fd0845188e20e848512710ac615883810d250df614482950cf10286050834086eb25243d3837d0bf50ac61ba86a084bb2444158413187c20a7412e813082eb11dc1a7835102ea2202306c9490f2d0c460348433062117c60c185ef842a0bce25082df05e607aa2eac12b057d173e2a781e288d70af4411441192421b2a1e7c8c107390c6638f828f0c850b06238846b08ee222a0b4c2890cb9045e23a847108ee05a40fc81fd0821034e08b83a28187030c0698014813f027c1604315874a0c620ebc00f03ad01060208166810302041e742e1862a0b821e1c43311bd0c161d98972842f0e941e1412f84e223ba090c26310ed03f610b894c814703f4051402b824200aa08cc12f02310bce04a830483af001417940418082075a1e7c29f079d16561da892286f316541bc459f87ca10741bb859e8b830b1c1c087d88b6f0d1c10c45b3885a0be214cc299048d16be1db85528a83098c2b840ff81d603fa29ac0eb0fd5056e2a0815a87970f2c29a459f8b3e2182123c229048d0e261c4887e8b47229c24f431d858a25a2160c31d058116861bf897e8b3f21e41fb44c38172130c03d44a588620844493433f894a0cfc1f145958b2a0dfc1c1877c8b2b17bc1bb85f08b270a143354591853a0c3a0ffc1ff034d15ee144860c8af30bb445f842283e70a740f94571826212da1bac3750d1914ce114853286eb0dd43474493892a0f1c22284b28263) (ReplayFast.packedGroup 6 0x1b8424486690e610086010848f094e037a047c25d0c79010624785d512110086020808f004204242bd808f00420104084842b082e0baa084c677109a10ac20b82588083023c0b8808f0042037c0848145023a01041448658821304243c740418082074e144866482bb0a14365404182d209fc1a482af039e1204140842b0512077c330848907ce14cc29f85970082197a08ec08f00421ca439a811d021203b208ec15d0e56051408e863c82bb051431e842b075e222412e41458b0e119c10a84ed03ce0574096c1cd03fa07ec25a412985161b0a084c03b061a0ebc19a842b06e6246409683c7041a0de40a284588043023c0b88129011e0084399820908f6161c144866280430424094802103a60ab4175c2870b250ab609480210212074c156813b0af50ab613788590af6050c1c641d383a61cb212cc2910d4d074e398867703a612443974109804204a423d808f0b0e0964084827f850a2492084c08f025200841378859021209bc23d8587086605fc11c86b700ce0bba12cc47b0b0e18f412c825d85261a9a12cc47b086623cc39587290b0e18f4137885906e6047639383bb0a22047428788b28213042411c4021825211ec0478021050607b414485870c89008623d8717020e0a340104129811e04a40b8c725021f0a1c14282890d1a1aec08786548253023c0948170844f00ec14e8540825304a40f8c2230e6904a60ec8129050e0a1414484210d36104408783d683b31cb4210873282e3037c047817103b207c4111c287050a0a2434e86cb021e19920f8c08f01be05c40ec8287050a0a240f886910d7e043c32c41f185120a14143808f069207c43358619086601a40a1891d0d8107c60f881f3892e07ca0f8c48106920a2414381df045212240f886990af60f9c299850b0a7e145c24e88d30b9a05bc2af41f189120a24219858711e6198432d83e7070214cc35a41df8ce2161c31641d98e6a1ca41a481c50d4e0a4414986770c7a10cc034891d02861caa0e2c58f05021b842448731006a09ac2788577114905c6047872d02530a1c14282890d2a1b0c32e810f8902161a06fc08f01be043a08cc43300d207a206fc1ed0866037a087c08f01471c5c051843301fb0a3433b40e98ea210843a940df85060a2444c84170c89028e38b8899082e041a047c0a310de023c0b880a302b203a406f832f05061d3a074c729065e1cc2051c0a301d21dc4391876d021e1d0407e843f113604a207ec11906921dcc3bd877507ca1074242877701fa10dc480827f0de904662d28229044e1bd414086b881fb145428585250a2e109446981c3038a05bc07e868a821f0a0c39140e981460b6408c81d903be043c21f883d05ea07c444d80e883e320f41dc843f120207c43c3878b0dee0bb41f3822909120bac29c41f1907a0ee421f834903e21edc17683950a0e226c29082ac83e30d241638167053e20f41dc843f1202226c0e581f105da0f9c1ca880b0a0a07143388229091214520f8c89b050e1a62087c1df04ba077c08787870f161e1420e848503e2240437b822905d60f9c17685150a6e14942868427119e227c0e1868d02de03f20f8c78707ce0bb421b89830a4a0bac1118598821f0d2408787b70f6a0f9c0f88259086e1034480889b0e061a74114890f119d09661f382ed0b32260c1dc852507c21c0c114848b0a2907c61f38349058e162412c85170906125c28582290e05043e196841d0f62043c21b889b03e1043e1f382ed06920b1c2bc8983021e149432f84f902760d541c185f6865b0d241ac860b04b20ddc24b832d0f210d6616387b10b3e1e4a196c2c707ca12142cf84e104521be20efc7990f061eac0ef87a9087e226c43f41df85da0d243d783e9090a077c21b89010df608a429b8521084e071444d869483bf0bb42cc8423077214941f0851504521bea0ecc11901be046405181df011a0d240ec883d07720a0c3a7859d05da0e5428380410a4210b44678680855b233c34e41d9858e0a0c3a9874f0e9a076431141df80e204620b9c03b092e231c28d84b28233028c39687250e521cd416383490e620bb40b9872f107a00d41dc835510ca0e52051c03b0232028c3b887230eee0a0c3a0876d06921dcc1f385a5091e0a1c14282ad0ae21a2c35c8859053a0dcc37a822909221dd424582390a1602d44ba41198146077c08c8283050a1d1c19086be844714541dc822907c21bda08cc0a302320cb419781df044615b2197c2ed058e0d2446d837306aa13ec27a85210a02260c30b8394865b028c0ef8283050a1d3c363832184de15b208cc0a303be254c3c187ab00761e6417687ad0b5a123c141828505121d2c361865d04de0a042b886fb053e04643d48321092604e2190c7ad00f21e84195881e82330fa4245811883bf077c2b6849104e62262051c0a30ee21dec39187790eee1db43b98349062f0f9c21085a505060a143a086b905021bd4244853312290a0601d8497026109fe11488e8823310e41a4858112de149413f85148147028c392803b0efe1e1c3c1878b05da04643c2849505061d0c2d382850d7604c437b822909120a04175c34b0ef90a061f382ed0a6e119429085090aa20a0442341198f1224ac2c040a38232028c14182b50ea1096617682c704b10ad614382850d360acc36440a382320ad416380a30f3e1e7421085890a3e)) (q (ReplayFast.packedGroup 6 0x2372058c02101b60ed40f08123024e1d6c058812b0b050786010805701b60ed423f84ad03c221ea103c14300ad080e122872c83fb0eec19d41fb8d96174c1bf86bc83170ed423f836706ca036400982dc80af22644b2802100ae1f4c0c5889883eb19f416e41f184b219da0c5c05700420ed406d817506ce07bc097839282f30dec360415d89a2137425d4159837a06e401483f4815f02bc4a1405780ae2262046c15d0e69015e0ac802101b6098402b8179004215a425b84b9057a11c4241843707f6220428685190a8a14a40bf849f0ea61ee4103869c80af008406d813d052e062c04687330f7217e43ca88450a7a139412380570e01062e13080db02f30ed40ba83dd06cd023601080db00ae0232095c26101b60ed423f8587031605e44b3803a811b00841da847f095a098406d815902ea04ac04687e103ea10d2095c0db076a0da41628261060a0b4c0958125057e05bc24188af03e102362578203011a0afa0fac17f048211c425982bf0406020c22440a1814224c20f6c6c30526197201ac3b1006900ee01d87d883cf00ec3694175807605d2061c03b0185027e01d809e83bf00ec2b841dd807612fa036c03b00d9076601d836283a300ec2aa40938076024a0e5c03b1339071601d8884836700ec3e2417180760a820b3c03b09dd030601d80c0828300ec0a0415b807626620a4c03b03b9051601d8990827300ec4cb413180761f6a092c03b1325047601d8230821f00ec443410980761652076c03b027103a601d84bc817b00ec42840878076021a00ac03b002902ee01d884081730a3c32d40a3851e1952050c0bd0172174a02cc3bb02b5012e14786608083014c32282950d0100de3a9828f0cc900d601d8984804300d424784a7004200d402c83c504d2010201ac021006e012c1d4842b111200d413f802100960ea401b842b028a22241758034809700dc01a8021009602841d5828704aa10b4346404b8146012c01b80350af60abc0b4828904fe199432986570cc20a041a3845d090e0f9c31684f50452142a051c021006e012c0a180350f1e028c05d828705d61a7434586990d1e07cc16383e7068e121c33882290ab502ee0108037009600d40a1878f07160eac16c842d114612b43e382850175028e43f83ab11460912025c035009601c204ac0950e8101c614182890c89012e02581ed0069012e0108035006e028c03883ab085a228c25682d90f1e0e2c02587c6814700dc01a8021014623dc0f640a380760e841e284671105012e1638937017500de025886f006d02861448654811b00ec04181388097049401bc0350096088c0258035004200dc14382850d360f0c3644051838608140f34037809600dc01a8021011a014405083b90f1e028a06fc497044d028e01d8287050a043c05180df092e03a424385a902621af2074c4210675037e4b18289050e108424e853f0a8e224c28982c507aa0ca406f827f11ca0baa050c78f07c20a1c142810f0142122433883c30d450286143828501460a24210849d0a7e037c13f82eb0866028206fc4810786077c34c83e70a660d1c34740a38d260f0c36040a180d20ea429f82190a32224c1a28463058a0e741fc88e505e205bc05081ea811b00ec01b84210042012c1d483c5074201440a480a30662023426d82a10a5214ac23784830972134c296839d086e127417489831315028e1e2890c811b00ec0a4832906621144150856080a30084025803503da0f0c44c404b806e00d404680510f121db43c5804b0f021e3c21085a7050a1aec14086f709121e1c24e83e7127214fc2a2854709a61304289866705ee240c1708784809701443c58789006e1db4046803500420f1402583e106e61bdc2448421093a1514260853f09a6169c14486550f0e09f41f389390cce1e12028c2d901be01e4051877b0f7201443d3832b07161e3c41340a381be023401b8035056a1e3c0518777062e0d1c3b740df811a00d406f82b480970e941e2804a81bf023401b8035050e0a1414480df0d3a0acc36540df81be0ddc0a1865681bf028c0a1865281471084164408d806a028c046404b80960cfc2378314814700dc01a82830e821d4c07482c70e9e162428f84fd012b11743a24037806a091401a82830e960acc43f4035806a21bc0928035804200dc01a842b11be1a9c1488677028a0a4c31e4035807600843968037006a1cd4392858f05b21c8c16380a30e5603b407e841d0e5e125421f8167043a0f2c44d829f08b60a841c58677039602540e840a38e4a0b1c39a83c5107a06ca01ac735006a028c39140358e4a0b1c01a84970796037c39580ed01fa1074397843f03460b9207ec2c70b82117c230855907ed037e1e283a5009620f41b9872f0c461cc201ac725058e1b8424483df0e5e125421f883d02ce00d401f83b9079a0a9c395834303ea24ca01bc7350e5a00840ec80df006e03f437083e107720f1439580ed0e4e121c19d40fd87521c942c7848901fa1a9c148867708660a4c256863d00d2042448d872a821300ec2338469078a085c0a484da81fb1c940e283470e4d00de06f87350e660764392872d00420b6439182c7006e0f841e280790e5603b41c5832b104d00de39a872d04f21b842448037126a1ad206fc8990e2e008406f83c301f9037e392872301be0a34291867681bf1cb4163873503b2) (ReplayFast.packedGroup 6 0x99c24b8003034202b4255805d073e089c152824f016e075c0548164816f0714089804501960432056c1a101160fb41338497081220343798029021a093c02e40ab800202fc24d838b013e022c0e98267092e10bc05b80ef01ea11b40d0829d02d60782023c213008e0702045c267092e11f400187c9080610142178227011606f40dc8047044207dc15184b48117125c0d0805d049a022c0ae409f84ce125c001842902e6013c0c480ab038a03bc07a846d0352027a055c04f031210a40b98441115a099c24b847d0156057c1068217054a02b425b40ab846602aa10bc441000605040ee87f2841b06a412882de809f10a40b9844103be099c24b80031186087c23a8087054a013a05fc00102d202fa104c31312d507f60d181fd12b100e60018038840f0f1c02641fd87d6232c15c841482e7000c22a817308ad055e0ab82de83eb070412481ba83e7101423a849704b6068402e41f1844e0c3a0acc24b049e05620f3c1dd06720b7a0f0c085023218ea0aec26705b600a40de81c10342215205bc42f02b9028611b80b7083e02843c441df8546110c463418b859e062a0e9c6c9083e1b120cfc187033d072e1a88014835b0e2449e40f180061014204847307da0fbc25580c306d102fe00083130149023e05f80f0810b021420f808e802b06240bb8014833f000c202854d07da0fbc084412387d61264001895905ae0b3c49f812283170fac16b812280db04240364171818622ea04fc09f05bd05a60c38530815703bc12b81ad015604320b2c10d008e24120b0c0030812100c16b81c482bf000c00a81c5059a238a0aec00308120b340874157866e0ccc04340b1892e0a94058415585161d320a8c2890c95034e44a80d306160aec061413f850e1c7a095c57b0e5a107432f82890e5d034e1a683a701a602a41d14127851e1902091c47f0176072a084c0dd021100c60188906823f0a1438d411b85161d42088c3e1064e2402084c0c9002903d6119887081e304441a940df853603d201cc29d0071036600180de818f0a2c351407180e21b9a042c98d0d3501fe32f82930d8901c6147862c80d709840ba405b81b609840ba88fc804310ac20b401d82ea0d9a000c001091e129c03f4001803a1cd4042801d0e6a000401085b303a501660e98734803b016400e805b051221e202dc0010042158c02d401d80020164010801d014a158c2d98658803b0164063807f0002008402b801d0c7a19642b1857a80b301fc02c806b024207cc175406b80b201ac03882ea811f1b14148869680e301ac0008059004216cc13f406b818e016406c8289000201fc01080c700ae007402c808f0cb601c4035865681b30004010807f00ae0074144862c80b3031c06c863d04ba031c395807f0042015c2ed838500b21c9a06cc07f000200842d9867705221a9c02b801c818f031c06c802108fe00041d688eb0af50366063802108fe00041d688eb10f9031e0a1807e814b0bac0f8408f8e5a0914396807f0002008402b808f003a05a2047c72d000200841d688a310fd0216143869c80ff008400081ef0b6600ca038c001004216fc00ec47f076a036c256842b07260072035c48d07760d2c1b884ff0a660f9c330405f84fe023a01cc49704ca077a000c00105120a4c01c86a680bb265425a403980020a2414a80390ced0006000805d04fe18f202ec0010c7a15ec01cc2b30071015e06a8274809b079c2594039800200ce08380710e2d00ae03b8201009206ea00bc8f102a10006000856d00ae09dc000401380260bfc17e87d48027207418087d68003015c01083b508fe004c42d802b019e050c035800106ba0d7c01c846f027e005c07888570611005e1f084b7096603ec1558171088a11aa000c06b0042015c009802b019e031c0a180d9076a11fc42d82fb095a046c08f816100ba125c24a80fb10ea0e4c01c893d057a0b9c3f687f10f9a20bc3ee82cb060600cc02680a50112005c00a883300be055c000405d804211fc02b80130056036406d83b510b6057c08f813f00d6033c0638143095a0aa408d8393007224f41658303074604240aa808500fe0c9c0b284b505561d5402e410987c2057425b84b301f60a7c3aa817101e6111434e868f0d221a4c15e896303f901ae0108057002600ac1da847f10b601aa058c3c9096d00ae0a1802b076a11fc2568143069a0d440588307024e200a058c75b024500ae1da812a8027008400983b508fe114a00ec3b5112a0d9c1b58351069e1d6c0fa4013840e01e40108013019e036400e846f092e125443a8393007224f415e88350fda0b8c084883300561f7417f85ed0ede03ac37a401d804200741a68013019e02c41038057072604840c5401d8042004c06c80cf0162073c103807900ae0784239834f06ba0d7c01c802b041202ec09f801d096e253c25a401d855605c400e8323096211ac0cf8418803b12cc192844500390826104858e803b0af441588350fba007441b41e18042004c06780b1040e078402b4209850a15fa0f0c39303160f844a789008027081c02b8021076a004c237812b824e0d9a009c0570042081c0098895024f04ec1c9401380ae04ec103802100260e4c401401380420ed44a38013024608d43ad40138162015c010847f00ca0b7406f80128163015c01083b5040e036c40d8127016211bc42441278726)))) (q (q (ReplayFast.packedGroup 6 0xa34141809f0cf602fe1a3894b03b502ee05d8689050e1c8205dc28d050619fa02dc49b06e602ec02d85e7050602fc1bb83830bbd02fe2ee837f0e6d02ee05d80bf051219241bf85bc817f17641bf871a81770a3c14185bb06fe190205bc4870912251414186e28097012c39082890c9d019e219817f0472039c11680b305de019c058c1eb016207a2059c11909da02c610581cc815b039c0bf81b7109601242b780770581005e0bf80170add02ae0e081170a9e15ba054c3911045028624d81470f1d0076130801c813f1a0c33c869f0532172a007c2710272003a01ec26b08ee0d441a7803c813b190c14386128137026c18c40918866024204dc28302a1003e060800f007900fe06d88c9133e064401f408f84d6023a048c26b090205fc10880e7022e0792047c49509260722042c18501a101962a788aa80c71944149864c809b01940c04047842a10b41c3883f02fe0212022c48500c5007606d801c80770a341584039847a090c06b8138802b005414682830cd9005636f82870cdd001634182870e31000e24d8003002a013400282bd008a1224023843102f623543e4885304e211d41f682c50072223c05a810900760e0c4354047802a0014023841f0435011e34b8287008d0016002804d0006023c0004005809a024400a8005030e230c23a885d008102460268015000a04aa047c429030e056c461847512bd0016002808b885a0e1c0bf8215107e07ac0dd81b904e2212a031c48709121c3a027c26b008101360318001014a0be400a804f009a0a4c0e94087876a154a031c015014a013c00081d303060a4c02680630422021c20f811a810f00540aa40638862021a027c0a5009e018c1d8807f8aa60002031c0010aa60edc2168062809f0294216801500fe107410a804f03d9021e276809f03d5018e10a818300c60cf203ac42d0be1013e0c182f2809b197c20f8662808f1ccc20f872e808b001437e841f0e0100ee3c2841f0f11005600a802d8626000200ac015000200b40528187007500b60168040807f05f405d403b800604c44ac402d802a000401680a4806b0ed406d81d5118a0d9c1a880bc8063061c2af402d8006067c446885d00570b3c1168108805309ec00bc84b038100560008313013a07bc0528001030e004c052800112b20b140a1800504d6263c12185f3016a0d6c27e8547002a0a1c4218670802b1cac370884f0bb5004e2bd887c80131a1c146813e800b005400984970002000c00484310626060c3e4840902c211cc23a82d1002e00a41d680b1000a00c417c8115054605640b580b301360d8410980868053000400981690012060c218840905ae20540bd8121002a126c0018393028a1a9200bc183086216cc2f74009801200040158169005100260098001005a05dc0018189017605a400a849709360fac4a08091002e062c4318447088a12ac01d839301da0022016c02b0002004c00a812301160012014c02903a500ae000801302d2005424d8003085220240278815115a0e4c06c81450c0d005e1f58003102a100420a81a503150056000823b0026125c24d8003002e060c0c481770176005416781ad044e181a00ac18902ee02ec24b847d002a047406181710055005e1338013092e000423e800301e20b5c167811d002e10c41fe847901760674264816c802f000c009800101e20b3c16b811d04ce22b42018161018602ec077846d01660a74152802d002e0be408a401784ce011c0778003011e005c069402d8002100c133801302c203bc045846c805703bc23c81ab01660ffc1528891127a0452009c00102d200040158183011600b424b8013017e0004027802b030612d402e81f700ee06844c0826303dd00c623983c5079e00fa015c001005a013c00980bf09360e440e9804504c6001431d82a30162125c00183b1006a013409b80e903e9001624b84b7096a01740fb81a100560014018886d03e5011624d801307220de4000802d009e02fc23e8045086217ac0718074808b00b40f78497000604440e4403991f617e2016c00101b200b40c181ee805b000401c82a301420114218816b08621024406802d03d1028601c82a3053a004c000842f02d6011408c814e813f0194406409b8b9e07d2045c29d03dd00e601c8013017e125c001805d044e1f42042c92d037501d60e980a10fbd011601c80bf010900e60008003085205cc2208039054a05040ee82df013607d201cc001092e12dc25080130072217c43680010852230c022847502e6077c24b800304b606bc16f807502cd011624b84b702e6000c10f846d026a050201cc497096e000421481730882230c23a8473115a077c16a815f0072052c00181dd02ad00e600080130b5e038a009c001002601140278183017e074c2c880bf0002013c133849700ba00e40d081050335021e1038086809f02c424b800303be05340f38086808b00040278013017e125c04581d3008a068402e829d027a18ea01cc49700ba12d40d081f7037d004e0008013030600e40f74029892e000c0f84023859a2692009c0bf0002126c1c5878f013e074c1338497011602ac03c8045034202a4161802908620ff402e8163015a008c0d880f30d16004c41040ad8eaa0702014c2670002000c204880d005207040d9828b0e9a107c3a8404584ce000c07a81bd008a0712054c08b07da) (q (ReplayFast.packedGroup 6 0xc01f8743005e10bc0428069123a0d1c3a24085810a003a017c00f008a00c401f8763000601143a1802f023e1ac2017c489093a14fc27b834710c20b14244849d0a8e144c01786ad11da0894474874c810b00c44b540558062003a022c003091200fc3b18055008a127429f874b09ee02543a14055800612243b1849d0a7e1d5c3ae8765068e0f9c299871c808b000c3b1849d0a7a14fc022896b0012001405f871b050e1a12022c49d0a7e134c056806908661d643af8347123900fe41d803e808705bc16288c8807f1d2400783b5019e000c00081d50aa6010c168803f11220c444b54043891212742a38513005f1d440a98740801f00bc02180e5001d010e017804100aa0114017800f06e6010c146828b0b85015601780450b8e003c1b982910ba2010c0654045801e0dcc0228043005e0102022c00f06fe00bc24d868f052207ea017c055008a00bc04f40558bc60116022800f070600bc05180450bca003a022c055008a12041d6800100b710c42564055801e0e1401780b9001e0e143a440458d4a00be24d800f06e600bc1bc8043876a0072017c00f005e126c14581fa805f064c0078383005e0f6c357402f801e0e1423f8001086217ac3a44029914e0984167803880330154062400f801e006401780290e16175c38884c30c72010c00a818700c5010e01480190e22003c38585d7098618e4422853f068e000c38a89350e0a0054001806908662474372871280530064014876105061ce2014c00f0032126c1c880290bd20a0c2f040298006021200cc019002a0004001802f00b6011424e853f09a60064218808b0dfa1c042d18951040a070c4d14019813a000c021802f00b600a414686970b921a3c00c869a80530004218802f030e00a4244885308060b1423a852710d5018e2b98431080611d4031404380520274421853f09ee003c01780c10002061c05488c3058a11d4021828f051a218430840438852154c4af83b7101900a604e88430a8a130429f84d30a32003c24d8391000600bc02d80c30086021401440c38182003c00240c1805e016c04540af8006208a017c00f005d02b627883e7127200f60b782c5007902ae14682830cf5010e3e087bf07d222fc1cd85a30d3e070c102817f10e6268c3dd84310cce16243de40298c02180c1f488bf0736168c2e581c3040a05fc43989a30bfa10c433385890bfd006607588430a7a139414c854709ae1514260851d09120fa401488bf073610e4450840f032e071c26f80ff0202131400c8042815310a4429409d8dce1d142f1800f0006126c1c8808581d603e43f6406392be056a02ac28f051a1822014c3e9087a0662007c029076a003c0228003093a1514260851d0936015437386fd0dfe0004031827b010a19c445f85530e0102160c1855301561c0202ac02900aa25ac0008063830e027202ac029076a003c0228003093a151428e847f093601543a7874d0e8a178c042827b015210b403140a980021d440c180aa810b05fc04e800080ab00a41da800f008a000c24e808500fe151428e80450006126c0008183013a09ec02a80ab0d4102160008183013a1aaa031c49b0bd60e4c04285a080a30e6c02885a280530104007849b00c610b410a8001030607ac045802880c7126c054827b0002003c02286250c4e060c001849d0a8a147403180ab87d20e6c21c85a30386103c10281e3032a256a054c001030601b2047c583011e138c23a831e80db15cc218881502f6102416b806c814f0e0407e40a18046043a04ec0c3007f098401f403584c200d2011c3ed0045024e1a78304812315cc0ec408f8ae6024a01cc1490071021643a80ae801f003c1048000807b04644c3854a805f126c13d80030151003e060826b005e003c24c822b034621a40818256801f003c060802f00ae0282007c02f018204ec01780c1010a15d400783f100ae000c01e867301561274068853f013a13dc4b0831d111900f604880c0805f00bc1158499018209ac0d1825710d2029c06f8252805f03040178373005a09ac06480ad02862522017c0c104d600bc001849b015100be01780c10936036c13083b5007a0d9c0a18392805f00b4060808f005e034404e402f84d60fac0c38961111a00bc17740d187e60002055c37d0c7e0a1c307408f805a0304135849b0156023c1c980ad019321d411780f6815b02b414a82870b7618a42d08640815b02b414485c50cf6168433640ad8c1218442d085b8811f03040558575011d02ae13584990456068c434825304ae032406f4091842209ac073817f09020244055401784d608e406e8211015a07e400b40c180b600b40208031000102de324812701810016002828d06ad027e14782830b75016e001805b005a010405d80b7013e0dcc07287d301b605d44bb40cb8b7a0a542e340c58c560a5433740bf87ce02fa060c6490e35016e001802d008202ec05b805b013d02de24c822b0346097c434825304ae0314099409f8082005405b849d0a7e14f427b84e5018200241f5818712c20b1406180cb013e0a1c38c88610e35027e04f88610d09032e1468283013e218433d40c384c204c2060c0b7093a14f4272853f002a010449c84f107ce0b140b788c90182030c1438719017e1c6a061c09f0d0a233433a40c1808202dc49c82c509e205bc46483e7093a14f4272853f002a) (ReplayFast.packedGroup 5 0xd942558475080e000200bc00300ae005a018c00300ae25941c940198272006200ac1870001000e00a849b00620de41c8800304d6208a014c079005200fa018c26d002a000c24d81470fd500be013804901ba090a014c07300fa0d0200cc109047d00561908058801709bc42c40058016001437f400f840212d2005c00b000a003c09e8070801700bc00c8005001e002c00a8029019a01c2005c02f003200140078003002a02140058031070200ea005c00b00771bbc147812f0c6900c6375828f025e18c2005c4a30a7a14fc018800b00760a3c31b8633090e02fa01dc6f1128a02fc376400b886601a448f85b708c2002c38640318dd61c24383828f090e002c3184019800a01c4017805500620014001803d0076006201ec03d051e18d43178637014e18c201ec6ef0dd21bc405386ea807702140174031800a0054007812f005f00bc00280c6805f1b9c002c00501760014025800f025e00bc00286aa805f00143a74029831a10cc120802908ea22a2014c18d0ae609040e88475031d002e24f853f09a614641f38669007a234a004c43108fa2362002c02f0012003c002813d00a500160048005005e00ec000800506e6002c007803501150026007802f001604bc08340058052002c00180050012010424480428013000c04d8489093e14f429f8647017e02da002c00b001e00c4007802f001600a409784890006127c29e853f000a002405f80aa8087127c29f84f7031a191c05b807b10c100a6007800b0086022c014810b0069010e021800b001e035402280408087003c244800b0006010c0978008808724e402184f08017023c005800f02f204f4352400b805e0134017892f0002002c1d8847d00b5002e017800b009b023c30a400b80de013400580010006023c4b5842f00ea014418986c480eb1b7436c86d5068e247a037c96b009a002c0008003011e0c4c244806f093e14fc27b807510c21ae4364809107d2021a048c49f0a8a130429f84d30cce021e04a86da80eb1b5c36780950db101be36886cd012a1b52026c96b009a01d4000404d800216bc005800112d6060c214804d1019002e017800b0122003a005c08f000200bc007806f0c2a021c168800b0936033c49e88130126072a04ac32b056d021e00182830d5221dc15b406f800201bc1d9855280df0004214808f005e000c043828f0912127c29f85030c42187430d806f0a92187a043c0870001024609e8412811f0a2c017407b80f60b1405a84e308ea223a045c0d5008202442b9818d011e223c0ea82d7027100be0178032810b003c06a804584e208e201fc023017a0282017c02f027a003a017c749008a))) (q (q (ReplayFast.packedGroup 4 0xe1c10782c0800300a40bf801d00c6000200ec271009e0074000817f086201b40708852803b013c00e825f008d0076027817f04be09c4120822d08e2000c0a7812d003a003c0dd820b00ba0a9c04183c91179003e0d381ff001d0046011841b0021006601280188057000c45840278006009a014c00304e6009e4588025800205a4001800480471cec1418766803b06d42e74019800600da00bc17f016500563b582830e7d004639e82830ed1002e24080111096026403b800a8023009c02480250485002e44581e28007000c0a18003002204ec137800b071a005c45340118016000c0a1838b00ae0e4a005c00b002a000c0088019076e09ac0a18001059a1f0c01c40198022000c00c81870022000c00c803510be04ec1bc8015063603dc1358143015e01e401540198032007416c4011800205a40008003116a04ec1bc801504d6050c46b80c901f600e40088023005202bc015c5fb0f2e1c0c29a87b90ef60cac3d34019876a0edc16c401580fe000c1d883b709561fd2001c26b0006015c00a8097005d005e433885908e20d8411f40158006005c01883ad002a0c6c11e824301f608b406e8889003200ec165802b07b210d201dc015047a11d420280008063005c0018015063608f412180fb006200ac0004031802a00c4001823d08ee) (ReplayFast.packedGroup 3 0x7f2003c00504c626a2002c00b08fa001c218853b001200140038431001a129404081cd12262552004c0070012002a006c00b02860012005c033002610c435b84a5062608440324007814a0006000856b000200b4013400192ca002c00c800105f600940018481046e008401381cf02fe005c0978433001a01a4276800700ce23cc0da81af071e0054302815b0022201c40087cd0fba006c00f8089099a0182005c0250002006413080db00d614bc049812502fe00aa000c023000200a4291817f01ce04bc00e847708e208b4005800f036e082c45c805c8053009c000856c803b00740734023800215b400c401d885a)) (q (ReplayFast.packedGroup 1 0x243a58003040500260008128800b00240c18004801301a4218817b030602c2002c005000f000444c4005800a001c14e8497120207dc10e89950932) (ReplayFast.packedGroup 0 0x710de0344000805f00120004052800500050026000808c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14440 : (runProg 6 (evenMask 217) (s14440,get4 s14440 0) p14440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14440 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7562 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1174 71),(R Z2607 u116 116),Z4863⟩,⟨(R u71 Z330 71),(R u30 Z1455 30),(R u126 (R u121 Z2998 121) 126),(R (R Z5235 u36 36) u100 100)⟩,⟨(R (R Z571 u16 16) u28 28),Z1937,Z3733,(R (R Z5451 u36 36) u100 100)⟩,⟨(R u84 Z902 84),Z2254,Z4292,(R (R Z5665 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7759 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1232,Z2677,Z4945⟩,⟨(R u71 Z370 71),(R u127 Z1589 127),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5270⟩,⟨(R u80 Z689 80),(R u71 Z2019 71),Z3789,(R (R Z5517 u93 93) u117 117)⟩,⟨(R u84 Z948 84),(R Z2345 u125 125),Z4460,(R (R Z5687 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1339 u94 94),(R u127 Z2859 127),(R (R Z4970 u93 93) u107 107)⟩,⟨Z469,(R u65 Z1703 65),Z3335,(R (R Z5356 u36 36) u100 100)⟩,⟨(R u80 Z799 80),(R Z2081 u100 100),Z3860,(R (R Z5587 u36 36) u100 100)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2426 u63 63),Z4746,(R Z5758 u107 107)⟩⟩,⟨⟨Z270,Z1423,(R u57 Z2940 57),(R (R (R Z4998 u36 36) u100 100) u117 117)⟩,⟨Z488,(R Z1787 u36 36),Z3546,(R (R (R Z5419 u36 36) u93 93) u100 100)⟩,⟨(R u65 Z847 65),Z2177,Z4196,(R (R Z5621 u107 107) u117 117)⟩,⟨Z1121,(R u80 Z2498 80),(R (R Z4822 u93 93) u117 117),(R Z7178 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7639,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),(R Z2612 u116 116),Z4922⟩,⟨(R u7 Z335 7),(R u62 (R u30 Z1510 30) 62),(R u57 Z3022 57),(R Z5243 u117 117)⟩,⟨(R u80 Z585 80),Z1972,Z3739,Z5467⟩,⟨(R u84 Z906 84),Z2281,(R Z4316 u93 93),(R (R Z5669 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7810 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1248 57),(R u126 Z2809 126),(R Z4952 u93 93)⟩,⟨(R u65 Z418 65),Z1606,(R Z3120 u128 128),(R Z5333 u93 93)⟩,⟨(R u80 (R u71 Z736 71) 80),Z2030,Z3827,(R (R (R Z5524 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z997 84),(R u126 Z2382 126),(R (R (R Z4480 u36 36) u100 100) u107 107),(R (R Z5693 u36 36) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z1372,(R Z2874 u117 117),(R Z4982 u107 107)⟩,⟨Z476,(R Z1735 u36 36),Z3373,(R (R Z5360 u36 36) u100 100)⟩,⟨(R u80 Z804 80),(R u57 Z2089 57),Z3864,(R (R Z5591 u36 36) u100 100)⟩,⟨(R Z1072 u117 117),(R u127 Z2437 127),(R (R Z4772 u36 36) u100 100),Z6757⟩⟩,⟨⟨Z293,(R u84 Z1429 84),(R u121 Z2952 121),Z5195⟩,⟨Z493,Z1871,Z3620,Z5432⟩,⟨(R u65 Z854 65),Z2187,(R (R Z4208 u36 36) u100 100),Z5645⟩,⟨(R Z1127 u94 94),(R u57 Z2518 57),(R Z4834 u117 117),Z7274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7683 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1219 84),(R Z2661 u116 116),(R Z4928 u107 107)⟩,⟨(R u71 Z361 71),(R u62 (R u30 Z1518 30) 62),(R u121 Z3046 121),(R (R Z5250 u36 36) u100 100)⟩,⟨Z632,Z1976,Z3760,(R (R Z5477 u107 107) u117 117)⟩,⟨Z910,(R (R Z2292 u100 100) u107 107),(R Z4384 u93 93),(R (R (R Z5675 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7829,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1276 121),(R u126 Z2816 126),Z4956⟩,⟨(R u65 Z430 65),(R (R Z1654 u94 94) u128 128),(R u127 Z3257 127),(R Z5343 u107 107)⟩,⟨(R u71 Z746 71),Z2058,Z3833,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117)⟩,⟨(R u84 Z1002 84),(R u126 Z2390 126),(R (R (R Z4500 u36 36) u100 100) u117 117),(R (R (R Z5698 u36 36) u100 100) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1388,(R (R Z2899 u54 54) u64 64),Z4988⟩,⟨Z480,Z1755,Z3382,Z5375⟩,⟨(R u80 Z808 80),(R u121 Z2119 121),Z3881,(R (R Z5595 u36 36) u100 100)⟩,⟨Z1077,Z2454,Z4786,Z6978⟩⟩,⟨⟨(R u7 Z317 7),(R u84 Z1434 84),(R u121 Z2957 121),(R (R Z5210 u36 36) u100 100)⟩,⟨Z525,Z1899,Z3661,Z5437⟩,⟨(R Z885 u20 20),Z2212,Z4224,(R (R Z5655 u36 36) u100 100)⟩,⟨(R u7 Z1135 7),(R u121 Z2547 121),(R (R (R Z4840 u36 36) u100 100) u107 107),(R Z7393 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7728 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1224,Z2665,(R (R Z4940 u36 36) u100 100)⟩,⟨(R u71 Z366 71),Z1554,(R u121 Z3059 121),(R (R (R Z5254 u36 36) u100 100) u117 117)⟩,⟨(R Z651 u93 93),(R u71 Z2007 71),Z3776,(R Z5511 u93 93)⟩,⟨Z935,(R (R Z2320 u46 46) u61 61),(R Z4416 u93 93),(R (R Z5681 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7851 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1312 u28 28) u58 58),Z2826,(R Z4962 u117 117)⟩,⟨Z453,(R u65 Z1689 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z5352 u36 36) u100 100)⟩,⟨(R u80 Z788 80),Z2076,Z3840,(R (R (R Z5555 u93 93) u107 107) u117 117)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2401,Z4734,(R (R Z5705 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1392,(R Z2928 u128 128),(R (R Z4994 u36 36) u100 100)⟩,⟨Z484,(R Z1759 u100 100),Z3491,(R Z5387 u107 107)⟩,⟨(R u1 Z814 1),(R (R Z2161 u46 46) u58 58),Z4056,Z5611⟩,⟨Z1082,(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4813 u93 93),(R Z6997 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),(R u84 Z1440 84),(R (R u121 Z2964 121) u125 125),(R Z5225 u93 93)⟩,⟨(R Z544 u107 107),(R Z1923 u117 117),Z3710,(R (R (R Z5445 u36 36) u100 100) u107 107)⟩,⟨Z895,Z2246,(R Z4260 u93 93),(R (R Z5660 u36 36) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z2582 u54 54) u58 58),(R (R Z4846 u36 36) u100 100),Z7542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7593 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1175 71),(R Z2608 u116 116),Z4865⟩,⟨(R u71 Z331 71),(R u62 (R u30 Z1504 30) 62),Z3018,Z5237⟩,⟨(R u80 Z573 80),Z1956,Z3735,(R (R Z5452 u36 36) u100 100)⟩,⟨(R u84 Z903 84),Z2258,(R Z4300 u117 117),(R (R Z5666 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7764 u28 28) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1235,(R (R Z2740 u54 54) u61 61),Z4947⟩,⟨(R u1 Z389 1),(R u127 Z1597 127),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5315 u36 36) u100 100)⟩,⟨(R Z703 u94 94),(R u71 Z2021 71),Z3803,(R (R (R Z5521 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z952 84),(R Z2346 u125 125),Z4464,(R (R Z5688 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1340 u94 94),(R u127 Z2860 127),(R Z4973 u93 93)⟩,⟨Z470,(R u65 Z1704 65),Z3337,(R (R Z5357 u36 36) u100 100)⟩,⟨(R u80 Z800 80),(R Z2082 u100 100),Z3861,(R (R Z5588 u36 36) u100 100)⟩,⟨Z1023,Z2429,Z4768,(R Z5759 u107 107)⟩⟩,⟨⟨Z287,(R u84 Z1425 84),(R u57 Z2945 57),(R (R Z4999 u36 36) u100 100)⟩,⟨Z489,(R Z1788 u36 36),Z3570,(R (R Z5422 u93 93) u107 107)⟩,⟨(R u65 Z849 65),Z2180,(R Z4200 u93 93),(R Z5623 u107 107)⟩,⟨(R Z1123 u94 94),(R Z2501 u128 128),(R (R Z4826 u36 36) u100 100),Z7211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7661,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1209 84),Z2613,Z4924⟩,⟨(R u7 Z337 7),(R u62 (R u30 Z1513 30) 62),(R u57 Z3033 57),(R (R Z5247 u36 36) u100 100)⟩,⟨(R u80 Z591 80),Z1973,Z3756,(R Z5469 u117 117)⟩,⟨Z907,(R (R Z2289 u100 100) u107 107),(R (R Z4322 u36 36) u100 100),(R (R Z5670 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7813 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1265 121),(R u126 Z2812 126),Z4953⟩,⟨(R u65 Z421 65),(R u80 Z1638 80),(R u126 Z3207 126),(R (R Z5336 u93 93) u117 117)⟩,⟨(R u80 (R u71 Z739 71) 80),Z2044,Z3828,(R (R (R Z5525 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z998 84),(R u126 Z2384 126),(R (R Z4486 u36 36) u100 100),(R (R (R Z5694 u36 36) u100 100) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1373,Z2878,Z4985⟩,⟨Z477,Z1743,Z3375,(R (R Z5361 u36 36) u100 100)⟩,⟨(R u80 Z805 80),(R u57 Z2095 57),Z3866,(R (R Z5592 u36 36) u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u127 Z2441 127),Z4774,Z6865⟩⟩,⟨⟨Z294,(R u84 Z1431 84),(R u121 Z2953 121),(R (R Z5196 u36 36) u100 100)⟩,⟨Z503,Z1873,Z3635,Z5433⟩,⟨(R u65 Z856 65),Z2188,Z4212,Z5650⟩,⟨(R Z1128 u94 94),(R u121 Z2535 121),Z4836,Z7283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7693 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1220 84),(R Z2662 u116 116),Z4931⟩,⟨(R u80 (R u71 Z362 71) 80),(R u62 (R u30 Z1519 30) 62),(R u121 Z3048 121),(R (R Z5251 u36 36) u100 100)⟩,⟨(R Z646 u93 93),(R u7 Z1981 7),Z3762,(R Z5490 u117 117)⟩,⟨Z915,(R (R Z2293 u100 100) u107 107),(R (R Z4388 u93 93) u107 107),(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7838 u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1277 121),(R u126 Z2818 126),(R Z4957 u107 107)⟩,⟨Z436,(R u1 Z1663 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5347⟩,⟨(R u71 Z748 71),Z2059,Z3835,(R (R (R Z5529 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z1008 84),(R u126 Z2391 126),(R (R Z4504 u36 36) u100 100),(R (R Z5699 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1389,(R (R Z2900 u54 54) u64 64),(R (R Z4991 u36 36) u100 100)⟩,⟨Z481,Z1756,Z3388,Z5377⟩,⟨(R u80 Z809 80),(R u121 Z2128 121),Z3984,(R (R Z5596 u36 36) u100 100)⟩,⟨(R u30 Z1078 30),Z2459,(R (R Z4787 u36 36) u100 100),Z6988⟩⟩,⟨⟨(R u71 Z318 71),(R u84 Z1435 84),(R u121 Z2961 121),(R Z5213 u107 107)⟩,⟨Z540,(R Z1920 u117 117),Z3696,(R Z5439 u117 117)⟩,⟨(R Z887 u20 20),Z2242,Z4228,(R (R Z5657 u36 36) u100 100)⟩,⟨(R u7 Z1141 7),Z2560,(R (R Z4842 u36 36) u100 100),Z7508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7737 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1225 84),Z2667,Z4941⟩,⟨(R u71 Z367 71),Z1585,Z3071,(R (R Z5255 u36 36) u100 100)⟩,⟨Z652,(R u71 Z2012 71),Z3778,(R (R Z5512 u93 93) u107 107)⟩,⟨(R Z940 u20 20),Z2332,(R (R Z4422 u36 36) u100 100),(R (R Z5682 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1328,Z2832,(R Z4966 u93 93)⟩,⟨Z456,(R u65 Z1692 65),(R u127 (R Z3263 u125 125) 127),(R (R Z5353 u36 36) u100 100)⟩,⟨(R u80 Z796 80),(R Z2077 u100 100),Z3854,(R Z5575 u93 93)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2402,(R Z4737 u93 93),(R Z5708 u107 107)⟩⟩,⟨⟨Z247,Z1393,(R (R Z2929 u116 116) u128 128),(R (R Z4995 u36 36) u100 100)⟩,⟨Z485,(R Z1760 u100 100),Z3495,Z5398⟩,⟨(R u1 Z823 1),(R (R Z2162 u46 46) u58 58),(R Z4068 u93 93),Z5615⟩,⟨(R u30 Z1087 30),(R u80 Z2484 80),(R (R (R Z4814 u36 36) u93 93) u100 100),Z7012⟩⟩,⟨⟨(R u71 Z324 71),Z1443,(R u126 (R u121 Z2992 121) 126),(R (R Z5226 u93 93) u107 107)⟩,⟨(R Z545 u107 107),Z1924,Z3712,(R (R Z5448 u36 36) u100 100)⟩,⟨Z897,Z2248,Z4264,(R (R Z5661 u36 36) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z2586 u54 54) u58 58),(R (R Z4847 u36 36) u100 100),Z7548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7614,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R Z2610 u116 116),Z4866⟩,⟨(R u71 Z332 71),(R u62 (R u30 Z1507 30) 62),(R u57 Z3020 57),(R Z5238 u107 107)⟩,⟨(R u80 Z577 80),Z1963,Z3737,(R Z5460 u117 117)⟩,⟨(R u84 Z904 84),Z2261,Z4304,(R (R Z5667 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7774 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1239 57),(R (R Z2741 u54 54) u61 61),(R Z4948 u117 117)⟩,⟨(R u1 Z398 1),(R u127 Z1598 127),(R (R Z3118 u116 116) u128 128),(R Z5327 u93 93)⟩,⟨(R u7 Z723 7),(R u71 Z2022 71),Z3805,(R (R (R Z5522 u36 36) u93 93) u100 100)⟩,⟨Z958,(R u126 Z2377 126),(R (R Z4472 u36 36) u100 100),(R (R (R Z5689 u36 36) u100 100) u117 117)⟩⟩,⟨⟨(R u84 Z181 84),Z1358,(R u127 Z2868 127),(R (R Z4979 u36 36) u100 100)⟩,⟨Z472,Z1712,Z3353,(R (R Z5358 u36 36) u100 100)⟩,⟨(R u80 Z802 80),Z2083,Z3862,(R (R (R Z5589 u36 36) u100 100) u107 107)⟩,⟨Z1032,(R u127 Z2430 127),(R Z4770 u93 93),Z5772⟩⟩,⟨⟨Z290,Z1426,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5000 u36 36) u100 100)⟩,⟨Z490,(R (R Z1813 u100 100) u107 107),Z3572,(R (R Z5427 u93 93) u117 117)⟩,⟨(R u65 Z851 65),Z2183,Z4204,Z5632⟩,⟨(R Z1124 u94 94),(R u57 Z2509 57),Z4828,(R Z7253 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7663,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,Z2618,(R (R Z4925 u36 36) u100 100)⟩,⟨(R u7 Z338 7),(R u62 (R u30 Z1515 30) 62),(R u57 Z3034 57),(R (R Z5248 u36 36) u100 100)⟩,⟨Z596,Z1974,Z3757,(R Z5475 u107 107)⟩,⟨Z908,(R (R Z2290 u100 100) u107 107),(R (R (R Z4374 u36 36) u93 93) u100 100),(R (R (R Z5672 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7819,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1270 121),(R u126 Z2813 126),(R (R Z4954 u36 36) u100 100)⟩,⟨(R u65 Z422 65),(R u80 Z1640 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5340 u36 36) u100 100)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2052 u36 36),Z3829,(R (R (R Z5526 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z999 84),(R u126 Z2386 126),(R (R Z4492 u36 36) u100 100),(R (R Z5695 u36 36) u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1378,Z2884,Z4986⟩,⟨Z478,Z1744,Z3378,Z5363⟩,⟨(R u80 Z806 80),(R u121 Z2115 121),Z3868,(R (R Z5593 u36 36) u100 100)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u127 Z2443 127),(R Z4775 u107 107),(R Z6879 u116 116)⟩⟩,⟨⟨Z295,Z1432,(R u121 Z2955 121),(R Z5208 u93 93)⟩,⟨Z515,Z1879,Z3644,(R Z5434 u107 107)⟩,⟨Z859,Z2196,Z4216,(R (R Z5653 u36 36) u100 100)⟩,⟨Z1129,(R u121 Z2541 121),(R (R Z4838 u36 36) u100 100),(R Z7288 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7708,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u84 Z1221 84),(R Z2663 u116 116),(R Z4938 u93 93)⟩,⟨(R u71 Z364 71),(R u62 (R u30 Z1520 30) 62),(R u127 (R u121 Z3055 121) 127),(R (R Z5252 u36 36) u100 100)⟩,⟨(R Z649 u93 93),(R u7 Z1984 7),Z3763,(R Z5495 u117 117)⟩,⟨Z917,(R (R Z2316 u46 46) u61 61),(R Z4392 u93 93),(R (R (R Z5677 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7844 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1282 u93 93),(R Z2821 u117 117),Z4959⟩,⟨Z440,(R u1 Z1666 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5348 u117 117)⟩,⟨(R u71 Z749 71),Z2070,Z3837,(R (R (R Z5530 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z1013 84),(R u126 Z2393 126),(R (R Z4506 u36 36) u100 100),(R (R Z5700 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1390,(R (R Z2925 u116 116) u128 128),(R (R Z4992 u36 36) u100 100)⟩,⟨Z482,Z1757,Z3430,Z5379⟩,⟨(R u80 Z810 80),(R (R Z2157 u46 46) u58 58),(R Z3996 u93 93),(R Z5608 u107 107)⟩,⟨Z1079,(R (R Z2475 u46 46) u64 64),Z4794,(R Z6993 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1437 84),(R u121 Z2962 121),(R Z5222 u93 93)⟩,⟨(R Z541 u107 107),(R Z1921 u117 117),Z3707,(R (R Z5443 u36 36) u100 100)⟩,⟨(R u84 Z892 84),Z2243,Z4248,(R (R Z5658 u36 36) u100 100)⟩,⟨(R u71 Z1163 71),Z2576,(R (R Z4843 u36 36) u100 100),Z7518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7742 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1226 84),Z2668,(R Z4943 u107 107)⟩,⟨(R u80 (R u71 Z368 71) 80),(R u127 Z1586 127),(R (R Z3092 u58 58) u64 64),(R (R Z5256 u36 36) u100 100)⟩,⟨(R u30 Z658 30),(R u71 Z2013 71),Z3780,(R Z5514 u93 93)⟩,⟨(R u84 Z945 84),(R Z2342 u125 125),(R (R Z4424 u36 36) u100 100),(R (R (R Z5683 u36 36) u100 100) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1336 u94 94),Z2838,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨Z459,(R u65 Z1694 65),Z3321,(R (R (R Z5354 u36 36) u100 100) u107 107)⟩,⟨(R u80 Z797 80),(R Z2078 u100 100),Z3858,(R Z5579 u93 93)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2405,Z4738,(R Z5755 u107 107)⟩⟩,⟨⟨Z268,Z1421,(R (R Z2930 u116 116) u128 128),(R (R Z4996 u36 36) u100 100)⟩,⟨Z486,(R Z1761 u100 100),Z3505,Z5400⟩,⟨(R u65 Z843 65),Z2166,(R (R Z4074 u36 36) u100 100),(R Z5618 u107 107)⟩,⟨Z1088,(R u80 Z2487 80),(R Z4816 u93 93),(R Z7032 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R u30 Z1450 30),(R u126 (R u121 Z2996 121) 126),(R Z5229 u93 93)⟩,⟨Z550,Z1925,Z3713,(R (R Z5449 u36 36) u100 100)⟩,⟨Z899,Z2249,(R (R Z4266 u36 36) u100 100),(R (R (R Z5663 u36 36) u100 100) u107 107)⟩,⟨(R u71 Z1171 71),Z2592,Z4849,Z7557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7628 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1197,Z2611,Z4921⟩,⟨(R u71 Z333 71),(R u62 (R u30 Z1509 30) 62),(R u57 Z3021 57),Z5241⟩,⟨(R u80 Z583 80),Z1969,Z3738,(R Z5464 u107 107)⟩,⟨(R u84 Z905 84),Z2280,Z4308,(R (R (R Z5668 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7808,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),(R (R Z2744 u54 54) u61 61),Z4949⟩,⟨(R u65 Z415 65),(R Z1600 u93 93),(R (R Z3119 u116 116) u128 128),(R (R (R Z5328 u36 36) u93 93) u100 100)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u71 Z2023 71),Z3806,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107)⟩,⟨Z969,(R u126 Z2380 126),(R (R Z4476 u36 36) u100 100),(R (R Z5691 u36 36) u100 100)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1364 u28 28),(R u127 Z2869 127),Z4981⟩,⟨Z473,Z1729,Z3372,(R (R (R Z5359 u36 36) u100 100) u117 117)⟩,⟨(R u80 Z803 80),(R u57 Z2086 57),Z3863,(R (R Z5590 u36 36) u100 100)⟩,⟨Z1044,(R u127 Z2435 127),Z4771,Z6614⟩⟩,⟨⟨Z292,(R u84 Z1428 84),(R u121 Z2949 121),Z5016⟩,⟨Z492,(R (R Z1815 u100 100) u107 107),Z3613,(R (R Z5431 u36 36) u100 100)⟩,⟨(R u65 Z853 65),Z2185,(R (R Z4206 u36 36) u100 100),Z5641⟩,⟨(R Z1126 u94 94),(R u57 Z2512 57),(R Z4829 u107 107),(R Z7270 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7669,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1215 84),Z2635,Z4927⟩,⟨(R u7 Z341 7),(R u62 (R u30 Z1516 30) 62),(R u127 (R u121 Z3045 121) 127),(R (R (R Z5249 u36 36) u100 100) u107 107)⟩,⟨Z609,Z1975,Z3759,(R Z5476 u107 107)⟩,⟨Z909,(R Z2291 u107 107),(R (R (R Z4376 u36 36) u93 93) u100 100),(R (R (R Z5673 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7828 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1271 121),(R u126 Z2815 126),Z4955⟩,⟨(R u65 Z424 65),(R u80 Z1649 80),(R u127 Z3255 127),Z5342⟩,⟨(R u71 Z742 71),(R Z2053 u36 36),Z3830,(R (R (R Z5527 u36 36) u93 93) u100 100)⟩,⟨(R u84 Z1001 84),(R u126 Z2388 126),(R (R Z4496 u36 36) u100 100),(R (R Z5696 u36 36) u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1384,Z2897,(R Z4987 u117 117)⟩,⟨Z479,Z1746,Z3380,(R Z5364 u107 107)⟩,⟨(R u80 Z807 80),(R u121 Z2117 121),Z3875,(R (R (R Z5594 u36 36) u100 100) u117 117)⟩,⟨Z1076,(R Z2449 u107 107),(R Z4785 u93 93),Z6955⟩⟩,⟨⟨Z296,Z1433,(R u121 Z2956 121),Z5209⟩,⟨Z522,Z1893,Z3645,Z5436⟩,⟨Z864,Z2207,(R Z4220 u107 107),(R (R (R Z5654 u36 36) u100 100) u107 107)⟩,⟨(R u7 Z1132 7),(R u121 Z2542 121),(R (R Z4839 u36 36) u100 100),(R Z7375 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7714,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1223,(R Z2664 u116 116),Z4939⟩,⟨(R u80 (R u71 Z365 71) 80),Z1553,(R u127 (R u121 Z3057 121) 127),(R (R Z5253 u36 36) u100 100)⟩,⟨(R Z650 u93 93),(R u7 Z1986 7),Z3775,(R (R (R Z5509 u36 36) u93 93) u100 100)⟩,⟨Z932,(R (R Z2318 u46 46) u61 61),(R Z4396 u93 93),(R (R (R Z5678 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7849 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1288,Z2825,Z4960⟩,⟨Z452,(R u1 Z1672 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5349⟩,⟨(R u71 Z751 71),Z2072,Z3839,(R (R Z5542 u93 93) u107 107)⟩,⟨(R u84 Z1017 84),(R u126 Z2394 126),(R (R Z4508 u36 36) u100 100),(R (R (R Z5703 u36 36) u100 100) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1391,(R (R Z2926 u116 116) u128 128),(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨Z483,Z1758,Z3437,(R Z5383 u107 107)⟩,⟨Z811,(R (R Z2159 u46 46) u58 58),(R (R Z4002 u36 36) u100 100),Z5610⟩,⟨(R u30 Z1081 30),(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4809 u117 117),(R Z6995 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1438 84),(R u121 Z2963 121),(R (R (R Z5223 u36 36) u93 93) u100 100)⟩,⟨(R Z543 u107 107),(R Z1922 u117 117),Z3708,(R (R Z5444 u36 36) u100 100)⟩,⟨(R u84 Z894 84),Z2245,Z4256,(R (R (R Z5659 u36 36) u100 100) u117 117)⟩,⟨(R u71 Z1165 71),(R (R Z2581 u54 54) u58 58),(R (R Z4844 u36 36) u100 100),(R Z7527 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7754 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1227 84),Z2671,Z4944⟩,⟨(R u80 (R u71 Z369 71) 80),(R u127 Z1588 127),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5268 u107 107)⟩,⟨(R u80 Z679 80),(R u71 Z2018 71),Z3782,(R Z5515 u93 93)⟩,⟨(R u84 Z947 84),(R Z2344 u125 125),Z4448,(R (R Z5685 u36 36) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1337 u94 94),(R u127 Z2856 127),(R Z4969 u93 93)⟩,⟨Z467,(R u65 Z1695 65),Z3326,(R (R Z5355 u36 36) u100 100)⟩,⟨(R u80 Z798 80),(R Z2079 u100 100),Z3859,(R Z5584 u93 93)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2408,(R (R Z4739 u36 36) u100 100),(R Z5756 u107 107)⟩⟩,⟨⟨Z269,(R u84 Z1422 84),(R u57 Z2939 57),(R (R Z4997 u36 36) u100 100)⟩,⟨Z487,(R Z1764 u100 100),Z3521,(R Z5418 u93 93)⟩,⟨(R u65 Z845 65),Z2171,Z4192,(R Z5619 u107 107)⟩,⟨Z1103,(R u80 Z2489 80),(R (R Z4817 u93 93) u107 107),(R Z7133 u28 28)⟩⟩,⟨⟨(R u71 Z329 71),(R u30 Z1453 30),(R u126 (R u121 Z2997 121) 126),(R (R Z5231 u93 93) u117 117)⟩,⟨(R (R Z569 u16 16) u28 28),Z1928,Z3718,(R (R (R Z5450 u36 36) u100 100) u117 117)⟩,⟨(R u84 Z901 84),Z2252,(R (R Z4268 u36 36) u100 100),(R (R Z5664 u36 36) u100 100)⟩,⟨(R u71 Z1172 71),Z2596,Z4862,Z7561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14440 ok14440)
