import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39792 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 7305658325498614562824) (lf 90117)) (node (lf 15235080355) (lf 139650057355316) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 8265096202707324796972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1117024657037197384) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 92368171745412) (lf 864783496492089384) (lf 7969714092754625363980) (lf 92368171745412)) (node (lf 58827026571307) (lf 131955623329876) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 7896044233139708969014) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1080987063388209242) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1026922978950807610) (lf 6125039693076896153626) (lf 14026940557)) (node (lf 106114751733905) (lf 8855274910680699322396) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 100062672502838) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1130496974353940492) (lf 3350935) (lf 3350935))) (node (node (lf 837756402579759242) (lf 139647305891942) (lf 8560181056392919564330) (lf 837756402579759242)) (node (lf 137451504287914) (lf 864783493472190504) (lf 137451504287914) (lf 137451504287914)) (node (lf 69825364418591) (lf 8412670166292385923136) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309887) (lf 1130517867088445482) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138823) (lf 12886040640) (lf 909801896486092808) (lf 1138823)) (node (lf 15369412781) (lf 12482838586) (lf 15369412781) (lf 15369412781)) (node (lf 48933166964745) (lf 9150404814656219037748) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 1008918473831350348) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 6125012668180596998164) (lf 81000833945388945089052676)) (node (lf 164929965760554) (lf 16643981402) (lf 164929965760554) (lf 164929965760554)) (node (lf 13893198023) (lf 8855301946572114755638) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1144046255204073562) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 8560226083593100328986) (lf 12013723795)) (node (lf 12550840499) (lf 9150503880653881835548) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 9371810782835944980538) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260687) (lf 1130488178931875862) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 117658213859356) (lf 1044942872669356094) (lf 86321998758028)) (node (lf 4362592305) (lf 8265060171711282511912) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1026926275271098432) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 138004279394366) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 7674755336560062316552) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 12885737536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 918833286875807796) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1144030862041104468) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 98965375369268) (lf 7674755343157132083220) (lf 385035)) (node (lf 401455) (lf 17046683750) (lf 401455) (lf 401455)) (node (lf 132506252353743) (lf 9371864823832450269238) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 9150666049822886068324) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248530) (lf 112159514902604) (lf 7305676356389798494246) (lf 954862087519248530)) (node (lf 4228309015) (lf 9150593952646429409308) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769417) (lf 1008908577555562554) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 137999044558874) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 117659019165736) (lf 7969930296323065118788) (lf 10671579287)) (node (lf 15235326147) (lf 1116985074618417192) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 1144026463994478664) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391845) (lf 1130531063778312272) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 837755301926486044) (lf 7305577262904345001996) (lf 1122439)) (node (lf 7046832169) (lf 116561923440716) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 98962892341300) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584173789402480686) (lf 1144030862041235540) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1695919) (lf 100064886997046) (lf 891795194289569814) (lf 1695919)) (node (lf 62126769446953) (lf 810733700873879580) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 1008906378532306998) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 1130496974085505032) (lf 2089211) (lf 2089211))) (node (node (lf 963870386419851398) (lf 9060565082) (lf 8560172046994641551398) (lf 963870386419851398)) (node (lf 4362526761) (lf 9150395800859894513704) (lf 4362526761) (lf 4362526761)) (node (lf 745557) (lf 9372062984415078187066) (lf 745557) (lf 745557)) (node (lf 3178801) (lf 1130531060557086752) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 136350985551916) (lf 8560289163674697580624) (lf 123705863938193)) (node (lf 125908377182403) (lf 9372062974519473537064) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681093) (lf 136347495645256) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359091) (lf 7453160220494521352200) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 11274616843) (lf 8191102041038283653128) (lf 155659)) (node (lf 12148088995) (lf 112162400469046) (lf 12148088995) (lf 12148088995)) (node (lf 113263053914246) (lf 1008900880974168108) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500755017) (lf 954875278034370636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 106507) (lf 963862688562855976) (lf 7969786150348663422988) (lf 106507)) (node (lf 90067113590792198824411146) (lf 123159664394326) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 837769593363054646) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 125351439925338) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 102263910383674) (lf 7969714100451206758426) (lf 11879587985)) (node (lf 7084346957107568115856) (lf 864776896402423836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641372183) (lf 1144014369366818870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 1130512367516958732) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1117024658312331376) (lf 891809487940730928) (lf 18143888236565)) (node (lf 35738356244535) (lf 9150449844055423057960) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 9371900858127027437632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 138000520953904) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1044909887320473608) (lf 1204363)) (node (lf 1026919682631073954) (lf 123157785346106) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 44535120437257) (lf 864790090541957172) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 1117004865827815500) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552868493) (lf 94567328956460) (lf 7969687075554907602964) (lf 112711552868493)) (node (lf 130304007577771) (lf 15033253984) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 954863182198407222) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 9150612004428334268512) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 112155286896647) (lf 7969786161343779700768) (lf 1220629)) (node (lf 12282388643) (lf 954848889755303964) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 102261427077178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227925) (lf 1130500273559961622) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 10469818396) (lf 1044943972181000254) (lf 2214846487)) (node (lf 12953452704) (lf 7896161319033439420456) (lf 12953452704) (lf 12953452704)) (node (lf 53332690018337) (lf 1144019866924924992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 1130522266879852612) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122437) (lf 1138790) (lf 8560226073697495678984) (lf 1122437)) (node (lf 783718705347707014) (lf 139650862661696) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291233317385855918090) (lf 7896161325630509187124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523751531) (lf 9150593983432754987092) (lf 8523751531) (lf 8523751531))) (node (node (lf 1187975) (lf 98965375500340) (lf 8191048005539336503318) (lf 1187975)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 8412670160794827784246) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783959) (lf 1117024657037197414) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632915856606773254) (lf 1026937272601968724) (lf 7674638259462424887334) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 1144000075715624988) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 1080966172667232314) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 1130517866014703642) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 11275124776) (lf 8560262135479863541828) (lf 1318945)) (node (lf 14161633475) (lf 8855446054063609479208) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 116555346772040) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 5460866824533992112136) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 85771235835932) (lf 8191020978444014092300) (lf 1122313)) (node (lf 11342766217) (lf 125358016593996) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323595) (lf 1144013269855060020) (lf 130306155323595) (lf 130306155323595)) (node (lf 7583965233) (lf 117654590013526) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731789) (lf 100064887128118) (lf 1044917583901868054) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 819740898920677404) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933972254741) (lf 1080963973643976758) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 1130512367248523272) (lf 2089087) (lf 2089087))) (node (node (lf 50029725442067) (lf 139647037456474) (lf 8191246172719034187814) (lf 50029725442067)) (node (lf 8120705077) (lf 7527091329569755938856) (lf 8120705077) (lf 8120705077)) (node (lf 794701) (lf 105560230395968) (lf 794701) (lf 794701)) (node (lf 3326257) (lf 1130511269750145062) (lf 3326257) (lf 3326257))) (node (node (lf 1008894837821505680) (lf 105565196386356) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026937276964839618) (lf 819749697295401004) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241477) (lf 1144037459110920264) (lf 15638241477) (lf 15638241477)) (node (lf 3408249) (lf 693629113566707720) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 12080021515) (lf 8560054936911655288840) (lf 548883)) (node (lf 15369412771) (lf 123157516910646) (lf 15369412771) (lf 15369412771)) (node (lf 44535120453701) (lf 1116987273641672748) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 1026932871938129996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155211) (lf 92368305733672) (lf 7674728317161321299980) (lf 1155211)) (node (lf 102816082649251) (lf 131955757547606) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 7527136373262611120182) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7114375258) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 105562444988480) (lf 8560036932408750424090) (lf 1543675923)) (node (lf 8855301943827497287824) (lf 9371810766343270563868) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441748119) (lf 7822284280641524072506) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 1130485979774369812) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 7969930285327948841008) (lf 18143888187405)) (node (lf 69823350956063) (lf 92365017120808) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862863) (lf 1008911876090445888) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260743) (lf 1130522265537675312) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 14362435670) (lf 7969876220142187741192) (lf 1597587)) (node (lf 1026919682631073924) (lf 139650460008506) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 57730333810761) (lf 918833285130944564) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080077480) (lf 963886875604074580) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 6346382602072256233604) (lf 819754097288069172) (lf 7969714097152671875092) (lf 6346382602072256233604)) (node (lf 15906250925) (lf 15301656676) (lf 15906250925) (lf 15906250925)) (node (lf 62128917192777) (lf 100062403821622) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 1080987063388291168) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 125353386082376) (lf 7305793446681575456800) (lf 117108525670547)) (node (lf 1482805) (lf 1026906483659063324) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 918836585679126586) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 1130514567211335702) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 139648446742556) (lf 1044949469739221054) (lf 4228112411)) (node (lf 12953452704) (lf 954855487093506088) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 9372026958916594040896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359063) (lf 1130522267014070342) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 16107044875) (lf 5534689831825006821388) (lf 13221601413)) (node (lf 1384489) (lf 737352) (lf 1384489) (lf 1384489)) (node (lf 927853687049044106) (lf 954862084163272756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751503) (lf 9150611997831264501844) (lf 8523751503) (lf 8523751503))) (node (node (lf 1302667) (lf 1144013270727770164) (lf 7305658333195195957270) (lf 1302667)) (node (lf 11879702695) (lf 7084306414808068325404) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 9150539923744552026166) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 1144050653250650218) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 117657073172566) (lf 909818389160509478) (lf 84023517546408279781031942)) (node (lf 135252212596902) (lf 774711499716657192) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354006221012) (lf 102261695758394) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326247) (lf 1130496975696117792) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164884652048) (lf 139649252048936) (lf 8560226107782356140102) (lf 10625756950164884652048)) (node (lf 46734412161093) (lf 9150611973642008690728) (lf 46734412161093) (lf 46734412161093)) (node (lf 125359560868002) (lf 1008923970718318664) (lf 125359560868002) (lf 125359560868002)) (node (lf 3162479) (lf 7674476113383164837896) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 85771235967004) (lf 6272586616372495335436) (lf 9740205138888510980100)) (node (lf 128104447402121) (lf 136353133035596) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856689) (lf 8855446079352376918102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473609) (lf 1144014369366392843) (lf 8560172038198548529174) (lf 3288473609)) (node (lf 106114751783081) (lf 819740901202378780) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311307530389) (lf 1008906378935009334) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204511772894) (lf 1130525561388253192) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 85231410240267290920763402) (lf 125353654534244) (lf 8191291208715307974694) (lf 85231410240267290920763402)) (node (lf 1405189058061565992) (lf 9150404808059149271080) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 630813) (lf 7822338327135587500096) (lf 630813) (lf 630813)) (node (lf 3227961) (lf 1130522264866586662) (lf 3227961) (lf 3227961))) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 864785691287486508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1117018059967332424) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 8559982879317617229832) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 7969786148149640167432) (lf 1138821)) (node (lf 12148088965) (lf 131953610063926) (lf 12148088965) (lf 12148088965)) (node (lf 48933703852103) (lf 819754093060210740) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 1117004865827717196) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 1116985075625295912) (lf 8191327223218675843084) (lf 1155085)) (node (lf 837764100167843978) (lf 15301640282) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 778319) (lf 8265006136212335362102) (lf 778319) (lf 778319)) (node (lf 2056403) (lf 131948912394330) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 105560230330375) (lf 999883785980330010) (lf 10403094675)) (node (lf 3959857203) (lf 1116978477548503068) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 864793389882146874) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 1130496974890811412) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 105563585773596) (lf 891820483057057854) (lf 88521223348365)) (node (lf 96114251527134608856825886) (lf 1116985074618269736) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621446814) (lf 1080969471202115648) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490121) (lf 138002265882686) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 15033491552) (lf 7674737322161552801800) (lf 872488965)) (node (lf 56628540153895) (lf 117660629778496) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485877828) (lf 1144013269854912564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177957) (lf 116555078385748) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980775231620) (lf 98965106786356) (lf 7969876226739257507860) (lf 7527046286980775231620)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 7822338321638029361206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 1117018059967348836) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136348821) (lf 131950724382792) (lf 8560199065293870940192) (lf 117110136348821)) (node (lf 1499191) (lf 1116978477548650524) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8412670162993851039802) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 1130491477735243802) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 105564391079976) (lf 7969885260326791331908) (lf 6375858207)) (node (lf 5033746499) (lf 963862685274521640) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 112156226453576) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 1130522267282505802) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 17046757502) (lf 6272559594774731063308) (lf 73735)) (node (lf 2751782921) (lf 868424) (lf 2751782921) (lf 2751782921)) (node (lf 113263322349706) (lf 963869282344288308) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523702351) (lf 1117009263874326612) (lf 8523702351) (lf 8523702351))) (node (node (lf 1433735) (lf 864791188308672523) (lf 8560036930209727168534) (lf 1433735)) (node (lf 35737416622121) (lf 8264898035527627112476) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 963870382661222454) (lf 5704933395) (lf 5704933395)) (node (lf 136905708437736) (lf 1130485978969063432) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782210711) (lf 9060532314) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 1107986125593821334) (lf 810740297943646248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087579) (lf 1080966172667363386) (lf 6376087579) (lf 6376087579)) (node (lf 3309867) (lf 1130512368859136032) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910173) (lf 116559775957036) (lf 8560226109981379395658) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1144006672785391656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 123151745499208) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408241) (lf 6124994647185017716744) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92918464454789) (lf 774711504212951080) (lf 6272613637970259607564) (lf 92918464454789)) (node (lf 128104984289417) (lf 123159530176596) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 7084387493895012302902) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 9372026971011221946454) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5436219409) (lf 102263910105146) (lf 7969930271034297679894) (lf 5436219409)) (node (lf 132503030833321) (lf 7527109337371195686940) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070630109332) (lf 1026920777444524086) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195139) (lf 1130485979237498892) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 131950724382822) (lf 891806189405847594) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 837761896781660200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 9150503900445091135552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 138000118300714) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 12080431156) (lf 1466531) (lf 1466531)) (node (lf 56630687883331) (lf 9371810775139363586092) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 139646433280072) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 6272640657369000624136) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 7453232278088559411208) (lf 155653)) (node (lf 12013887651) (lf 102266795671606) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8412670155297269645356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 954875277229064268) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92368641532038) (lf 864783496760524840) (lf 765688906628022284) (lf 92368641532038)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027648652) (lf 837769592289312822) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666396739890462770) (lf 1117015860944044122) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 102263641915450) (lf 6272613645666841002010) (lf 10805715081)) (node (lf 132504104607913) (lf 9371783744745506291740) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232775721031) (lf 1080963973644075062) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 1130500272888872972) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 131950724382826) (lf 8560226092389193351210) (lf 837755303000948874)) (node (lf 137451504287898) (lf 8265006128515753967656) (lf 137451504287898) (lf 137451504287898)) (node (lf 105784551419033653416149022) (lf 954868681233039424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 1130522265135022122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 1105992) (lf 936823494652968968) (lf 1204359)) (node (lf 15369347205) (lf 116560715481146) (lf 15369347205) (lf 15369347205)) (node (lf 57729259986953) (lf 837768493851426868) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 8855446073854818779212) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017446539126980612) (lf 94567328710700) (lf 6272586620770541846548) (lf 81000834017446539126980612)) (node (lf 164929764409356) (lf 17046683738) (lf 164929764409356) (lf 164929764409356)) (node (lf 14966972619) (lf 9150449851752004452406) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 1144050653250650202) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 8191327230915257237530) (lf 12013756563)) (node (lf 12148170915) (lf 7896161312436369653788) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 918836583665827898) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293455) (lf 1130491477466808342) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 10469720092) (lf 936857579513495614) (lf 87971467526284)) (node (lf 4362592289) (lf 8412634124301227360296) (lf 4362592289) (lf 4362592289)) (node (lf 6510338129) (lf 9371972915721065496640) (lf 6510338129) (lf 6510338129)) (node (lf 3293515) (lf 1130512371275055172) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 15301959780) (lf 8560199052099731406856) (lf 4630683653)) (node (lf 100616656707747) (lf 12885770304) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979607107) (lf 918833287144243252) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 8412724220483030745172) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 1008905281637974068) (lf 8560262109091584475156) (lf 647199)) (node (lf 3154468903) (lf 16107044970) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 7896161326730020814902) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114800375) (lf 9372063007504822370404) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087049461892) (lf 1008918476045942860) (lf 7453250308979743342630) (lf 954862087049461892)) (node (lf 3691307031) (lf 9371954881531346681884) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 1026922976333479994) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277089) (lf 1130511268944838682) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 11275026472) (lf 8191291225207982391364) (lf 14966579355)) (node (lf 13624729795) (lf 1144006672785293352) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 116554273030216) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424613) (lf 1130525566756962392) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 85770967253020) (lf 7453151215494289850380) (lf 1237127)) (node (lf 57727649128457) (lf 117661435084876) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 98963160776756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 9150666041026793046100) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 1026920779659116598) (lf 909809593067487254) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 8264952078723155656732) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 1026920777310224438) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 1130500272620437512) (lf 2056379) (lf 2056379))) (node (node (lf 7896026205551422750854) (lf 9329000538) (lf 7453376409769309945894) (lf 7896026205551422750854)) (node (lf 8120705079) (lf 9371756729744811786280) (lf 8120705079) (lf 8120705079)) (node (lf 745549) (lf 954868679756546112) (lf 745549) (lf 745549)) (node (lf 3211569) (lf 1130496976098770982) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454621) (lf 139649520484396) (lf 8560289168072744091736) (lf 123708011454621)) (node (lf 125908377247941) (lf 810742498040643628) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 139646433181768) (lf 15369789637) (lf 15369789637)) (node (lf 3391859) (lf 7674521149379438624776) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 11275427880) (lf 8560036922513145774088) (lf 286731)) (node (lf 15369314467) (lf 116560447045686) (lf 15369314467) (lf 15369314467)) (node (lf 117661100425350) (lf 1026915279752085548) (lf 117661100425350) (lf 117661100425350)) (node (lf 66527500754985) (lf 9150539935839179931724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 92368305602600) (lf 972854491232059404) (lf 221195)) (node (lf 90068884478223274941366282) (lf 125358687682646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 9150422830154240180278) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1080989262411497562) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1080966174479351866) (lf 6272640667264605274138) (lf 14027071633)) (node (lf 8855301943827497320616) (lf 8265006121918684200988) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 103367511432038939215151174) (lf 9372026953419035902006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 1130514566540247052) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1144046256076603504) (lf 972874282441359408) (lf 18143888236557)) (node (lf 35738356244527) (lf 9371810772940340330536) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162959) (lf 963875880487796800) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 1130512369932877872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 14228185172) (lf 7305793433487435923464) (lf 1335435)) (node (lf 1026915284316078212) (lf 12483084346) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 963886874530332756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293049477) (lf 94567328989228) (lf 6272613642368306118676) (lf 95118293049477)) (node (lf 11611234445) (lf 131956428636256) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 100061598515254) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 1080987063388258400) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 112159514787912) (lf 891800691847708704) (lf 46732801187861)) (node (lf 12282388627) (lf 954848890023739420) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 102261695512634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 137998776123414) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 10469851164) (lf 1044946171204288574) (lf 4228128799)) (node (lf 1581232) (lf 954855486019764264) (lf 1581232) (lf 1581232)) (node (lf 53332689952801) (lf 1080969471202246720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 1130525565414785092) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1106026) (lf 8191327221019652587528) (lf 13221568645)) (node (lf 819747502366670982) (lf 13690830920) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99740291233317385788735498) (lf 954862083089530932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584178255) (lf 9371954912317672259668) (lf 7584178255) (lf 7584178255))) (node (node (lf 1302673) (lf 1080962875944468532) (lf 8560009908611962896406) (lf 1302673)) (node (lf 385063) (lf 139654083887216) (lf 385063) (lf 385063)) (node (lf 1080987069898670284) (lf 954863183406465078) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114783927) (lf 1144046255204073574) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777031044682629126) (lf 1080980468130512980) (lf 7969786164642314584102) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 1116978477548781596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 1144016568389943354) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227943) (lf 1130525562596212762) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 11275157544) (lf 8560289157077627813956) (lf 53328528777233)) (node (lf 15235375299) (lf 9150593959243499175976) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1080980466318344264) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 630578718783406088) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40134925950981) (lf 1008892087766876188) (lf 8559955859918876213260) (lf 40134925950981)) (node (lf 15637749927) (lf 13691043916) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 8412724202890844700724) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 117654858448982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1080963975456096310) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 97318524526761) (lf 7822239228152575868956) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704818709) (lf 1116992771199811638) (lf 5704818709) (lf 5704818709)) (node (lf 8523604031) (lf 1130514566271811592) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 139647305891930) (lf 8191264187117543702566) (lf 50031738724379)) (node (lf 8120606761) (lf 7822239234749645635624) (lf 8120606761) (lf 8120606761)) (node (lf 794653) (lf 1080969471201968192) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 1130512369261789222) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453079196) (lf 12080185396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 954875284410613892) (lf 9371765739143089799212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 125351171489864) (lf 15906676933) (lf 15906676933)) (node (lf 3424633) (lf 7231817306008113594376) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 12080734260) (lf 792708305369038856) (lf 548899)) (node (lf 12148121769) (lf 125356540198966) (lf 12148121769) (lf 12148121769)) (node (lf 48933166964805) (lf 1144008871808548908) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227497) (lf 112157031874636) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1269899) (lf 1080956277062172679) (lf 8560172032700990390284) (lf 1269899)) (node (lf 6862972516324592599178) (lf 136353804124246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647243) (lf 7822284278442500816950) (lf 647243) (lf 647243)) (node (lf 2023635) (lf 131948912361562) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 963875882702389312) (lf 765696603209416730) (lf 1812111379)) (node (lf 8855301943827363070096) (lf 954848888547246108) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122610110881991) (lf 7896071256936496496698) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 1130488178797658132) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 98966515908636) (lf 8560226095687728234544) (lf 88521223397525)) (node (lf 69823216705591) (lf 1026913080728682536) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 1026926274868363328) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293511) (lf 1130525564072607792) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 1106010) (lf 8191237149027105013768) (lf 1597603)) (node (lf 1368103) (lf 12885491776) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 98962086887476) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549880488) (lf 8855401042256591503444) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7526974222789667537028) (lf 819754097556504628) (lf 7305658332095684329492) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 15301689444) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487368) (lf 100062672257078) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147479) (lf 1117015860944126048) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 9060532296) (lf 8560172043696106668064) (lf 117110136283283)) (node (lf 169328347856916) (lf 85768752807964) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882133) (lf 9371864826031473524794) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 1130517865746268182) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 98967321215016) (lf 999917870841004094) (lf 6375596059)) (node (lf 1597507) (lf 8855392010868080934952) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 9372062987713613070400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424599) (lf 1130525565549002822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 16107266160) (lf 5682263784414951669772) (lf 1220741)) (node (lf 3288670247) (lf 15033172040) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 8855392017465150701620) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751471) (lf 9371972926716181774420) (lf 8523751471) (lf 8523751471))) (node (node (lf 1433739) (lf 837769595577647158) (lf 7453232285785140805654) (lf 1433739)) (node (lf 11745452199) (lf 7527028272577902870556) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 9371900852629469298742) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121032793) (lf 9372063014101892137072) (lf 8121032793) (lf 8121032793))) (node (node (lf 100615985488019) (lf 1144031961552699403) (lf 972868784883220518) (lf 100615985488019)) (node (lf 135252212596886) (lf 6715425583125804515368) (lf 135252212596886) (lf 135252212596886)) (node (lf 136354476007638) (lf 1080966172667330618) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195179) (lf 1130500274231050272) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919820304) (lf 98967589650476) (lf 8191327255104513048646) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 92366091108392) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 117654858416200) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7231790284410349322248) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 1080949681804935196) (lf 693631312589963276) (lf 79791760605864921497911300)) (node (lf 11879653513) (lf 139651667968076) (lf 11879653513) (lf 11879653513)) (node (lf 130306155323589) (lf 9150593965840568942644) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 9150593984532266614870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957257) (lf 1144014370239397942) (lf 7674737329858134196246) (lf 5435957257)) (node (lf 132503030849705) (lf 9150404801462079504412) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 1008906379203444790) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114808542) (lf 1130531058946473992) (lf 17114808542) (lf 17114808542))) (node (node (lf 85232590831888008332066826) (lf 1080989264223535204) (lf 8560226090190170095654) (lf 85232590831888008332066826)) (node (lf 1405189058732671016) (lf 9371765736944066543656) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1826911) (lf 918839883140268096) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 1130525563401519142) (lf 3277113) (lf 3277113))) (node (node (lf 2886000675) (lf 12080332852) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 864785692495446060) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273252903) (lf 7114375240) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 7231844327605877866504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 8560081958509419560968) (lf 1204357)) (node (lf 15369412777) (lf 136351656640566) (lf 15369412777) (lf 15369412777)) (node (lf 57729796874311) (lf 7822239241346715402292) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1144026463994593356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143932933) (lf 1116985075893731368) (lf 8560262104693537964044) (lf 42333143932933)) (node (lf 837765199679471754) (lf 835674) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 8412580088802280210486) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 136347495776346) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 105562445267008) (lf 1044919782925123610) (lf 12013707411)) (node (lf 3959873587) (lf 7822338307344378200092) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 864793390150582330) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 1130500273425743892) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 10469572636) (lf 936856480001851454) (lf 720662262378037388)) (node (lf 96114251527134608588390430) (lf 1144006672785145896) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621381278) (lf 1116998268757950528) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162443) (lf 138002668585022) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 7969885227341442498568) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 12885639232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 116555346821204) (lf 16175177933) (lf 16175177933))) (node (node (lf 253969) (lf 98965375221812) (lf 7674737328758622568468) (lf 253969)) (node (lf 3288719403) (lf 868454) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 918834385582129206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 1144039658134224996) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 136348770959432) (lf 8560226086891635212320) (lf 117110136283269)) (node (lf 3691405351) (lf 1144000075715526684) (lf 3691405351) (lf 3691405351)) (node (lf 53332287332425) (lf 9150539925943575281722) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326235) (lf 1130494776270176282) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 11274879016) (lf 8560181070686570725444) (lf 10805829787)) (node (lf 13356277955) (lf 1008898681950912552) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 1008918473160097864) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490145) (lf 1130525565817438282) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 17046790270) (lf 6493920523659648335884) (lf 188423)) (node (lf 7046766631) (lf 16107044936) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 8855401024664405458996) (lf 1679437) (lf 1679437)) (node (lf 8523669583) (lf 1144030862041202772) (lf 8523669583) (lf 8523669583))) (node (node (lf 1695879) (lf 864791193341919286) (lf 765694404186161174) (lf 1695879)) (node (lf 35737416605737) (lf 9150341751067296202780) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 963870382929657910) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 1130488177992351752) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 819742003734659206) (lf 6845841419) (lf 7674728331454972461094) (lf 819742003734659206)) (node (lf 4362526773) (lf 8264952085320225423400) (lf 4362526773) (lf 4362526773)) (node (lf 6107521051) (lf 1116994970223198266) (lf 6107521051) (lf 6107521051)) (node (lf 3391789) (lf 1130514567882424352) (lf 3391789) (lf 3391789))) (node (node (lf 123705863954589) (lf 117659287601196) (lf 8560262138778398425162) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 1144006672785424424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 125351037190216) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441009) (lf 675614715057192968) (lf 3441009) (lf 3441009)))) (node (node (node (lf 756683911430455428) (lf 819747500218302504) (lf 720652910354235404) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 125358553464916) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963875027697860) (lf 837769591081353270) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506990543024) (lf 1026943867054456922) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 9731940489) (lf 102263641817146) (lf 8560226081394077073430) (lf 9731940489)) (node (lf 106114751766673) (lf 837755298638151708) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1026920777712959542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1130488178260787212) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 136348770959462) (lf 909820588183765034) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 9371783751342576058408) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451415) (lf 7896161332227578953792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 1130511270018580522) (lf 3162431) (lf 3162431))) (node (node (lf 1859747) (lf 12080463924) (lf 1859747) (lf 1859747)) (node (lf 98530627489893313900199942) (lf 954857684640268332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 131948912394312) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408255) (lf 6494001586253917896712) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 7674593206973476683784) (lf 286725)) (node (lf 15235113123) (lf 105565330604086) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 9150539918246993887276) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 8265096220299510841420) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 92368641532036) (lf 92368037019688) (lf 7453250294686092181516) (lf 92368641532036)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 8412553067204515938358) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1144037459110920282) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 102263910350906) (lf 720660606935629850) (lf 11879456905)) (node (lf 132503030800529) (lf 7527136358968959959068) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775720983) (lf 1144014369366786102) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 137998105034764) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 136348770959466) (lf 8191327239711350259754) (lf 837756402512576650)) (node (lf 137451504222362) (lf 864783494545932328) (lf 137451504222362) (lf 137451504222362)) (node (lf 105785658228184424664121374) (lf 8855392024062220468288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 1130525563669954602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 1138760) (lf 972852292208803848) (lf 1335431)) (node (lf 15369412741) (lf 117660227125306) (lf 15369412741) (lf 15369412741)) (node (lf 48933703852101) (lf 7527136372163099492404) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803301) (lf 9150593979034708475980) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 693635710636474388) (lf 81000834017453136398098442)) (node (lf 11879686315) (lf 125359358771296) (lf 11879686315) (lf 11879686315)) (node (lf 14966972615) (lf 9371810780636921724982) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1026943867188707424) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 1144019866924613643) (lf 8560262112390119358490) (lf 14161240211)) (node (lf 12148170899) (lf 954848888949997596) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 954865381221662778) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326223) (lf 1130494776001740822) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 123155772080156) (lf 972886377069330494) (lf 1302559)) (node (lf 35738356162593) (lf 8855355982071061905448) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 105560230641728) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 1130514570298343492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 1106022) (lf 7969930263337716285448) (lf 9463472261)) (node (lf 100617059377319) (lf 131954281152576) (lf 100617059377319) (lf 100617059377319)) (node (lf 99739700883462732043010058) (lf 9150503893848021368884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 1008922871609426004) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81605370723245044590002182) (lf 1008905281906409524) (lf 5903651740395191353366) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 16643981418) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 954863182601158710) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 131948912394342) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087519248516) (lf 116557561413716) (lf 8191120071929467584550) (lf 954862087519248516)) (node (lf 34638307680295) (lf 9150611967044938924060) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043093) (lf 102261427224634) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293473) (lf 1130512368456482842) (lf 3293473) (lf 3293473))) (node (node (lf 14966579351) (lf 123156577386536) (lf 8560226106682844512324) (lf 14966579351)) (node (lf 14161600707) (lf 1008898682353614888) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1008922871206674504) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 1130531064315183192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 85771235688476) (lf 7674512144379207122956) (lf 1368199)) (node (lf 7046766601) (lf 13690945612) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 1080962874132348980) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 9372026969911710318676) (lf 7584161873) (lf 7584161873))) (node (node (lf 1187857) (lf 100062403674119) (lf 972859988790198294) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 6863008536317934354460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 100062403969078) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 137997836599304) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 131950724382810) (lf 7674737338654227218470) (lf 1269787)) (node (lf 8120623145) (lf 6863008542915004121128) (lf 8120623145) (lf 8120623145)) (node (lf 745501) (lf 105559156654144) (lf 745501) (lf 745501)) (node (lf 3244337) (lf 1130500274633703462) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454609) (lf 100067638165556) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 6863008545114027376684) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 123152416637000) (lf 130307766132933) (lf 130307766132933)) (node (lf 3252619) (lf 7969669054559328321544) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 765686707604766728) (lf 548875)) (node (lf 12148121763) (lf 117659958689846) (lf 12148121763) (lf 12148121763)) (node (lf 117661570228358) (lf 94564845830188) (lf 117661570228358) (lf 117661570228358)) (node (lf 57731273269289) (lf 9371900864724097204300) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 352267) (lf 1026913083346157608) (lf 999876089398935564) (lf 352267)) (node (lf 90068884532267570048622602) (lf 14362132566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 663631) (lf 9371783759039157452854) (lf 663631) (lf 663631)) (node (lf 2007219) (lf 1117018059967332442) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1116994971498381370) (lf 747682204699901978) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 864776897476165660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 9372062982216054931510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 1130517865075179532) (lf 3326217) (lf 3326217))) (node (node (lf 2214830107) (lf 1144050654123114616) (lf 8560172052492199690288) (lf 2214830107)) (node (lf 69823350956091) (lf 918826688061177896) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862871) (lf 8855401031261475225664) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211591) (lf 1130514568956166192) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 14228217940) (lf 7453367386077380771848) (lf 1597579)) (node (lf 1026919682362589316) (lf 12483117114) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 48933166948361) (lf 9150449850652492824628) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549880548) (lf 8265105231896812109908) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 112710479093893) (lf 1080958477897957420) (lf 720657308400746516) (lf 112710479093893)) (node (lf 15906218155) (lf 136354475212896) (lf 15906218155) (lf 15906218155)) (node (lf 62127843418185) (lf 1008906378532159542) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 1117015860944093280) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 116557292929096) (lf 972865486348337184) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 9150539909450900865052) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1144016568389795898) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 1130511268676403222) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 131951865233436) (lf 972891874627551294) (lf 6375612447)) (node (lf 1581216) (lf 8412670153098246389800) (lf 1581216) (lf 1581216)) (node (lf 6510223393) (lf 1116998268758081600) (lf 6510223393) (lf 6510223393)) (node (lf 3342673) (lf 1130514570432561222) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 1138794) (lf 8560262102494514708488) (lf 10000375941)) (node (lf 819750800968704134) (lf 14227767368) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113813212455107) (lf 8265096207105371308084) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584178223) (lf 1026937270118940756) (lf 7584178223) (lf 7584178223))) (node (node (lf 1433745) (lf 1116991672695062580) (lf 6272640665065582018582) (lf 1433745)) (node (lf 516143) (lf 139654620758136) (lf 516143) (lf 516143)) (node (lf 1008921229322190992) (lf 954863183674900534) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 1144050653250650214) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238822162438) (lf 1008923970718318603) (lf 8560081975002093977638) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 1144000075715657756) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 9371954898024021098554) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260711) (lf 1130531060154433562) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 131952670539816) (lf 8560199086184591867974) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 1026913080863129640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 1144030862041055304) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 7231754255613330292744) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926016521) (lf 1026906486276390940) (lf 5682272791614206427148) (lf 40134926016521)) (node (lf 97318121824393) (lf 13691076684) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871749) (lf 1008905279423381556) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792259289136) (lf 1080981565830021206) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 7674728322658879438870) (lf 5435957261)) (node (lf 106114751783085) (lf 819740900128636956) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544182333624451366932) (lf 1144014369366687798) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563509310) (lf 1130517864806744072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 8560199068592405823526) (lf 50031738740763)) (node (lf 8120705065) (lf 819747497198403624) (lf 8120705065) (lf 8120705065)) (node (lf 696397) (lf 1116998268757803072) (lf 696397) (lf 696397)) (node (lf 3473717) (lf 1130514568285077542) (lf 3473717) (lf 3473717))) (node (node (lf 1008911880453079184) (lf 112162266251316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878448541828) (lf 7084387488397454164012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 125351439925320) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3449251) (lf 7305604282303086018568) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 7305703361494888349704) (lf 77978150488493595035746308)) (node (lf 11611218053) (lf 12214648886) (lf 11611218053) (lf 11611218053)) (node (lf 57729259987013) (lf 1144008871808679980) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 112157300310092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 1080956277062172683) (lf 7674737324360576057356) (lf 1400971)) (node (lf 783720904639398026) (lf 139652339056726) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 7896071254737473241142) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 136347495743578) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 105562445135936) (lf 891797393312825370) (lf 1812127763)) (node (lf 1466419) (lf 85767947354140) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 864793389076840506) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260685) (lf 1130491477332590612) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 100066027552796) (lf 8191327243009885143088) (lf 88521223397517)) (node (lf 69823216705567) (lf 92365822427176) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621446862) (lf 105559962107968) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3342663) (lf 138001863180350) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 1138778) (lf 8560172030501967134728) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 112163071557696) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729796874249) (lf 1008905279020531764) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621449384) (lf 1008922871206723668) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7527046280383705464964) (lf 837768496066019380) (lf 7305793440084505690132) (lf 7527046280383705464964)) (node (lf 15906218125) (lf 131956697071716) (lf 15906218125) (lf 15906218125)) (node (lf 101553310987325458780586000) (lf 1116992771199664182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 9372026976508780085344) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 9328967752) (lf 8191246169420499304480) (lf 99516339626117)) (node (lf 12148170901) (lf 85769021243420) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348809) (lf 954865381624414266) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 1130525562327777302) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 100066832859176) (lf 1044953867785797694) (lf 4228112407)) (node (lf 4765294659) (lf 9150539916047970631720) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 954875276826345544) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244383) (lf 1130531063107223622) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 5903624713299868942348) (lf 13221666949)) (node (lf 26940786663433) (lf 15301640264) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532298) (lf 9150539922645040398388) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523702375) (lf 116555346919508) (lf 8523702375) (lf 8523702375))) (node (node (lf 1695883) (lf 864791188308672519) (lf 7969741119849947774998) (lf 1695883)) (node (lf 96768768688294) (lf 7822176177757792567324) (lf 96768768688294) (lf 96768768688294)) (node (lf 1728595) (lf 963870381855916086) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 1130480481410842632) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118208171532435) (lf 123154631229530) (lf 999890383050096678) (lf 118208171532435)) (node (lf 1107986125593821334) (lf 7084360464600666636328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007636) (lf 1116994970223165498) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 137999447212064) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225552) (lf 100067101294636) (lf 8560262136579375169606) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 1080956277062680616) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 1117010363385823304) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309935) (lf 7305577260705321746440) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205152082650513412) (lf 1116978478823964700) (lf 7453178237092054122508) (lf 9740205152082650513412)) (node (lf 15637815465) (lf 117661971955796) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 1144013269855158324) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 117654858547286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 7969885235038023893014) (lf 3288604689)) (node (lf 132504104607919) (lf 9371765730346996776988) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 8855446061760190873654) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 1103463281961631756) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 8560262118987189125158) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 918839884214009920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 1130531060959739942) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 864785693300752428) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 131948912361544) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 7305631303900850290696) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 882780298319216648) (lf 1335429)) (node (lf 15369314437) (lf 139650191573046) (lf 15369314437) (lf 15369314437)) (node (lf 44535120453641) (lf 819754094268170292) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 8412724216084984234060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 1144006673658003496) (lf 5682272796012252938260) (lf 42334217805837)) (node (lf 1417261) (lf 868442) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 864791190858891318) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 139646433312858) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1080969471201902599) (lf 7674728324857902694426) (lf 14161191059)) (node (lf 3959840787) (lf 8265060165114212745244) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 8855301948771138011194) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 137998641905684) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575444) (lf 112160655638556) (lf 972885277557686334) (lf 87971467575444)) (node (lf 96114251522628260181950494) (lf 7822338313941447966760) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918370892693662) (lf 1144019866924826688) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195211) (lf 138003205521470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 15033524320) (lf 8191246156226359771144) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 123158187999296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829040083011) (lf 918833286070501428) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177901) (lf 1080980466318393428) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 918833289358835764) (lf 7969885233938512265236) (lf 385041)) (node (lf 3288719399) (lf 16107044966) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 1080989262411546724) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 139647305891912) (lf 8560262115688654241824) (lf 810733704834072708)) (node (lf 3691405335) (lf 1008892085552283676) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769429) (lf 9371900854828492554298) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 1130496975293464602) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 112161460944936) (lf 7674755369545411149892) (lf 10805829783)) (node (lf 13624713411) (lf 92365822574632) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 112157031759944) (lf 123709958062240) (lf 123709958062240)) (node (lf 3514795) (lf 1130531063375659082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 756690508633669660) (lf 666609714825691148) (lf 319495)) (node (lf 57727112241161) (lf 16643981384) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 9371909858729212428340) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088205799470) (lf 1080980466318524500) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 1433759) (lf 100064618414134) (lf 7453250300183650320406) (lf 1433759)) (node (lf 62125695672361) (lf 9150359765465805717532) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 8855401025763917086774) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521933528) (lf 1130491476527284232) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 963857191810515078) (lf 9328967770) (lf 7969876236634862157862) (lf 963857191810515078)) (node (lf 3691421737) (lf 810740298748952616) (lf 3691421737) (lf 3691421737)) (node (lf 52232909840411) (lf 1144016568390074426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 1130517866417356832) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454623) (lf 123156845821996) (lf 8191327260602071187536) (lf 123708011454623)) (node (lf 117111747289283) (lf 9150666016837537234984) (lf 117111747289283) (lf 117111747289283)) (node (lf 195720049893444) (lf 6845841480) (lf 195720049893444) (lf 195720049893444)) (node (lf 3482023) (lf 7231799291609604079624) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 819747500486737960) (lf 7305631306099873546252) (lf 79174032212100)) (node (lf 1400875) (lf 14227914836) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 7527109351664846848054) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506722107568) (lf 123152148201562) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805715085) (lf 102263910252602) (lf 8191327228716233981974) (lf 10805715085)) (node (lf 132504104607917) (lf 8264979100320919928860) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098995421161226388) (lf 8855464076158700388406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 1130491476795719692) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 139647037456486) (lf 1044928579018145834) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 7527136365566029725736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451359) (lf 954868680159297600) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 1130512369530224682) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1116987273641525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 136347495776328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441023) (lf 747672309095251976) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 11275395112) (lf 7969741112153366380552) (lf 548869)) (node (lf 11611218083) (lf 12214403126) (lf 11611218083) (lf 11611218083)) (node (lf 963883583311200390) (lf 9371909854331165917228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243881) (lf 8412670172889455689804) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1138699) (lf 92368305455144) (lf 7674638245168773726220) (lf 1138699)) (node (lf 58827831861283) (lf 14362034262) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 837769593094619190) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 125351171489882) (lf 2056437) (lf 2056437))) (node (node (lf 14026940553) (lf 102263641948218) (lf 7453205266386399789082) (lf 14026940553)) (node (lf 132504104607889) (lf 7822284264148849655836) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1080963973644107830) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1130511268005314572) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 139647305891946) (lf 8560262121186212380714) (lf 1286173)) (node (lf 1126002723126591642) (lf 8855301938875533361192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105785658228184424395685918) (lf 9150539929242110165056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178821) (lf 1130531061228175402) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 13691314252) (lf 999873890375680008) (lf 1597575)) (node (lf 810742502202294404) (lf 12482986042) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 57729796874309) (lf 7822284277342989189172) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 9371954907919625748556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479126669) (lf 94567328858156) (lf 7453178241490100633620) (lf 112710479126669)) (node (lf 97318390292621) (lf 15033221216) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480378728646) (lf 918834384642572342) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2007269) (lf 8855464099248444571744) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1144019867797536832) (lf 7969741125347505913888) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8265096193911231774748) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 102260621770810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195157) (lf 1130496975025029142) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 125354795368476) (lf 999907975236206654) (lf 2214846491)) (node (lf 4362477601) (lf 9150503887250951602216) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018385) (lf 1080969471202213952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 1130517868833275972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 835595) (lf 8191291192222633558024) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 136352327729216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 9371864822732938641460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584178279) (lf 1008922871877861460) (lf 7584178279) (lf 7584178279))) (node (node (lf 1187979) (lf 98965375467572) (lf 693636810148102166) (lf 1187979)) (node (lf 385067) (lf 17046683754) (lf 385067) (lf 385067)) (node (lf 132505178579089) (lf 8265096208204882935862) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130743) (lf 136347495776358) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 8560054953404329705510) (lf 1237015)) (node (lf 34638307581975) (lf 85769021341724) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 102261695660090) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162407) (lf 1130514567479771162) (lf 3162407) (lf 3162407))) (node (node (lf 999887088878043286) (lf 125355600674856) (lf 8191327254005001420868) (lf 999887088878043286)) (node (lf 15235342531) (lf 1008898682622050344) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1026937269984591944) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 1130531064717836382) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 7969660049559096819724) (lf 1630343)) (node (lf 11879653543) (lf 123158993305676) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1116991671688183860) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161841) (lf 9372062998708729348180) (lf 7584161841) (lf 7584161841))) (node (node (lf 1140957193) (lf 100064887095350) (lf 999881586957074454) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 7084369465202851627036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 100062672404534) (lf 1744981) (lf 1744981)) (node (lf 16779215084) (lf 1130511267736879112) (lf 16779215084) (lf 16779215084))) (node (node (lf 32437673631771) (lf 136348770959450) (lf 7969885243834116915238) (lf 32437673631771)) (node (lf 4362510377) (lf 7084369471799921393704) (lf 4362510377) (lf 4362510377)) (node (lf 794709) (lf 1008911876090298432) (lf 794709) (lf 794709)) (node (lf 3309873) (lf 137999849865254) (lf 3309873) (lf 3309873))) (node (node (lf 864779649745649808) (lf 102266661453876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182341) (lf 7084369473998944649260) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 1117015860944044104) (lf 15906709733) (lf 15906709733)) (node (lf 3375481) (lf 8559964864919107715080) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 12080701492) (lf 7305676339897124077576) (lf 286739)) (node (lf 15369347235) (lf 12214550582) (lf 15369347235) (lf 15369347235)) (node (lf 963883583311200390) (lf 94565114265644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 1008918473160212556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 614411) (lf 92368305700904) (lf 1044912086343729164) (lf 614411)) (node (lf 90068884532267569981440010) (lf 14362165334) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 864791188845625398) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 1144039658134208602) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1144016569262653498) (lf 8191102050933888303130) (lf 1204243)) (node (lf 8855301943827497320592) (lf 9150449837458353291292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748167) (lf 864793387868880954) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 1130525561656688652) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 92369446043676) (lf 8560181059691454447664) (lf 15944730714125)) (node (lf 69823350956087) (lf 954855485617012776) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 9371909865326282195008) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227975) (lf 1130517867491098672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 14362402902) (lf 7674728314962298044424) (lf 1335443)) (node (lf 1026919682631024772) (lf 136351925076026) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566376) (lf 963886875335639124) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 112711552966797) (lf 1144008872681259052) (lf 7453205263087864905748) (lf 112711552966797)) (node (lf 11879686285) (lf 139653010145376) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 1026920777310076982) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 1144037459110969440) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626131) (lf 9328869448) (lf 1044923081460006944) (lf 99516339626131)) (node (lf 12550824083) (lf 1008892084881145884) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 918836585410691130) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 1130512368188047382) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 136349911810076) (lf 999913472794427454) (lf 2080595991)) (node (lf 12953452704) (lf 954855486825070632) (lf 12953452704) (lf 12953452704)) (node (lf 53332287299617) (lf 1144019866924957760) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 1130517868967493702) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155205) (lf 16107233392) (lf 8560289124092278980616) (lf 1155205)) (node (lf 819750800901554310) (lf 14362001480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263389532354) (lf 954862083894837300) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751527) (lf 8855464092651374805076) (lf 8523751527) (lf 8523751527))) (node (node (lf 1695889) (lf 1116991672963498036) (lf 747680005676646422) (lf 1695889)) (node (lf 11879702699) (lf 6715371533333206204444) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360118928) (lf 8855392018564662329398) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1144050661371592886) (lf 1117024657037197418) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256777044239291965446) (lf 117654589980683) (lf 891803990382592038) (lf 10256777044239291965446)) (node (lf 100617260679318) (lf 9150666010240467468316) (lf 100617260679318) (lf 100617260679318)) (node (lf 1117015867454570708) (lf 9371972912422530613306) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309863) (lf 1130494776672829472) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 136350717116456) (lf 7969930297422576746566) (lf 10625612834976808796176)) (node (lf 1613893) (lf 8855464068462118993960) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 117653784674376) (lf 15369789603) (lf 15369789603)) (node (lf 3228009) (lf 7453115184498247565320) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061023700435124228) (lf 85771235934236) (lf 6125012663782550487052) (lf 9740061023700435124228)) (node (lf 128104984289447) (lf 131955086458956) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 1008905279691817012) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 1144031961552732246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 7969876227838769135638) (lf 2214731785)) (node (lf 132503030849709) (lf 8412535038512355262492) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8412724203990356328502) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114808566) (lf 1130522262853320712) (lf 17114808566) (lf 17114808566))) (node (node (lf 50031738707987) (lf 1144037459983581280) (lf 7969930279830390702118) (lf 50031738707987)) (node (lf 1405158271735988264) (lf 819747498003709992) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 696349) (lf 1144019866924679232) (lf 696349) (lf 696349)) (node (lf 3522869) (lf 1130517866820010022) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453062800) (lf 116560312827956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276495052932) (lf 837764095804915756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 1080989262411497544) (lf 7047274567) (lf 7047274567)) (node (lf 3473785) (lf 7674539163777948139528) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 7674638242969750470664) (lf 1106053)) (node (lf 15369347241) (lf 12214681654) (lf 15369347241) (lf 15369347241)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 1080976068271882316) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1663115) (lf 1080956278874701864) (lf 8560226075896518934540) (lf 1663115)) (node (lf 837765199746654346) (lf 15033172058) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 647239) (lf 864791190053584950) (lf 647239) (lf 647239)) (node (lf 2056419) (lf 139646433280090) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 105562445234240) (lf 972862187813453850) (lf 10134659219)) (node (lf 3691421747) (lf 1008892084880998428) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 8412580091001303466042) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 1130494775867523092) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 102265050841116) (lf 8560262124484747264048) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 1080956277062434856) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 105560230543424) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408201) (lf 138001997414462) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1089541) (lf 15033171975) (lf 7453376393276635529224) (lf 1089541)) (node (lf 30239724216359) (lf 116561118134336) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 1080962874132201524) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 1026937269984641108) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046286980976582794) (lf 864790093561856052) (lf 7674728321559367811092) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 136354743648356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 1144014369366540342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 1080989262411513956) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 9329000520) (lf 8560181050895361425440) (lf 117108525670533)) (node (lf 134152566751380) (lf 1080949679992815644) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 8265096210403906191418) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 1130531059885998102) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 102265856147496) (lf 7674737355146901635140) (lf 6375596055)) (node (lf 5033730115) (lf 9371900844932887904296) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 963882476215304264) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 1130517869235929162) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1613957) (lf 16644137080) (lf 6124985642184786214924) (lf 1613957)) (node (lf 57727649128487) (lf 835656) (lf 57727649128487) (lf 57727649128487)) (node (lf 112163810721930) (lf 9371900851529957670964) (lf 112163810721930) (lf 112163810721930)) (node (lf 7181492303) (lf 1080980466318491732) (lf 7181492303) (lf 7181492303))) (node (node (lf 1302663) (lf 864791193073483830) (lf 8191102048734865047574) (lf 1302663)) (node (lf 1450033) (lf 756690505345335324) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8412679167994082541622) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456473) (lf 1130484879457419272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782145171) (lf 125353654517850) (lf 1044926379994890278) (lf 118209782145171)) (node (lf 135252212498582) (lf 7822230227550390878248) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376087627) (lf 1144016568390041658) (lf 6376087627) (lf 6376087627)) (node (lf 3260715) (lf 1130511269347491872) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516209168) (lf 11543314476) (lf 8560289158177139441734) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 1116985074618515496) (lf 55531042086981) (lf 55531042086981)) (node (lf 195720049893474) (lf 1144031961552699464) (lf 195720049893474) (lf 195720049893474)) (node (lf 3342703) (lf 7674512142180183867400) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205152083120300038) (lf 1144000076588236828) (lf 7969687071156861091852) (lf 9740205152083120300038)) (node (lf 15637749897) (lf 14227816532) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323533) (lf 9372062981116543303732) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506990739664) (lf 1144031961552830550) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5436088337) (lf 864793392365174842) (lf 8191246163922941165590) (lf 5436088337)) (node (lf 106114751766697) (lf 7084387479601361141788) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098997070630109380) (lf 9371954895824997842998) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 1130484879725854732) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 9329000550) (lf 792726997066711082) (lf 87421711769747)) (node (lf 34638576050203) (lf 837761894499958824) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 8855355995265201438784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 1130500274902138922) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 125356405981236) (lf 1400995) (lf 1400995)) (node (lf 56630687899719) (lf 864785693569187884) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 136347495743560) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359103) (lf 8560009900915381501960) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 891787497708175368) (lf 1597573)) (node (lf 12148121733) (lf 105565599039546) (lf 12148121733) (lf 12148121733)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 1008918473562914892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 7305586274501646270484) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 16107044954) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 864791191127326774) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 1117024657037197402) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1080969473014235200) (lf 8560172040397571784730) (lf 10403111059)) (node (lf 12282405043) (lf 918820093004709916) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 9150449853951027707962) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 1130514567077117972) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 116558702215196) (lf 999906875724562494) (lf 87971467575436)) (node (lf 1581121) (lf 918826689000734760) (lf 1581121) (lf 1581121)) (node (lf 1144036915261587614) (lf 9150593972437638709312) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244363) (lf 138003608223806) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 15301927012) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 125357211287616) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 8265060178308352278580) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1117009263874228308) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 963869285632622644) (lf 8560181044298291658772) (lf 647185)) (node (lf 4228259887) (lf 16643981414) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 8412634131997808754742) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798647) (lf 1117018059967381604) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 954875280517398604) (lf 765703200279183398) (lf 954848892909928580)) (node (lf 4228309031) (lf 8855446047466539712540) (lf 4228309031) (lf 4228309031)) (node (lf 66526426865737) (lf 9371909862027747311674) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 1130500273828397082) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 116559507521576) (lf 8560199085085080240196) (lf 14966595743)) (node (lf 14161584323) (lf 92366091010088) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 1117004865827602504) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375461) (lf 1130525566220091472) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 774704907143184412) (lf 7231790286609372577804) (lf 581639)) (node (lf 3288670217) (lf 17046683720) (lf 3288670217) (lf 3288670217)) (node (lf 5436448843) (lf 1008905279020679220) (lf 5436448843) (lf 5436448843)) (node (lf 13503584177087937364014) (lf 1117009263874359380) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 1695903) (lf 963870384875814966) (lf 7969786155846221561878) (lf 1695903)) (node (lf 62126769446957) (lf 6715425576528734748700) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 9371909859828724056118) (lf 14295916739) (lf 14295916739)) (node (lf 136905574121688) (lf 1130494775062216712) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 963870385950048390) (lf 7114276871) (lf 8191237165519779430438) (lf 963870385950048390)) (node (lf 8120623157) (lf 810740299017388072) (lf 8120623157) (lf 8120623157)) (node (lf 794715) (lf 9372026955618059157562) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 1130525562998865952) (lf 3522861) (lf 3522861))) (node (node (lf 106113677893777) (lf 11543593004) (lf 8560262142076933308496) (lf 106113677893777)) (node (lf 125907840311491) (lf 9372026945722454507560) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241507) (lf 7114276936) (lf 15638241507) (lf 15638241507)) (node (lf 3506545) (lf 7305586267904576503816) (lf 3506545) (lf 3506545)))) (node (node (node (lf 756683911430455428) (lf 837761898996252712) (lf 7453205258689818394636) (lf 756683911430455428)) (node (lf 32438747504683) (lf 14227947604) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 7822257256844736544822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1085497268139327664) (lf 123152416637018) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456909) (lf 1008908580441292858) (lf 8560262110191096102934) (lf 11879456909)) (node (lf 132503030833297) (lf 837755299711893532) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070629994644) (lf 9371972910223507357750) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3318163) (lf 1130494775330652172) (lf 3318163) (lf 3318163))) (node (node (lf 711654513434574986) (lf 139646433280011) (lf 8560172049193664806954) (lf 711654513434574986)) (node (lf 102816351084699) (lf 7822284270745919422504) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 8265096213702441074752) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 1130514568553513002) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 954857685043019820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 139646433312840) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539327) (lf 7231871349203642138632) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p39792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fde3fc87f724d14e4679e86371e8d4e3e0249280a413482476d538d85760af47b1538b808e4a029b4c49509224da29c4c0fb265d4e1e06580d1250d4e169c293871dee062477d53878322062c78953859e2a3ce40c78efca5c74b8c9c1c05d0e421d34062865b0481491e0249246a7033dfc9228f7ca6ff1154235845b26fb00e4050537b83e617d4120537980ba4a4c11f85f51ef94dde3f2874aa6eb0524793537381e203ac76a53718fca1c1a9b7ceeb248a3ba29a9c05d04aa4d4a9b6c6371ed94dae249849726d33db49228f6aa6cf016c06292e902a14d9637085010a12167c7b9536381f203129aac6e50cf24d547de47758ff21dd27dac5f10bea3ed29b0c3bd09054b6607880eb25b24a7476a4e758a1239d29afc3431a0111ae04b924508aa3c242358faea6bb03d40788edca6b71b846d28da70c9e36ba9acc5051cd54d5e0c38172a6ab199c2f88d029a0f1b846848d070c9e34029a9c03b00dd4d467b685f51f594bd697a80a2a69f1fcc388534da51a0b929a5cf3b1e8e17d49228f44a6934cac91153479f5e4c247df53458bae4a8634192a10f7d4d0e32786471d394d0602780b0a67f4a7c780533d811a01740f9931505161d2499dc7f30ea54b9e973874aa673078c1d8533780ba4c52984c4a526114cd63248e96a667069c0c580c501424cc638d87f10e1d4cbe048804501614cb637186e11aae19246a8532b80c64ca603e9327808a011c0d0529d89364a7296fc493092e3eb2380c7950dff031438087248def1d1c3a786f70dfe1c0c3c992dea64b1c7c0625323a5b20b0437192db1e7a3df47c08ee1092e19a47498d5302da1bf6062871b0e3e1bdc37e87030f1e4b7e96f8072a6431f943c7531f8b36148298ec74f0f721e4a98dc05d00be3daa98cc4a30b3d4c5e0f8829aa62b07cc11e529d81224a72989c3b92623142420153098dc24c22987c5f507f94c36017829aa6174b247a953098a3e167a983c493092e4c167c692451f1508c60498230a60700e407392d2a603011c91052ffa48a3eca97ec72d02914bee0819284a5f3016c078825f018a1c6c38f86f70dfa1c0c39692f780de000c0a452138092484a173c2e701894bd638887f30ec501ee023807aa5e7011c0818084a5e3025c24d80e2a5df4ba406252e5a5ca0312976c7e50e59369e3708db11b5619546d34b8781ea0e9c9474b858dc22e145c58649170d4bae032807ea5d31cb4973c7e50e3d4b9639092e3a46a0522173c72305ce1d9e37f8766a5c3097c76d52df800e0ff296ec6371e614b6e045808d1e794b6607c80f11dd94b5e0488199250d4b563f8872aa5a701bc968c0c525174a2c38147378fa61cda967c6e303fa0a6a966c39f039d490692082e2a59706bc0a452c9832a4aba963c26900fd4b161d382e2a5871fc43a352c180c201ea95fc7f30e654af60fb829aa5771fc43c552b98fe61c7295bc73d03a14a6694c8722a56b0314959d28b0e794ac6022807ea55f1b8c956c09303014aae08b815aa5531cbc3e9874ca54f052403792a58e561fc438152a38fe61c9a950c7f90fc14a7e022807ca53b11ac22a522d812e48b294dc73103e64a6611d92978dfe1d3a94ac1e30b7d4a463a780c50dfe1c8a118c6e3252108a6114801d04614a4e0f9823aa523047c0c2528f85c64a36062876125171fc438d528984ea0ec2943c04d01614a16024807ea50707d4123528180c2020293fc68f0d0e1b6293ec0fb00f949ee07d807ea4f3040c03d52778dc649d60498184a4e71a6434784090816129429252718776481420486db894a16ea100c6a90a8a1b6a0ffc1ff04021a8a937c6a90dcd49b6258866ca4d71ac430486d4a4d31abc376476b8fea1daa932c6ab24c9499e35e83f70a15499618f8336a4c71b1c92f526183f200d235dc6bb0dd9497e35286daa4bb1b8436186ee8f631fe43d8525b8dc60e0c1c2832d0529496692986a2a4af0ebc92ac30705ea038a929c02f00621742928c0a703c2067a927c6970d121b9a926c2d30529134e31f83e308f5132e26580cf09a5492e35384f6a493006c01883ea8a3b147c28e8126a48f018413b808088a30f0c2285245812e12841e18458a487490c822841b2075490e91d9049083e40e2920c7470fe21d821c3c6e3070d1dee3f8877aa47f1b84373523d819e037c0f4523b8862106481f523980ce102291bc791246b1f4c397523381aa036c01a41f983f207ec35145238a46019c2508408a463019c2508406a45f025c778922d89461162915c6c30d8a1652914c103037a079a913c6910d3a1492912c1bf0b2d488e08181bd03d14886081921f80c201f20f7c117027d07ae0f780cb03d51b7e35286dea43b1a9436186daa43716dc90cc49f09a1485e37086e31ab94856030810504e601fa909c06104ee01fa908c78b241f1fc43d3520d8d8618b2228c09709421142294c5290d26148a905c49f09a2032c2cd52099dd615747785207a40a148a8fdc097077a47ea902c49d0b33019c1dd84088b2b166406f8594a4070184083807ea40306fc2db91ff893e166a8fec061020e01f28fdc467093611428fcc49d080d47de1128211006947d60fe8292a3e71fa43e0c7f50f8147c632186e6a3df1fe43fb51ed89be138401a464d8c96193406251eb85be19b28f4d1a70bea45528f3c1fd05a6093a8f2c2df0541) (ReplayFast.packedGroup 6 0x5723c4c7e50f114f4e1678f628f2b1e0c3ca42a781221b8c1538296a6634cc406253d18e3a03129d0c0ef01ce3d3c9d08efea79f044c0888f3b04623c929e6cf7727970ddc7c453c9812a212a9e3c6e3012a4eaa9e2c1f5044d4f0602c80e727814f0e0658308a783027c03893bfa6e21c4a9dec11502914eee1bb8288a77301946d053b7811a0a220c0c0930dc60b4418480cb01fe06049dad2770232068a9d5c2cf0535212e371884a8eef1fd43bb53a780b203bc0d481cf02924b8697687408e4f1a1c11893a7120d1a1e39393ab1e7e4b843438f130e4e09449c553b380c2011c082807ea7631e3c1fe53ab920e1a6c3478353120e1a6c34793ab00c61c9c12892b5120e4ebe34d93ad8d1e0d4238cc7ad0f061c629d5c2d106a14ea63ac87b90e2d4e6e07f82af06114d0604880ff055e4d0237fc6ff0f594a2e03081a1264e49ea425c1fd05a60a6a343c12925161c9c12886870d1e27ec1b5884b158a1b649238edb04b2097c79d8f3f05a24ad60fa8248a5171a1c34d8336a50708c49cd521785a2091a611c0c5251601c25f4c01b008a068c0c141d3a56a074a483c90717d21b8450b8393158d01ee06580d700f5241e5f486e3242e241c94193a91e42308c08b815b038a1bac7a553a984624a0c90b8be91846046493b939b83864b3e3758f3498471b8c343869b259e0cdc61152cf8dc632241ae8726a5071b8c644834117d13686168928297ef037406581bb1b420c225f4ca1717d2290c343869b0dc63d041d6809303762fdc0c28119066d368615781a297ef1c9c1ae89fa97d31c9c1b08a168fd71fb43f54be38e4603123b1cf4104623caa393c9cb029b1b8c0a687ff27361c9c1188da11f123cac02d87631eaa06a45f180dd01be070c7cf8be91ef20a6c96780331ece116415e8f99011e12445c34be989322fa25f1c2311b423cac3b18f550352016c7c4939b0dc606140c0802f006204640d18be31ef22fa4242849308b23e625f4c2bb011a2e1a5f1c2311e5606a402d86e31b5a0a6c05780e1057211547cc808f09262e1a3b1d39b1b424ea41188f2b00b63e2437086e3037606140c092c9005e00c408c81871e0a3c7404480eb007e027c38887f30e3a1d8c5f1829b01c20ae422c82e51f3219a42498f9b018a48040db8f9e97c71a1c34d868f0dca0adc5fb8353066e2fa41ad8be2a7533e24371839f075e06ec0c28181259200bc08c81871e0a3c7404480eb007e027c38887f30ec60b8c15c82bb27470a6c7bc4da184624e8c6d093a78d361a3c1a953a38d361a3c1a98c9f873e1b8c64f93a3242d36861d58c158dc64e9a5f7c6691ab11c9e3ff814d17de1c9c79d4bef9e821b843718da117de30541c683ab17ed368679f8f410d0e1a3c135821707561b647a683a11b424ea46d253a7993e346a393c7ff04660eac393539b8dca025404882b711551c9e3ff8f3f1e821b8c3938f410d361a3c1a88c9e93bf0174371929304764c5c79e47ff829a4e6c34d868f13be3d049d382f70ffe327a9d3c9df1e824e6c34d868f0dc230541c987ff17d1327e3708c9f07120e4c6d74c9f8dc234241c68c9e93bf08c49d382f713bd4e9e34d868f06a64e6c37093a7193e36bc1c993aaa74f1a6c347835327361b849d3838d071234229d3c69b0d1e0d4c79593a7142d4e6e34d868f0dc6485c5f782f71a364e6c118835319120e3c9d5cf2b274f0d0c9d6539ba7363d020a6c14d0ef14e8e1c78c88a737485c34d868f0dc60e3c64487ff84ce0d423bcc6e314591c9e1d08d1a863b1ae42bc86ec829b1c9c9d18f4104623cac02d829d1b5a3de413f93a71ece4a4c3a787b90e621a6c347835919ce4e6c0a69277034a070c7cf857b029d05369d187271e8208c4795805b053a36b47bc827f274e3d9c949874f0f721cc49cd831d0ef21e143ff810f029205340db86b90dd94e9e14e8dad1ef208c434d868f06a6099c7c483ab053e327c78283a727423d52393d3a3275608c479593a7275e1c9a9d3c23106863caa9ccc4931f3136b604986e3274d1c9e1188f2b00b6024c14e86870d1e1b8c7b3826903ea09ac1338ee505321b647c493971ef203c414f806f1e0a1c149ca87f31e3a1c9c088939906b60d7c6d653af86860eac9d6c2671ecd4eae9d18f40a74f0a6414b802f01ba49da18ed3a306394e9604a81f705314e8e9d193a5274e0e3434d868f2756099c1a88a16a7571a1c34d868f0756327c1a8826b1b4a1b647a68dad0c1235a29d4c5fd1b594e9e3708d090d361a3c370835104ce3cfc1d583a11b5d4e969d186e107260e246d783ab04ce0cfc79d53a3a7460e4c3708ac6a74708c49cd838d0462024c34d868f0dc60d4c6738c9f075a06ec0c081e30abe33ca9d0c1bb25914e6e34d868f0dc20d4c684431d86f20dec18e831b063209fc9cd539da5ae0ec29cdd39b27394e7e02280fb243d4e7614e8f411dca4e7478282311e5603ec99781951eaa06a402d81490e5e1f4c3a6929304d23d9a9cec29f04e63e229cdcf41273a3d540dd92c91e0a039c9cd539d81de4e6a118c1c104614e6e9cb8059053a01bc38187050fe21fcc3a3872725263d9c9cc8f05053e099c7c4539981261b8c9ca8f1d025a061c0c081830196006c058539581261b8c9ca539781261b8c01c803b1e0a3c749cac119032e060a9c9c31b07260de296bc0fd25ad)) (q (ReplayFast.packedGroup 6 0x1fc4381806f04a20eb40c0540d81ce502c9fe8bf7034a037c06b8059013e1c4c38887e50fe61cb438e814f018a140428482c5081a3e5aa05d3c927fa2fdc0dd81c3034a01647cf8f5f1f0a03bc04682c52816031438d871f0fe21f9439e872d074608d2a05c1c32813124c7dd9245092e3eca9fecbf703864ff41a08f9ea80718dc7dd53fd8182037406886e327fa4da495e8f62a6d303049b48f672742059439381a500b2023416280c50e3e1f943c7940326d9501e01c803b1dfe4e5478b540580b200f42178070a80703049b48bf701be034402c924508b23dac1d983bd0a120fec20b8f68a8030e9417453ff86823e629fec33917ee4ff41a093e981be037406b80d127d23e629fed3c917ee0594393863706823de25fbc0c102ca1c9c1188f2527923c9c5fb833925ba037c06e80d701a24fa622c8033049d4c4620b83fc97ef08c40e18f3527ca3cac0608f2527923c9c16281bb1e4603bc0d28059011a031439087d30efe1bac21ec3a3073508de2d584ba8183059439381bb038608c40d280dd01a2016434d868f0dc21b8c1198359018208dc7918f2b1e6a03bc16493e526224fa45fb80c51df21c6c38e80390fe21fcc38786f9278e3c9c0f9843d0306061c04f82830dd632329fac0dd01a21b8c949823b262e3c9a988c231046e3cac16481bb1e4603bc060869b0d1e08cc1ac81650e4e01641d78f2904aa0e9446c9282846f06ec034823726224f8e077935d1ea54c4611b80c104621a6c347823306b2059439381bb0386069406e8059262209547c48f931ea64f749f187d30e5e1d0c9fb93ef04694c4606081a526220b2447852a781ba0344371929304764c5c7a848f180b24bdc3dc874f0476003c00292a6846f03040e181a501ba034402c86e3046e4c4416493f511e24bdc3dc874f252608ec98b8f84a5ef0164385873125ed4fd611b9311059203040dd81a501ba016407780e71dfa4e541538f151ea2044494993d7a5520522478c23726220b2406081a500b223c43e987210e9a08ec00593d691e308dc98882c9018208c434d868f04660d640b287270376069402c86e127ea4fdc3758b7311e24ff417c8d0b0c8e1934973d2e7047d4ff637086e3191a36b45f582831ea14fd611b9311018208c434d868f04660d6437093ed8dd633b2988c0c104621a6c347823306b206ec0e181a501a2016437086e3272e3d547cf80ef00de1c0c38387090fe21f943e9872b0e824fdc0a4814f19da043c2bc93f4846f0594393825104ba08dc98893ed1f414c4606e8251046e4e6c98853ef8dc21b8c676838d19054c4602c81bb04a209749f781650e4e037406f81a503860304118869b0d1e08cc1ac80cb046e0c4498893e30fa607cc04680d10dca18dc9fe8fbb1f8e115422c867526c14ff616480c104621a6c347823306b206ec0d280590dc2126437580c519da1c7c3f2874b048217d49fb93fb9eb649147ac53f78e861cbc0d280d100b21b8c0a4814f021e15d49fac183030e0742988c6e127e24f1c7c293f71f0d08de0dd825104ba4fbc06082310d361a3c119835900b20e7c11b82c926224fd49f853d9a7b24fe6375839aa7eb06ec0e186e1278e3e147c393f527ef19d47c085bf0dd616ac67b53f5a78e069406580dd061a0abc78084990dd60224062839b0e424fce3e9877ea7e34f1c7a853ef8196037407780e701e63d8477e8f5d055e4f9e33a830ca6230b2406081650e4e06ec0e181a500b24f8c3e9872f0e861dfc1cd82350dd63d7a11ac1a501a201643718234846f03040b287270376069406880590dc63d5407793c71ef24f8c3e9872f0e8608d60a481cf021e4f9a060c1650e4e06ec0e181a501be034402c8235068e03047aa8f9f04aa08dc11c80ef1f124f1c7bc808d093218dc0628f990e3e491422c87e51f2e0ecc3c79310a567031495981d4a7db4f1c7bc80df0196037406886e506224e6c33a86371f3223d622a936108b108d60b28727037608c402c86e10dc63c8c79580ef059208d41d792cd04aa0e9494188f507262492941c23103763c8c79583a503863cd49f281a50dc21b8c947829d1b5a3c9c14192831a4108d61188bf71df200e40e18f3527ca3cac16481bb1e4603bc0d2805901ba4fa4062871d0fe61be438d87f10e7a1c0c38781650e4e032c06886e300de094411a843d0306061c0e7809f073e4fae14e8308887b08c40dd8f2301be0344018810f0232116400a8f111e6210f40c880a097ef08c40e18f3527ca3cac16481bb1e4603bc0d2805901ba4fa4062871b0fe21cf438193951e2200ec037825117ee4d029f4c08d01123c9c1538ef8a7cb124424a8f31248a3cba060c1bb01ba034402c86e3068e4e5c7aa80ef00de1c0c38287f10fe61c6c395871127ca030415e82c31f123de46d682a705360a74782802f013e4f9e0c38182a7cb06ec7aa80ef03863e7c0d2805927ca3c74088814b0a123e5c9228f99011e124406253e583763d5407781c31f3e069406f80d100b21b8c9ca81191e0a060c0448187018a1244245849526fe3e62966cf89068e3ca25fbc187037608c40d28f23259a2fda9f1c2c303e60234390874d018a195c12053e1a5da1cd29efcc9f1a354ae600a80c525721be23acc7b90eb14f763718f7727b7025495e53d98f021ee439193d7893203129e3c1f7278d4f5603181c50a2a) (q (ReplayFast.packedGroup 6 0x344371829725b6069406580590e4e3cfc7a68f3d061a07cc33a8f49091a18dc062934b0e3e4ddc1204bf78dea069416c894d028e1a6c34783590302072406086e117ee1c9c79f93c7055e3cf40cf828105fa18dc9a58d050c92340a5fbc1a501de0b240e48059011604549de93a70e5e1cb40c387d30fca0a04390877d075e0bf4062839702d6339c3258ce88deb0b640e481470182071c0c081a500b23cec7b38115277a1bd49d3872d1dfe061c0c487e51e2e1df49c382ab1ec60b1447ac377072d0b661a182d88deb030479d808b030203bc0d280dd01a20164371818b039e1bd43a183770fa63d8c38a8297053a00e404f46f5822a022c9778170830303bc0a380c1034a032c0688059073e060447a83471e82022c5fb92fd26fa4da47cd86f5006e00e401e8f051f2a02cc9a0846f259a3e6412a82bd090e4b4403b46f581823d0408a808b01de069406f80d701a2016403887030fe21bd4395801502960ecc28084591f320ee42038f96a6d34bf40608f41022a022c0e48147038e03bc0d280df01a20164370936900e21c0c3f886f50e5600540a583b30a0211642ca8f990b424e0a9b4c0cb01a200dc01c803d1e0a4da47ca538381823d0404580ef034a016403887030e0e1fc43f286f50e8200540e883b727063e529bec0dd01a21b8c0f881f327454bf60e481470182071c370937d1f364bf47ca8417085a3e5c7ce85130b6616529bec41d08664e347cb85131f394bf60608f41022a022c0e48147038e03bc0d280df0196016497e814b0e561fc4387873d270607442d084cd08b611d49be8f04a707032c068818903163c74782804d26d311d405952fd81be035c37085010b2a16cc7ce850726d23e5a5fbc0c10dc20d1c7a081150392051c0e380ef034a037c06b8059030e4bf40e887410fca1c1c3968bf7029614042ca938d1f3616cc7ce8507085a4e0a9c6c0df01ae107421493839f2e3e549b4c3bb080d4bf60e480c1033e1b841a38f41022a051c0e381a501be032c02c85a10b2a14040a5872b0fe21c0c5fb92fd1f3a144c7cb8417083a3e547cd847509994bf62d080df019616bc7cd842d099a11d47ca4bf7839203040cf814701de016403b825104aa2fdc96652ef8dc21cd439987e50fe61cb439f814b03a22d3628085a10b2923d60c082d986823d9a0c0c39f01de03040d2805903020a0479d808b277a1cac39787f10fa61c3c381872126d6031407780cb01a2016416c806f006e00e477f934101623d94155938c85b3030479d808b073e03bc06580dd04a20b647b2934106123bfc14e838b80724bf2140c0ef0182069406f80cb01ba03443728281129a0e2c79f8727278e3cf416188f104a209741888f4d0cea23d49c8438b834a2534077805901164ef439787d30e420e2c977494d81de095415e88f0871701640d293bd0e5e1f4c39587f10e1e0a04077894d071603bc06580dd00b20944184829d26d20b2c5a653698116037406886e303e2001414d8f0125fb062c04f4b4d8e42022c0d280c50e9a1b8437182410cae4e0c74e8d5d02d62d324a6c059034a4ef439787d30eae1d34390808b01de032c06e81f305860314478824104a20c2414e865705150a0607781a501ba0164140808b277a1cbc3e98721129a094412a939b25df069406e93dd05864c1c0624181873e0724060819f03020a0404581c90182067c02c81a505024ef44a6825504a21cb43f28735022a061c06e817117ee4f2c9ee4bf781ba4e6a4a6c0ef034a0e2e16588f0850303bc06081a501ba0a0447882bd05863cfc1538f3c8503030406e825104aa4e6c79f4181839203040cf818701de051c0d280df01a2016479d808b022a4ef4395872f0e5a1fc43e987e50e061c8439a817102e606047b6924508aa4a742378f6b1ede3da420e803d00e1060604581a50d361a3c1ac8f67193e0e2c22080c48183069406f80dd01a21a6c34786e30462070c0dd80c117ee4ff40c0835927423d9c7b98f4f280e4da47b18dad05360a740178033030611640c38f6d011e0a041d293ef1eca4fdc15387d31dfe1c5404f4281a80e4e840e793a70e864f3c3e98f170e2a4e5404f8efe83032fdc0dd81c304624f24a0582350932060211ac68f0d320234044808f1ea23c047bf9381248a4a74284852b0b7e3e042d5894c83034f249fe8bf70376069402c81811ef23d4407782cd018a1c7c11a87e500064bf211acbf703764f247a880ef1ef2502c9fe81a50196037406880590dc61c6c38f87f10fca1c3c381873d0e5a01bc0a4823504a2043c1cf83a503063ddc0c38309281e0a7404f418185024ff45fb81a500b20604001939702920b14977418185024ff45fb81a501ba035c06880590dc606040c1802f021e052439587f10e0601bc9f1c25104910a060738280830306ec034818127c60604a08818728164ff45fb81650e4e06ec0d28059018a1c6c38f8721281e1fc43f287d3281a1cf4396877f053e0a0c0a78f531f1207442bc839ca8230b1415d8f888303061ca0581a500b20604140940f058e0312a07d3fd17ee06ec11881a500b21a6c34786e10e361c7c39087f10fca1f4c39e872d0292053c088940f27ee07442bc835319d9503e77e93951e290a060b28727037603bc0798f5d1dfa4a7431b8f5a8303061c0b287270376069402c80e7281a0a7414080c50e36) (ReplayFast.packedGroup 6 0xe2c1d7849901820694046806b1e763d0479c8f3f03e609541d293868717126438b80c1034a037c068805907161c9c9e392db1e7a4e440628637248a116438f934b1e8a0ecc1de87e51e861e3c988438b830206f403593f109321c5c0d280590116031438f87e50f1e01ac0c687210fa61edc38d87f10e1e037406886e30b4a3c1c3758d150aba3dfc14b82a7053a0e2c7854f078116037406886e31ef20a5c153829d07163c1268ac1a501be035c2c48501278e10347be45a589321c5c0d280590116031438f87e50f1e01ac0c687210fa61edc68a8f671eda1bac2ae85a50b0934562fa93c717ef1b847bc8f7f0dd6157474b418d81be037406880590dc610ec22c803307660ef414d8f7b1ec634549c0406b89321c5c0d280590116031438f87e50e961e3c38e87f30f3a1ccc38d87f10e1e06040de80df01a20634922845508b2116c1d98bf7077a12a494e8f2d1e0e01ac784818b26fd3c1e0458f691dfe00f40c580a080d7022c02c85f5262a0ff4035841726663c1a796c0591e9e3d647ab8d158bea4c425fbc0d101be06040de8499034a016404580c50e3a1fcc399879d031a11641d992450e3e1f943c78bf71e9e3d747ac841d261d2fde1408181037a16fc06880df0932069402c808b018a1c743f987330f3a1c843e9877f031a115422d92450e361fc43d3870f0dc21b8c5fb86eb06ee0e646ab8d4d039a16ac9bf85f51edd2fde7cd8f970b56107425a418d811612640d2864d13be3e642ae86370319277e37086e30dd60ddc2ac8d4a8c9b1b8c3268f548e8f18dc6a34717830206f414080c101ba1b8c07780f101ce03cc79c8f551ebe3d4c77e8f5d054e4a747a8864d9eb60ddc31b855d1a8d06060c080dd01a21b8c32692bd1e4d195e948823c8c9b060479282c305023cd49f280c11e421b843268f310aba18dc74e86eb1e5506362258011031a05ca326c64d01be034402c924508b23cbc1d983bd0bea3cb420b83fd0f261ee43a7825904790a060c080c10d361a3c37086e3038a0d647958f211e4a0a0412a8f29278e3c9c1bb86570472323432a8c888caf06040e28f250502095479480c11e423cac9e38f2706ee1b8437187170cae355a38bc6e31aa1195e0e281811e4a0a0412a8f2904ba3cdc0608f211e564f1c793837701160b240df8f2301de069406f80d100b21b8c31b86490cb2354c79880c50cea491422c871f1e663cbc1d987e5083a4ec2140c181038a3cac0df8f23074606040e28f250c9a0304790808b1e560b240df8f2301de1a6c3478359034a0164140823d0cae3ca42fa8f2f248a3cc424980c50e361c743f887f30e1e1d4c4ef8f2706ee18dc14746578c9a0304790808b1e56069416b83af182a195c9c3464d81ba034437181f103e60a6c793428180b206040e28f2b01823c8479281bf1e4603bc140808b05921a6c3478359034a1d3c3a387b90fe21c8c3b08717259a0ebc174864d18291c5e0e28181037e3c8c07780c11e42022c7928f2b0592069402c874f0f721c8c062874b0fca1df43aa871713be3c9c0f983770732196414749df81820714790808b037e3c8c07780dd01a21b8c14b82a7053a0e2c77c428181160b240d280df01ba034437193f50e9e1d2c3dc87e50e461df4062839706ee3c9c14d803308b2071e2498f308303069406e80590d361a3c0a381810502345497e82c9068e0d6412c89df26d24f3c07381c7037e4bbc9538efd0e960a9c3f28f510efa23d20e3c3470592051c06081a501ba01640e38bf71f263c3c15393bd25363e125fbc115068e0b2406e80d100b21b843718bf706ee4f6411d81f105364f7478086eb2682076465253d9834a1d3c3a587b90fca1cc43be8151073615e42bd82d903ba33829e7c34704b20b240d288f0a797124c24b93faa6d306041408d1525fa0d1c0a3869b0d1e0d6412c89df00b20b5c07893cb26d24bbe1a3825913be06fc1d792eea6d3022c16486e10dc64f3c7c28377191a4da464453cf834a037c06e80d10dc60a6c14b8033053a116494784931f754f2e02c82c9068e096407889df011606949ec53a3853a0a5a4efc2c90182069406e80d11e2e277c3a587e50efa4fe297ec28104b2030497e8f40a74318dc7bc53878596016407880c50e361c7c3f887e50ec21d2c174823d0cc6191c9ad4d15818234549c38f40a71b06fc7aa53878502096468a92fd85020d0c97e47e38fea1f8c34152fda6fa069402c82cb04761d3c3dc92fc9a2b0a040a3869b0d1e0d6468a538381e223c29b4c1a50caa08fc3a787b90e46196406252fd8e624ef25b2c38d16c94bbe04583470592069406580dd00b206fc9de872f0fa61d343ab92a704a209547a993f106124b460f98377053a0a2278bcf4b037e3ce268ac3470dc22fdc1c68a1c97ef1b8c50146f58dc21b8c9f78389071e352a16cc6e10dc6325c6ce83931a290a060c08f4f037e3dcc7b380c11e761b8437186eb05023d8c1bb8a30850306047a781bf1ee603740a38f670dd61a6c347835901823cec06f80d10dc21b8c14d803308b23db42ae834119d906060c080c1034a0b6437a894d05023d047c48115274e061c0c593411e090a060d282d90dea25340c080ef0392037406880590dc60b24478825104ba2fdc14b8f17022a4ef49d3872d030e062c3f282810efa0ebc1cb837726823c0278bc0c101ba)))) (q (q (ReplayFast.packedGroup 6 0x4a6c9e480d71efa1034035816f279219347bc81bf1f0a1bac0de8f27022a3e9405f81a500b214042c487b50fca1cb40a54fa582de039c07980df253611ac32681bf037a01ac9e4868f0dc21b8c34c93fb27ee509c1bb942b1f761bac7d285251f72141469f4fa5a53619340df80df00d605bc07880e701e64fec235942b1f761bac7858fb71f1a4f249fb837701961b8437185b91a5a133426884750cea3e942178fbca8574a6c32681bf00d64f249fb93fb26d30ddc371863714594a6e32681bf037a05bc07980e700d64f2434786e10dc61a641fa852b25364e6ca1683771a8e352c31b86eb26d250ac79a542d8d321a3c1fa852b1f3e3cac7cd8f050a124a749fa8e6aa7371a6434783f50a561b847bc8f271f0a14243758e6ea5371a6432681bf0d1e06f41fa852b02de03cc07380f100d64f249f4942725360ddca1593690aba4e6c7c9542b8c9650a6787929d1f7d192e37086e30c954da69b48fbaa73701ac0b780e70c9a06fc06e855d1e1e099c9a081d927354a6e7cf8f9b1e0a157494d5427a81a3be494e8f32a7d33e147808f810aba4a747bf464d82de03bc0738efd01e63d7494e806b27923d440788f5301ae1a6c347864d1ebe07149f4542586ee05d2a11c3771a9619646a354219eb24b7c246818b08d5507e0038070a83b3cac798941b88864c42a0cc6eb2805505e3708f79282b3e14a09c6eb1545503e39280c4a81b3cd42ae8f30a8170b1c9e482cd1ef11bee3f286faa813124c9c053f1859a4fc29fec18b26823c229fdcf971f3e49142ae8f98a7ef4e042ae8f84a7eb18dc7cc53f1858e3de27abc4591eae0ef47ca52cfa5b61b8437193f11a9605d408a92cea7e30ddc7938f850dd614242c453ef8dd60e729f4c2671b430d4c6d053e588b611529c3cf5103123c620b7d38702dd4f6620e8070a79f116c25a53b180b2052a9c3c06b01ba035c0fa826704914df6126830906720e7c1cb53698dd61a642b9868f07ea14ac37086e31a9634fc2ae85091e614d6e03593c901824cce9c88726a62318dc2254f578e361fc4381803300b200f420b93e300e53c5e28086fd822a052a0b7c16f1f1205bc983806b279205bc7bb80c11e7e0ddc37186fd1f1649147c68b858c6e156c6a34443858a0ddc008801302ea110c14746fd818201ac9e492db02de3ddc16281a500b2031439087d30efe1c7c3f2872d018205bc79f806b27923ddc1bb81a500b21bf47a98b851f2607147948115068205225c2d3c91eee0b141bb86eb07460e6237ec3f50d1e1b843718699037a06fc794852b1f26192e28486eb1a7d0e2e131842305bb016437e416f82de030403593c925b6069402c8f2d05ba192c03593c91e5a05bc06092db034a016437086e3170a031478b871f1e723d441d787e506ee348468d878f0c6e0e2a5c2c49317093c5e0df81bd02de01ac9e48f2d0c96030496d81a500b2031439087d30efe3d5c3758f171f0a3cd41bb8341072d3d5e060806b27924b6c79681a500b2031439087d30efe06f432583991eae3c9c1bb8f209eaf030403593c925b63cb40d28059018a1c843e9877f0c960d041cd464b80b20304035816f27923cb41d0864a87172e1406f80d100b21bac32a838b037e3d6c92284591eb20ecc1de83fd082e3d5a1c5c0df01a201647dd924508b23ecc1d983bd07152e169e5849917094c3e37581150aba05cc97ec56b0b092e1624b81bf12491c5e9228fba8c974f2496d81a505bb4e347aa8f411ef23e7c0de87171e56031408a871d0fe61ccc3ce82dd0c6e15740b9857108910b760d287171f324fa492283391f2e14249b3416f874e4bf403581c9075e05bc16e93c91e5a030403593c925b6069402c864b04be4a3a325c6e10c9619446d742dd85be4d6c16f86e10dc60b743248d2085bb0b7416f806b27920a0c3338b8504d63e1a0b7c1c900d61b8497e83af27920304371930f074e36c46cc8d1d1b560a0c79e8f790dd605bc0b583931f0a07149d38f26a61f01ac9e492fd1e5a07241d780c1034a01641d392db0dc20b9c6d886591b554bf637292fd0cf14bfe7cf81c51e554bf603580dd01ae09ac95a52ef8e36031294dd29d1f313cde1d2837717d93cb6a0882bf1ef1345696d8f3d03e6195a38bc491092a3e642d2d2451f2d01ae035828185960b347b3418d86060eba035c717050203040358f731f3e3d2c0c68f8506ee50242d24925a5fe3eea2d2c18d1f0a07cc0608f4b0116069406f80d100b2031438e871f0fe61f943a9878f051e18dc7dd924508b23ecc1d983bd0bea0e2e9888faa831b037406881818dc64af2035c717030206f40d280590dc212641c583af00d6169404580c50e3e1f943c7818d124a3d3c7b38f6d1eca1bac68a4f07874a3672492c0dd1e0e249412a93dc9e0f06f41d780dd01a21b8437181f126fa0a6c9ee86eb1ea23dfc68ac3a50aba3672492c499034a016404580c50e421f4c3db871f0fca1d2c38d87f10ec206f41d78657047617d419c8f070dd6249468a8f5b0aba1bd2783c499034a037c06e80d701a21b8c7cc8f971ef23e242ae829b052e00cc14e840f05ca14043278588924b1bac68a83a5124a1bd268ac08b09321b846ce9387124b15747c645a5830206f41d784990182069406e80d10dc21b8c79d8f411e723cfc79e86eb04aa0e9414d892503e24e1a035c181037a) (ReplayFast.packedGroup 6 0x1ac370855b1ed2167c2cd85011f723ef41fd4fb9884210747dc85b31f6d3ef6399808b002215940b84f69929a0b1404581b100b2031438e87f30ea6156c7b480650e361fc43d3870306ee240c070849f1f6e107494c8289053a3ef47c686690ac612da7dec41d019e0384032808b0362016406287210fa61dfc38f87e50f1e1c743f987330e361fc43d38703250e50b42f7937d04de3ef2943c0cf01c2022c02c8007002201cc0b88251030e4a1c1868f5b0cc648f47c1c5a109753da61fa894d058a022c0d880590ab63db49a881f304b2195a5a6c0590dc210741fd8b4d096925360d8890301161b8c4a68097248a128c22a845908b600cc1de8f691f06212c14d8299059e0a7424b8f6b1f163e8c2468255007a11ac97a94589f0710ec24b93809ed31b8403584a30b3e140404b8459077a0ecc0138033248a01643718f8310960a6c14082cf018a1c7c3f2878f1ed2516c7b54f6980b20fec20184170bea3da27c1c4a3012e11641d9843b00b24e047c1878f0fca50de38f82cd018925360d8890300d61b84a1b849725be1234249940900ce4c247db80951096071c900936b068e3d6c4a68f8d059e5142a1bc2cd0362240c045806b00b21b84062871b0e3e1c843f887e50fa61e9c3c7872d0efe50dc9e48f7f28ae3df498484a51e2e3c9aa2bd3c900b21b841dc8f83093e515c7c08f770cd2107425d8b4d07f53e0e03580590dc2167c2cd850107f6108420e8f82a8af0b441dc93c900ca0b3402c86e1019e127c7c0841d28560fec2f785011f0e165413785a1049a12ec19c86630c9e0c441cf839aa86f0b3404581b100b2031438f87e50e5a240c03586e1289e4f1ca2b945f0ab63eb498484a5286e3cc2a2fc06b00b21b847b59309094a3c9478bcf170b3d517602c92cd029e3ca2a2dc0950e3e1f943a5871b0fe21d84166806b00b21b8c7c5825528b20a7414c802f03e208ec19c834702b63cbaa2cc2cd0dc20b8c17283a50cd23d649008faea8af0254166808b03620164062871f0fca1d2c3c7806b0dc60fd4a2a8f6d26a23e3412a823d047e07c40098339068e0a6c2018f3101b214040b0545581160164062871f0fca1e3c03586e10772514c9ed80e10b3e166c28083fb084210747b8cf710b663dbaa29c3b9012a0164062871f0fca1e3c03586e10dc617d4a1584030a02167c070849f05363e3c0f893e2a8a31b84252859f0b36038c289810d0212170aa27c2cd011606c402c80c50e3e1f943c7806b0dc23dfc7b1944f1efa4c2425294371e4d513e03580590dc20ee42fa8403285614047c0849f0b3d50de2cf8115068e14049b3542f893e16cc2cd542984aa4fa61a388f09f8f0afc1648f649f073e042d98f829f5704541a3936692071564a1793e91f3e0e2e481808b03620ddc1c5490381ce03cca14438b858e51449228fb3092e025c02c80c50e361c7c3f887e50e1e1e3c3a58903286e3e4c1c58d5f1f7e4a7424d93e51e1d357e37086e50dc612a4334867b1abe19546ac438b80b2031438f87e50f1e1c743f9875305ba0ff41c5825100260ed47e382891f5607d42f48057053a08aaa1bd24528a23ecc24b82c700b2031438d87f10e3e1f943c7874b1206019439087d30efe1c743f987530f4e01ac168943d1f7e50dca1685ef1f8e09bc124824d03e20ce41478655073950de16380970766004c22b828f08b650dc32484b692070b1c7d9849700d601643718f7303e617d4120890308020ce41a3850102c23cd29f4c559285e49147d98497012e022c7c2884b1ee60b2c2fa93e91f3e06c4a2753e98ab23e14a1780f127d20b3c7c9544f812e212c7b99451248a3ecca2782dd04aa3e4aa28d2451f66105c20e8fab23f63efaa27c097059e0602a26c5ef1aa1512e33a8fc6a8933dcc3718fb3288f17d46a842a7859e0a9a9f2c29f27c950eea1d86690cba511604b8059083a4f3c3239444a79f107404b8059279d511625d84b70aea116c1fd83b308ad510e37094358c8e37fa9e7d42d08020ecc2ba93cf08ad4f969f29434a87b025ca1e4fa589363e92a20c3bd287f03fc241543d893604343dac7b508b150ee02c841d012e15ec2bb83fb096a0ecc22d8456a8731924327932d02d62d1aa1bc6e30dc234b29f4c09700d61b8c07280f101ce03cc9f4829b004a038c24d8f8f054e3c32a1ac039014550ce37086e326a2355a6a6cfb70dc21b8c2df8f5b0b563532a18c33f1ed950be2ac855b1f7550ae2438059077250aaa16c059285710741fe542781e2039c78140c1818203129fac7a7096d4f8e12a86569e6f3c2c15b829f1e6d4f6e37193daa6b70fec94dc50102b94a6602c81f1000a07cc03993e31ed94a1e0c380cf01aa06240c58f1f250e3c2a7d2c09708aa116426387b5804e038a326d299018905be26380e281831c7c9b8807280d703040b780e701e601ac77d8f49253a4d6a035c16f01e6039c06f86e30c9a06fc94d846b1f4a1ed40358f9f0e8f3eec1bb874680d71ed47d2816f01ce03cc06f929b08d61b84371806b1a8e352c37593f4a6b314040a5406b8f6a037c0b780f325363e94073846b0c9a06fc0de868f0d320ddc7958f990c6e01ac29293591f3901ae32680df00d605bc07880f325361ed41bb80e708d63e6431b8f051f364f249e68fa5019616e46ef84cd09a211d433a8f95085e3e823dac0df00d6)) (q (ReplayFast.packedGroup 6 0x357c04581b100b2031439087d30f6e1c743f9873301c2035404c816503024b3a9bfc71f0fca1e3c38d87f10e0610742448d2b80b234aa9a3c02f02b9357e06d89038d361a3c1a8816082d3036c34d868f02d2113e1a8816282d306c407080d501161b8c017810f022e0a6c0ba817306ee4e1a04cc90302d2026407780f32645026604c93472792113c0b48f971f12491479693991abd026604c934700d61de40b4939926fd50e608a93b0a68f113c0b48f97268e49149cc537fa816357a9a3c2811abf113c48186e100d602642cf850102d2022c02c87259f2e4c247958115035e194e06292e90295113e48186e100d602642cf85010b3605a404580590ca6113c24b8f890e4a4c8c1608421034e34be062871b0e3e1fc43f287030f1e34ae038800707f51c967cd85b31f39113e32989030dc201ac04c859b0b42167c280816901160164244841d089e4f247bc8f89058e19a425d87ab0f5a1f943c1878f0e4a1004062816d1abd194e1fa89030dc201ac04c859b0b3e05a40458059268e1de432992f525be34bc1638fa7018a3e6431b8d2a9f4f069c7aa4d2b87720b44032850100d6016438e871f0fe61f943ce878f088e0fec22d841704ce092400e802b00663d4c08685c31f4e150c1f54653a68e01ac04c877902d23e6402c809912061b84035859f0a02166c2d09347083a122404586e307720fec3c5878f0fe21f943d3871f097612d4230843f0ca603140b68d2a8ca74f2437082c70ca63c044c380ff1ea54d1e04c81691206022c02c8497089e0a047b8878f0fca1c7c06281a726473d5497ac6e124023e6a7b8c49707ea1b84035859f0a02166c02c8f7107660ee47e093511f7210027e0c09708b13dc624b86e100d6167c280859b00b20fec20184210bea3dc2227c169089e17d47b3444f80b2026448186e100d6167c280859b0b4205a420e92f5089e125c0458fc1092e4cb420092110975113e24b83f50e361c7c3f887e50f4e1e3c25a83fb0802116c1d9844f26a14bd620e81690132125c48186e100d6166c2d0859f0a02022c02c83b907f61e2c3c787f10fca1e9c38f84bb096a10fc6ae8fc182da03141658f669abb198c37086e31aba193c6a9409982d2240c2528f9702d2240c24f80991f352f665e98bd50c922f627c1c71f0fca1e3c38d87f10f4e107402c86e1077250ac1fd85f50a023d942ca86691f0502660b4890309463e6497a8099083a3f0297ac903094605a47cc84850116240c04c82c700b205b4062871f0fca1e3c38d87f10f4e107437083b928560fec28085950b4212ec32794429f831b8c31b8d2a813305a46978903093e1b9404c867b083a128c252848501c203540b286e31a620a5c14e8d3302da354c2fa8d5f1ec9354e371932d1aa534ce699808b00b251547c68f6d04aa19a49a64d3385820b2c7b24d3180b201a47bb8f6304aa17d49914d2fa7923de204cc1691206128c24f8fc11f32026497a81691e090266372809908c211fc37086e31a6234cc32a8d2e9f8305a44818485011605ac7e0873525334a6497ac2a71ef14a669e38f009f83240c2518efda78e3dfa39ac0390772118405087130e221f943f9878f0f522d320b4c90300d61a6c34786e10dc605a407280ef01e2039c0798f1716f20ddc77e80910e6a25347a9846b1f8248047ad8f591e9e4c241ac8fa91e453f062b9869b0d1e1b8c7db93471f7a3dbc1ac8fa9868e3da631b8c88929b127c2528fae8e6b240c0b480ef01ce03cc77e809101e23c5c5bc837701ca01ac37086e3129a166c7a98735253a11547ae8f6f08de16d42fa87571a513d4e03282d101c5253648184a312993bf63708f0d24023bf239ac6e10dc61cd49008f5b1e9e18dca2347359f6e18dc39a4f178dc23d4c9008f8e96f31b8458092011ea20a9c77e4b019e1a0a9c7c0494d82d203cc07380f112061b8c24f8fb71f1e3c341538f8106ee18dc39a8d2b01e203cc7c786e300da108c5bc826f1f811cd637194471edd05a64a683770e6a05a478b890309461b84035859b012e128c22a924502ca1b84371848d08d63ebc04c9201098650840cf8b0128722c0a78bc49702d11d5e21084171f5105a648186e100d61cd4251859b0b42167c280809708b20ef41d9845508b649144a682c50362022c02c80c50e361c7c3f887e50e1e1e9c3c7872d0eae3e8c01e816928be1de47c58f1708d60a7c0514f17885212d23bcc09708b20ef401384550dca0b44a1e943f01c505a639a80971206128c22c83bd248a1b84035859b08aa116c1d9859f0a022534162808b03620164062871b0fe21e9c38f87e50f1e1d5c7d1803d0e3a1fcc37c870f0b4207cc7d580151e5e05a428a937f1f6210cc25a475780b22d341fd8421082e3ea42d98fa68e6b25341bb81b11206022c03580590dc23c5c242859f0b3614042d08f690ef23eb403393091e6204540a5872b0e5e1cb43f887d30fca1cf43ab873502e24a642468fb724023d6c0ea818b074a3c2c7c6809105a2514294ccf31058a1a6c34786e10dc63db41ac81f3068e0a3c32c8c8c8ef3253478b837708821de2943c3a51a353da61fa92de9e2f253416281b11206022c03580590dc2031438f87e50e5a3da42ad8fad2612129478b8f309f7b4d1c7994fab8362022c7d54f69929a0b1404581b100b2031438f87e50f1e1c743f983771206) (q (ReplayFast.packedGroup 6 0x1a6c34786e103a208dc24b8717248a4c241ac81c726d60d1c676865919cd1c5e24286e100d6166c04c816525be3ebc94e91fb240216cc0cf8fa328423ec42168b14846f121424c849709261c5ca3341d1836206040458059046e25a414080c50e3e1f943c7872d1ee2517c11b818112d206c4045805900d6026414080c50e3e1f943c78f710e361fc439e86e10b3616842cf85010ae61a6c3478fab1f7a48040e8930906b23c8c37a81d483a33d640e8818727f925a604c86e10dc60354070849f094625347b78fb70bea3a446a28e970c6e0e34324944f1b2a3a4c17fc2fd052d08de0c0809900d61b84371823705fe3dcc7b786eb021a352c4b4896b01c60ddc9e942ff8362022c02c8181046e0a0406287210fa61edc04c86e10dc60bfc922945506ee351ca0c8d4aa8ab019c035945528c33efc7c2810d1f85515603381b10132510e9bf850108194e1e3708de285ff026403586e10dc6519c2fa89591d22351474b83770dd619247c282ff1d2508de0c080990dc21b8c140823707f212747df86eb1a960ddc9e38f80846f06c40458059018a1c843e987b701321b8411b93179ee61bac9bf87259d2e0fdc6f142378362022c02c80c50e3e1f943a580e101aa026437086e30bea351474b837707261bac7c293170481060624682371ece060404c808b00d6016437093870b3e166c28085a105021c94370841d089e17d43c58e971d221fc432487a709754e1e04c808b094a128c7cb8f990bea0ee4a159459268f1e34221c7f30f3908de24681b1030212a404c808b00d6016437082370b3e166c2808281018a1c7438f87f30fca1ccc3a9879d0f1e1cb4227844328be019c92293090a263eaca0e85c3289e04247e1c095059e038a221c6e100d6167c280808b03620164062871f0fca1e3c227871d0fe61e743a987330e361fc43d3859b0b423dac7d58f2f0a2a3ec421984b508b6110c7d68b4d812e1152221c0990116110c23093111e120a9c7be444f80b210749c342378362060404c808b00b212942518281018a1c6c38e871f0fe21fcc3f287a70f3a1e3c11b8f6b1eda0ee4a218b4c846f022c0d88059018a1c743f9879d0ea61ccc25284a3013208dc7d6844f0886111211bc0990dc608dc1bb8f0f8bea351211bd3c7289d060625480990116016411b818125a23c3c7cf8f671f2e06cc03392451f320a04062871b0e3a1c7c3f887f30fca1c0c399879d0e5a51641d980111f8610cc2038f9d0a0214640a58f2aa5a3122c24389249e1f06c40c082370132022c03580590dc21b8c14080c50e421f4c3db946700ce3c3c7b986eb1a9625ac2c283770b563d8c7a782cf0212038a787d245011606c402c80c50e3a1fcc3ce80990dc21b8c78792d128c21c843e987b70e3a1fcc3ce81b10132022c9a352d180ce0ecc20452cf867e0902787c71d0fe61ccc38d87f10e0606c404c808b00b24b44787837702ea000c9674f0fa48a1c743f9879d0132022c37094551e1d519e37086e31f661bac74b8d4b1d3a25a432383771d423df417fc2cf05fd519602c80c50e361fc43818073000a195a17fc6e3012a0a5c17f80e2a8c704240f44181846e0264045805901aa038424281811f3e3e5c0d992451f320a04062871b0e3a1fc43f9870f0f3a516400394631ef2117e31b845f0891518e37182a7052e3c1414e84610145516698884451ef211841538f049f8749147cc80990116016437283b3000e00441db807302e63e5412e81871f4217a402b934108fe0fb20c0c485046e0264045806b00b21b8437181b10502031438e87210fe61f4c399879d0f6e0fe4922945903023f0c9a3946186ee4c446a586eb1f754d1e25486e10dca3c3c37585850956111470d9381054e11fa787cfbb1f0a111415384611e1d3f0e11b80590132121404581b1050203141fc806b0e3a1fcc39987210fa61edc9229459030210cc06d83b3002205d41bb8fc30a02102a7e1c1b1090a038406d80d50dc63eac9bf8f351f0a3f0c14d8519268d51660d8848501163dcc7b6937f0a024c3c6af8f248303491438e87f30f3a026437092d1030251563758de28303121407080d50132022c0c08fbb26223e129bfc6eb0b114b4638d87f10e06016400392cf84b201ca1fcc0990dc21b8c7d986eb1a960ddc1fc444f8592033c06a808b08b611742308fa31e120a9c0288f7d25a202d2221c1b10116110c1fcd3c71ef908de04c808b00b21b84244841d26fe0a0411b8f9f1ece06cc2fa80c51d2e3a4438d871f0c921fc43f287a70f1e12ec2bc9386846f4dfc140841d09120264045816500d6016434d868f0362031438e871f0e421fcc3f287d30e661e3c3db93870a0208dc08483f9012e1164013803101c60b3c22792ce87f31c7c3f2878f0e3a1fcc3ce83f50912026404583f9285a4d442fa844528874c44230943f9ec60a9c77f43f98dc20ee41fc8fbb08971bac74b42378912107438f87e50f1e1c743f9879d0e361fc43d3870301321b8411b809708aa116422d83b3096e4d0ca164237883a12241fa8099011650fca1693510bea112c7b98f4f0c8e08daa1fc059283d4e1e1fa83fb08020ecc1dc8fc126a14dfe20e84890132022c02c86e126fe3e7c7b381b3050217d40628e971d221c6c38f86490fe21f943d3878f097615e4200537f8912022c035805903620a04062937f0a02) (ReplayFast.packedGroup 6 0x1c7c3f2872d25ce4c3c7c986eb25364bd2987c06b0dc2167c28f850128b94bd60d8808b00b20b3406287230f721f5439087d30f6e026437585850cbe12c49c352e782ce09f407093dca5373a743238ea09a674cd474841818952059c372867b013206049e48fa71ead060625481670dca19ec0c0809901160164140929b1a66031294dc4a90dca19ec03586e10e3e1f943c7844f0a02167c7c18fa78cd234c27c1c6e11f123d947c986eb0bea3a5a47dc08b00b2059ca0880c50e3e1f943c7871d0fe61ccc13e809900d61b8c9e688fb02ea043c008811507f64a6c79441818952059c04c86e503024f2433d8f571f0606c42d28f79094619a47cc86371d313e0e04c816703024f2425486e50cf63d5c9f8841d01160164062871b0fe21e9c33484bb0ad212da7abc6e10dc64f346a38d4b1a9319246a44f0f9f26142479441818952059c04c86e50cf60604699c1b11a6219a47c44d318dc23a8474c86551d2506060b38281030209f40458059018a0fd425486e50cf6107404c8d331e1e34c47b98f6709460ddc7c193511aa53c3e3718f65279a3c3a699c167050202643bc8d310e0e3d9a698c08b04aa17d4a3247798e0e3e220c0c16701c203543718165095210740c0829705360a7401983f501160164062871b0fe21e9c9ee87791a66129a3bcc41d08ae116c22fc669096d06061fa86e50cf634c20b3c09900d61b840c0806505a2059c242848d0926117c08680e312d619644b1445f8ef23eda0b3c16708be1bf60d88fa725ea169222fc45f02ce060416893c900ca0264045806b00b22534a0580c50e3e1f9439692b50dfa1c1c7ab52b59f360434a1e92b501c53d5e3708f791f021bac086896b01c525364a68735181a36563838746981b3e6c24e8f968e0f1b8437187068e6b3e0424e8f7c88bf059c0c082d127920264045806b00b21b8439a93f1018a1c743f9879d1eae117c973838b0b361de46068e6b1f71117e045805903024f249f8845e8e6b059c0c093c90116016439a93f1018a36547cd849f1f3d365638e87f30f3a059c0c093c90132022c6ca838b093e128c7358fb68e6b059c0c082d127920264045806b00b24fc4062871d0fe61e7439a8f579ef23e6ca1e8e6b1f311cd6045805908bf031404c86e10dc6117c383c3770dd6352a22fc7210fa61edc38e87f30f3a059c0c082d127920264045806b1f021baca1e85851efe0ee42b4844482cf060416880650132022c03586e10dc61c1c22f81b1035e3e9c08485a51e56038c2cf851f0122025c47e8f971e0a3e640b3873488bf1c1c0c082d100ca0264045806b00b23d5ca0580c50e3e1f94396845f0dfa3e7c7cb924528a24ad61778f988dfb0b449e48065013201ac37086e30e8e167c3bc86fd06ee351c47e863728a23eb237ec50100b23df428f86fd1e4d1d1e3718fb31f0a49143a3445f811601640c08f572816031438e87f30f3a4f2404c92b508bd3d5e383818127920264045806b00b210747ab93f1018a1c743f9879d25ce3de473587791f314b9e38f87e50f1e1c743f9879d0e6606049e48099011601ac02c86e10716167c280877907f630340089424871702640458f85071639ac7dd4f578e0e060416893c900ca0264045805927e2031438e87f30f3a4ad47bc8e6b1f32025c7ab52b58e0e06041688065013201ac37092b50212038c375896aa56b1c843e987b703024f2404c86e10dc61bac6a5858506ee16ac7a84fbda5c20752735c3b9262125a674e8e7f0af239aa383c70712d206c42d284a51f2d25a6383818127924fc404c808b00b2031438e87f30f3a25a422fcf791f2e491422f8f9892d306049e493f10116016406287210fa61edc38e87f30e661c1c067809900d61b8437189691eb23ec61bb8fa39a8e352c32a8d449eb33e142528f7c92d34f24032808b0dc21b8c375937f1a96161428083770b4216ac9c0930f1ea23c9c0ae81e9021e4d5a383c1812792026404580590dc610744b481b11f4e16947bc84a31f320ee431b94591a8e1e7c0b387e50e6a2cd43838f0503323c7401d807092d306049e493f10132022c02c80c512d21c743f9879d1eb23e7c2518f99077251627acc18127924fc40458059018a1c843e9877f0e3a1fcc3a987330e361fc43818969083a033c1688065013236541bb81750006003c039828904a20a749be4d95a7923e142518c0d8e421f4c3bf871f0fca1e3c38d87f10f4e4f24a2b8f7e92d306041688065011625a460685ef1f4209bc95a4c0d80b2031438f87e50f1e1c6c3f88703083a507ca1649698116016406287210fa61edc04c86eb0b47168c2c245a5836206cc7cf407780b201da0e8d2e70189071e1619292830302640358181038e3e6c08681d1090a4e6411b85a483a306040e38f9b021a0264045806b00b21b840e88f9f2646127c0d3859f050208dc28080c51f2e1c7c98487e51e561cb4a1c41d18302071c7cd810d0132022c03580590366074414080c50e3a1fcc399879d046e3e5c03392451f320bbc07182cf1ef218dc9888449002215c40b942ef812a4e844b142379ece1b8437185f512b225747488d451d2e038c32482cf1d263de41778283181907460c081c71f363d9c04c808b00b21b8424d849d1f323e5c14083b90bea03147488e970e3e19243f28e930f1e19d41fe84231f41071e0c0809900d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b479d85f507ea0b3407984a9090a01643708167094e3d2c375897f1603031438d871f0fe21f943d3878f279d25861188959830a00bc47dc69b0d1e0d4c127477985923d8a37ec093255e061401181190dfa038a38bc06d00d603bc07380f31eba3c349648f488e0314240a546fd81fe04240d1458387f611ae95d870282eb01b403586e31e823de40498174871701b403586e31e8a05d47be418180da01ac3718f471efe05d6986818482cf06d40dc8f3504623d2a04cc059011e1c04a15406d82ce03cc07880ef013206040368f170ef23e4a036c18100d602640b380f101ce03cc0ba838b00ca0b44a1e846b256a3e64606863700da2efc1378fa10bde3a42036c09902ce060423580f300d60e2c16880f101ce05d4a1e806c88d701ac04c816701e2039c079817507160b44a1e818101ca1b8c1bb8d4711fa3d4c24f870728050e2e0c0806b0132059c07880e701e605d407286e107163c14048929d1f3218dc74e896107f21274071846b177e0bcc74c864f1d2111ae0c0809902ce03c407380f302ea3c1494e806d9f3218dc0368dde87f33d9c7cb85f51d210e2e04c818106ee3dc20c0c09902ce03c407980ef0dc2060478b8f8928263e4a0c0c09902ce039c07980ef0dc22de494c8181279250520c0c16701ce50fc07780f316f201ac04c80e50d361a3c37081810716519c03394610dd625ac07183f917861126178835105110fe60b380990dc201b46f1438b8dc217d44ac8e970dd651820c0c09902ce03c407380f302ea1b8424e83f90bea3a4474b8ddd0c921bac211944b1a6105d637086e31f1e3e6c7d88b0082cf05d404c86e10dc6059ca118175093206049cc8f9f248a125c38b42d9a75e0eac144c6f505b1059e0ba818102ce0264035869b0d1e1b8424c93070512125c2499409012a212c49292010e2e0ebc9e5924526120d647cc82e3874a0b62144c175093206047df849709261c5c9228fb682eb23ec0c081670132022c03580590dfa0b8c9e48f2d018a1c743f987330ea61e742c1838b02ea3e6c7cb92451f320bbc31b931108920044009845b02e60a2c0c3829d053e3c1408080b682eb253479686fd01161b8c1bb8d4702ea003c08a8289053e11aca0e87070c6e1d1c9848fac8717160c0c086fd0116016447d816705c64f2479680c50e3a1fcc3ce871b0fe21c3c04c838b1f3639ac7cc8097253a126c9f28f048717160c0c086fd0116016447d816705c64f2479680c50e3e1f943c7871d0fe61e74399809900d61b8437183771a8e352c0ba80111a923c1c38386550716100c280859e9e0f1b8c04c83770dc2352c24f86eb0715352637086e31a96351c372867b1a91160e0c086fd0116016447d816705c64f2479680c50e361fc43b080990b0534ce032840c8b073de479686e107560e8412f8d971b3a192417442e383021bf447d80990116016414080c50e361c7438f87f10fe61f943b087330ea61e743a58d3305c6160c7cd8f97248a3e6498883b7240a3e522c1c099030209f44a682810dfa022c37183771a8e05d40078289053e11ac9b6809906ee1b8c3708d4b00b209547d1931485c734cc0c086fd0116016414080c50e421f4c3db871d0fe61e7438d87f10e0623ec04c82e31f363e5c6068f671ef2019c92293db04aa3e6406692051f2a00f41db8073088a10b422d840d1f3a133428085130b42160c7cf42e39a66060437e808b00b20a0406287210fa61edc38f87e50e5a02641718f6b28be3dbc033849d28863dca171cd3303021bf404580590502031438d87f10ec223ec0b380990dc21b8c12a8f911e0e02547c182e301b203847c58fa31d3a191c9a6829d081200cc14c4fa38dc619543278d47071a0ba27c5c2550e361fc43b0869b0d1e1b84a2d8fb30dd63a743238f8a9e0f34cc47d818102ce026403586e105aa4e047be894d0876019ca2787470dd625ac071810b075e3c1c7a84f918dc21b947c0867b05c64d0c69842e3812a031438d87f10ec21b8c0e88657067207c437a8299053a0b8a7c1c09511f61b8c7c14d3383021bf404580590502031438f87e50e9623ec6998f9106ee3d9c12a85f526293e4604c8f718dc21b8c7d14d338502060437e88fb0132022c02c86e10dc634cc7b38f7904aa02542fa8e910cae3a5c0f886491a8b0a6414e934c9a6702640c086fd0116016414080c50e421f4c3db871f0fca1e3c3708d331ec635147b893169a8b03849ed4d338132060437e808b00b20a04062871f0fca1d2c38d87f10ec223ec37182551a8a02546998663269a0ba414e86f505320ce40f8823a9a67026437085f51a6634c26a2c3f50dc21b8c9bc85f51a8a0e4c74b4f8385363e0c14b4f8b85d20d4437a4f8383e20a7494d48fb8302059c7c78099011601647c481b1059a031438e871f0e421fcc3f287d30e661d4c3ce872d0f6e23ec7c593051f064f24a0d8f769f0712740338f89036202647b2930f28863e4a47dc1671f1206c40458059059a031438f87e50f1e1c743f9879d03023e3c04c806b0dc23e0c9e48f7711f61de4210838b285e3e427c1cf8f1f06127c7b84181891a026425481670dca19ec7d38180a537022c02c80c50e3e1f943a5809904aa4a3c11d83390de93d5e37086690dd63a820c0c4a902ce1b9433d81810132022c02c86e11f123e2c7ab81b1059a025442580c51eca) (ReplayFast.packedGroup 6 0x1647bf8f311f76023428486528b473e3431b8f7683030fd41a2806d05023524118818102ce25f45808f0c83030d141408d490dc6024c0358185021e00bc34d868f04620d6437e83f525be1b8434c81810b46167c2cd85270b66258420e8fb91ede023ca29844e8b470a041a28d49012608c437e86e300d60614017810f03020fd496f8059129e031438f87e50e5a23ec1a282811a9208c44a786e3012601ac0c2810f0d361a3c1ac86fd07ea4b7c2d186f91b5a0a74765494f8d321a3c1fa852b011e3cc47dd93510a12253a765c25500b24a3c9a685f5265a0e240e846f99f1a4b347948f0f011e4d9a2d1cd49012608c437e86e300d60614017810f03020fd496f80590df2168c7c6808d03e64d449f141818dc6038414d81809a930fd496f806d0dc21b9479f8f471e7617d46a481ab02ce3ce4900867b1e92354c33483951d9535262fa808f00da3cfc12a80f100b20cfc0e84c23812a01b402c86e301c20a6c0f88657047a059c37b841d1e193036a148f2e97bf04040d1497f9eda50a4798497d80da01ac34786e10d3206d40d581671e46167c2cd87178b6a149a37ec06b01de03c498594268df30ee4247808f1f8e1b8c049806b030a043c1188059018a1c6c38e871f0fe21fcc3f287030df21cb43a586fd0e2e23ee792936502951c5e371809300d6061408c810f046201640f9801500763c6c7888255068e4a4a37ec6e3012601ac0c281191eee3c649a98f6289b350447968f7687171c5c02c8f191f0200ec9ec434580da1c9c03580590dc60d147a08763012606149cb80310716023416386371f32491422c8f97090a126c25187171f363e7c20e81b718450e2e1a28175059e3de21a2c06b0dca0e2c1a293c905a21bf478b89590952025c22a845928823d4a1a2c38b00da01ac371834509b2025c92284591e8a00c40c244d9868a0a041c5806d0e4e01ac37188fb0126061437e802300620b3c26c863708123eb226cc2311efe3c9c0da844f8dc6024c0358185021e08c4036872700b2023c24986371ec63c9c1a381490e5e1f4c39080c501de039c7a892c91e010d263238bde868b0a041c5806d00d6016437086e3089e167c280897d0876025c22a845908b600cc01883b3077a49dc7a18f3b269600f420b849708061e2c3c687930fe21fcc3dc87870df21d3c1ed83d9275601b439385c900b24b6c79e81f3262a4dec00a825d06920d1426c934492fb0e2c370806b089e167c2cd83f500da1c9c34d868f0d3223ec11886fd06b2149c16785b312c210747dc86371f01258637086e3140e297c1c98a20889f0a041c5806d00d601643708167089e10ec04b845900620ecc1de92771e863d2c9a58417092e1bac1fe897f0f1e1f9438f80c501ce1c5c94e8efa889f1a3c1fa838b00da1c9c035869b0dc21a64227896104621bf41ac852b059e168c31b93511f763cc43758c0c92c301b403586e11e923cec7a58959021a1bac2fa8095059e25f4071444f87ea4b7c036816705020e2c393806b00b21a6c34786e301e625840498231030a1bf41ac810f059e168c6a4808d018a1c7c3f2878f089e142496e496181e60fd496f806d1e763d1c2fa80988dfb1b8c37e495980da4cca1c5c38b12c2038406d93c91e2e08c437180d500d6256278bc06d0e4e01ac7a4943d27212586036838b1e1a059c07080d50e4e01ac371828112c23c5c1188185005e043c14d87350c6e3cd4922943d1f5d3cd60c08717093a3eb278bcf49093a3d12786c0e101aa01b4393806b0dc6127c2518f491f6e061431b802f05363e024b0c68f07ea0e2c070806d00d61b8434c8961287a3d247b78fbf0bea08c43758f330a5630362848e7692c301b40b3828101c20354393806b0d361a3c37188fb046206141ac802f021e0a6c0c080ef01ce168c31b8f5b25923c2a2d1cf851786168a47dc06d089723ec393438b81c2036c06a806b0dc6112c1c5896118190e2e036844b0716059c1408f0c8717038406d80d500da1c9c035945109460e2c31b8fac9e1b03cc24280e101aa01ac02c86e3181a08c40c2802f021e0a6c0c0843b248a4e047b58f2f011a0d1c9724181890a01b4393805903020234062871f0fca1cb431b8f6d1a963cc20c0c48501c2035402c81811ec63c9c0478347018a4ba49ba4c0d80da1c9c7a2924511f74f1c9c8444b889608c458080db0dc603540358185005e038447d4b018dc6038406a806b030a00bc14d810f046201b4393869b0d1e0d6458084a3181a3c1e0da8f311bbb18dc7934c0d859a01b43938c0d178617d49b64d4b868e0522606c0f3090a038406a80590dc202647b681811e6207cc0468c0c960308c434d868f06b20fd437180e101aa01ac0c2802f05360b340878031083a03cc254848500da1c9c02c869902ce129c295845708b63524580939b011a031438d87f10f4e12dc25a86470dc23a5c2bc8e689a9301b40b382cd00b21b847c28f731e6a02342fa81f3181b0d1c9718d0496030b34079806d0e4e01645808bc3011a031438d871f0fe21f943d3878f28892f0e2fa8f6296030b3407980590b46023458045a38dc23d8c79386eb068e3412225c0f3090a01b43938059059a112c9e492db2722128c0b38f4b018a1bac38d871f0e421fc43f287d30f4e1e3c3db94450b45112e03687270dc23cec2fa93c72722128c7a5844b16f3)) (q (ReplayFast.packedGroup 6 0x1f4c3c787b7030205a47c2418180763b847bf84931e7a3de4375855d0b0a16849a4408580763b847bf84931ec601747bc806300da1a6c34786e10dca021406281810ae648047ac8f81178603b4780804524f609e41a886771f0e0cfc3328d02830300ec77081051efe018c7c2855d03020fd44a680ed267d06067be8bc317ed021601d8ee109263d8c02e81051ef2018c38f87210fca1f4c3c787b7010a3d641dc8bc30806140403e801b02b9021624986eb0aba16242808d5e80d73dfc2498f6300ba00ec77081051e7a018c03692db1ea201ac04280c501d23c0404880e302eb01140828063265601fc175932e810b124c7b1805d0dc21c7c3f2878f010a05a6984859f1efa14041dc8bc3080502167c2855d282d01ae7a88f7f09263d8c02e806d00d6031407b8f810e6a127c5e18bf71f0901ae2498f6300ba00ec77081050e3e1f943c7806b1f0a3d6424f83b917863e041fe841108363dec7c3804b04f20212035c7210fa61edc38e87f30e66124c7bc86eb0aba01ac2c4406d80da0b141618f6680db1de47bc406b8a0205a201dc06d00d60164371834500763d047c48763012608c40c286fd005e00c408781811f32491422c84571f2e0384242849b0946116c0ba829b27e23e7c04681b7089e03120c0c06d00761c9c0c082819ece08d69e493a08303023c036803b0ec63d04371809300d6061408c8f1d255e061c1a286fd272e3e249a987050fe61c440c081b703523e7c7aa932325923c1423080a083030d1401d8f8900da1d8c7a086e3012601ac0c281191e3a1bf49a987030fe21cac38d82bd011e043c02c86e1018a052c24284910a02167c7cf403b868a01b403580590dc2060404b9245050201949e484d9007602ec06181ab02ce128c2cf859b1f8211544be850107660ef422d82310a2a3cfc7a28f390eae16dc1fd8f490f16483c203403ba48a025c21d806d00d6016434786e10dca1b8c34c803b260a3d149c080f104620614046803108b2115c242849b0946116c0628faf0cf62494295871b0cd23d5c37587f11cf21e9c2ba84b88077491404b806b00b21a3c371869907160aac95781850dfa00c4087811908b2115c242849b0946116c295803b089e031404680891e4e3e1478092c90469113e02c871b0e3e1fc43f287a70e5a101c79987011f7d101e20e845e8077061c03687270dc23e4c7948f0f1e363ddc7c786eb0c9600ec046841d05064f0460380af1e050aae036806b00b21b8479f8f2125b603c424b80c50e361c7c39187f10fca1ee43d3878f0faa0aac7e083b3077a3d0c20b83fb0a0214242cf8f4a871701b4035805904623cfc96d80f1092e031438d871f0e461fc43f287b90f4e1e3c3ea82ab1f8200c41d983bd1e86105c9ad42ab80da125c79f80f10dca126c2518f490cf63d2ca1d8f5685030604922834500da01ac02c86e1050202ec06181670946167c7e0897d0a020ecc1de82310a2a3d0c79f8f451e761d5c01e82550b0601ca140c3451f8e0604922843b00da0a049828f451ed603c41188c0c85030d140c09245012e01ac34d868f0dc21b8c34c8281046206141ac803108b22c0424d84a31e663dbc7df852b068e1bac2848cde85033f1c21d806d00b23cfc79d934b092e03c412a8d1505023f041de8f43082e519437b800b04790a06036849708764d2c79d849b0946308c7a48b7912b50606036872705024f244ac82311e0e0a049e489590dc6024c03581850232043c018802f068a1bf4118806d0e4e168c166818100b21b841c58fad1e623c7c7bf803b011a0aac062848d093219647db8fbb24020ebc9e583a514910aae03280590e361c7c3f887e50e061cb4037814b02920944280833905550e2e14093c912b21b8c049806b030a04640878031005e0d1437e8231059a060402c808f0716124c062438b80da1c9c9e48ddd00ca016438d871f0fe21f94381872d0c6e3df478c937500760ce4037814b04a21404155c24701c2101a140c181068a01b403586e10dca0a041c58231055606d40d581671e523cc47919201259219ec799847f1df219a42308a6e85570d140c0828107161bf411882ab12fe4c12155c281068a06041c582310d361a3c1ac844f092636b414e808f0dc6024c0358185021e4abc0c386fd04620164062871b0e3e1fc43f2870f0e5a1be437a9407013e0aac77f46f5811e0164062871f0fca1d2c38d87f10ec21c3c14e806d0e4e0954172928f0c8e1bd432b823f087e00141a380a305563be237cc0591e52352c7b2438b80da01ac4ac8f3f1e8e3d1479d808f09260e2c0da816726123c821c5c25501e20254036872700b21b8c062871b0e3e1fc43f287030e960e2c790834703a208ec32381f11a890e2e12a80f100da0e2c08b93531e250e2e033809500da01640378037007a07dc01a83bb1e8506061a2806d0e4e06049e4895904621bf478389590dc6024c035818502320b341fa92df00b21b8437c838b1efe3c7c046803b018a1c6c3f8870300e210747dc8f0d0b350e2e371809300d606140878231059a01b439380590dc2023c6ee80c50e3e1f94396838b26b2167a1c5c2cd00b2023c062871b0fe21c0c03687270dc6024c03581850232127c31b838a8df32564371809300d60614087823107ea4b7c036872700b21be404780c50e3e1f943968ddd0c6e01643808f848df3) (q (ReplayFast.packedGroup 6 0x3f1c0d8808b0d361a3c37086e3075e074c06880dd05b23db47c68f5b00ba0e9407a86651f7607141ac8f31182a0d1c63c8ca506ee19643248f7f27460b9a2d1c6e30b464f349ef43458dc618dc68d41d380d60ebc7e381b100760b647758f6d1f1a3d6c02e83a5068a19947dd939f1f1a3d6c07a808b0dc23c2c0cf93db031603845888b0d0b3619642d081d28ccb00ec77580610dc21b8c3758d9d1a4205ac588932724fa067a1a2cf5b00763bac1d782ef85de011407d834485b301ac2ad82d88c971bac6ce45838316156c58444b980ba4b3a225c03b0dc63b8476e863706ee4a1a224c3a118f10d1601d921f1dd50bbe7bf8f8d0dca1b8c79b42ab809247f20c0c721018905d6243936280d7112c0c08345030201ac7b38f9900763b940ba83f50196035c34d868f0c6e0aac1ac8f2b05de06fc9c68449008a0bac7d085f126bd1126782819f03160d0c57844079f363e643728f0508fe067c230818b163d0bbe79593fb0686339a155cf6700763b941fa80cb037a07149fd858904f23e842f88e90854f007403f41818d361a3c0c08f6d054e0d6479883471dfa1b843718377191a322432a8c86854f060403581bd038a4ebc7ad8fbb0dd60aac1bb8f7f054e3c2c0cf818b28620eb422442ab8dc21b8ca188c8c83031b8c03580dd01a2060414d803302ea037c06b8408830301ac0c081bf0d361a3c2c183590196035c155929f05dd0fe631b93de85df1a6c34783590dc6067c17783770c6e327c1d68d1a85df3d8c7808f271ea20d1c0c5855b15d9060634d868f0b060d640ba83f5278e06041bb84b905dd06067b18f27068e060217fc6e31912320c21f8c7c82eb01ac0ba8f9905fe18dc1a2d3c71ef10bfe17f8f2b0d361a3c1ac8f671f2e17d49af42ff9ece3e5c2fa8147037a4bfc7aa855d07f218dc7bc9299054e062c0cf8b3282eb1a3c03580dd01a21a6c37086e302ea3db49a882ff26a21b840de81c51f761baca198e9706ee05ac7bf8b49054e067a0bac06b0d1e032c06b869b0b060d649e386e3055605d420383451ed63d8c7ba83770c6e51322c1c68f00d61a6c0de8351075a156c14442ff86b23cc41a38c871a0234141bb838d0c923dfc64e82ff1a050d161a3834506ee3c9a0bac6e302ea0ddc7b442ab80763b841bb82aa80d74f1c0354459821a127407144498dc21b8c57a8ae5071a2b9a11bc10d02db127c0714015802a1bec389406da662028a035c6e300d64ccc0d881af0b4a3e647b38f791e564c2431b8f9707f217d40b68d5080d701b401d869b0d1e01ac1ac9333046e112422c8ee51f323d9c79581050c6e0d0c2c1458980763b941fa806727f601fc0238045264e4e1459a4583822a017401d8ee507ea019c37086e31912339c0b593fb15e212942cf93270a02054439787d30e9a4a4c128807e88b31a6c347835900da1b84371837708b23db4798805d03e604541a38c8d19121bac32a8fbb048212942cf874f0a021ee4398815088b31a6c347835908b20e2e19f838a897336542ae940d068e3dca22cc37705dd112611b869b0d1e01ac1ac84491f323d9c7cb8f2b0bea18dc9af44498d1e08dc999869b00d60d64371837708923db47989351068e321a224c23726661a6c347806b06b21122227cae5071e2bda224c37705de0d141c5c3411e490d1637183471e5e3774a2342ef8dc63da2175c27900fd0aae01d86e31dbe3ea476c4237a6661a6c347806b06b201b401d86e11dc23de47bf8f631e4e0d1c249817507ea0604252859f0a023eac11b92011ea203a415542378dc212942cf85130b3600ec77080610dca3e042e180ed1e020244a28823724e211ea11bc0450122041405a80b305d6066494541818dc23e149fb93ec82eb3df45e1855b19c901ae035933307160604082834500d64ccc0c0823726120fd41c5810500c611247cc8f5527f60bbc31b80e3265605d459a818b1e09112698483f526664da44ef8924868b0d1408280630d361a3c1a8815b0052006c07182f124f108de1c581050dc611247cc8f671f2e08dc2fa863708b1112608280630dc60ddc2248f6d1f5a17d46a9890501c60bcc041444986ee041403186e3080e18dc6a88fb51ed617bc7ba4181819e01ac1c5844f03021124252849d0a3216ec9a444498716060406780630d361a3c37086e3089248042c5922303da4c9c93c835104f20c0c25c8f991eda50c41bb8fb5190d12e625c8f671f363e847da86370cca3b1225cc6e306ee18dc6ae8d58889f01ac242806d25b6113c984849f263612e47cc8f6d1f5a05a4062871f0fca1d2ca18937a897301ac1c5844f2612033c37193691ece3e5c2fa863707f211666a8816b26562d1a22ac3771709113e22483f5093a113c7cc8fbb06ee1bac6a6444f8b7e113c7cf855b0e8d113e2ae894d0e0e3d542d586371cfd11262248f991f760ddc3759432889311247cf83770c6e5122224c55d0e0e18dc1fc440784f24a121c5c03b0dc63b7c7728eeb06ee18dc6a392092612511c7744345a65648a20c0c063120505a67db80f71eb5021601d8edd01ee3bb2035c06d25b600ec3708ee11efe3cf47b1810500ba124c035808502d203140c092011f0203b4155cf01008a48520c0c03b1dc2041479e8f7f1ef2018c3708f850dd615744b580e301061a6c347844882d33dfc2498f6300ba1b8438f87210fca) (ReplayFast.packedGroup 6 0x24c37181a707163f1c0e982ff01ba06940e184490aae162406292bd010103160d28f4f1e2a4a9c08893d681031b8c07a83a5251e031463c871f05061f9478c872d0101162603586e5272a160e23f82d90901155e14485571f2511261188f231e5203d494142ff85fe018404986e3255e061408c927d03450b8e1a1825316cd01fe035807d029a01ac17f806105c6032c03f43f98dca480c23f42e380d60bfc03080930dc64abc0c2811924f6068a0a6c69b0d1e08c41a983ab012600ec7728ee31db2053415f83a106820fe45b3884b04a63b7a0a6c08f04a205940a68231012600ec34d868f1dca3b8c76c8175057e016c0da83af26ba3b741fc83a51b5a212c14e8359251e11041714175811e06ec9578193030e4b24118803b0dc23b8c76c93731daa3b5c15f805b036a00fc224809f0e221fcc38e8175018a3bb424892011de1112601d829d053e36b47704407a792377448c43f9811e08c401d8ee326ba3b6476e805b036a0e941fc8ed70222101c0e18ef10922031438d871f0fe21f9439e872d03aa05240a583390aea0a22203c03b04623b6402d808f0dc24abc0c381cf0e821d0c3f287d30e5a1c840a580c50a021214248859f1de10fe601d8ee11dc61b949ca81191daa0adc93b829f17e6070c2ab8ef0810304440a4407d80d6059403e83f904a21ffc136808087f301f4032806b04621a6c3478da082d3024c0e1823680fb01ac118869b0d1e0d640b48165120e06ec04986e3030a00bc20383f90036008c084807c880f1b8c9d54345868a0a221fcc03b1dd618dc77041d383a60a220b4c06b04621a6c347835902d2041490f82ff808e024c3718be883a710fc0e9834105fd0d1621f82ff85fe3242177c0492429074e7928f2307460cfc64841a780b60174792416982ca241c040c03b1dd618dc9e38ee080d701ac9e4933300d605a40d3816900d6020401d84071dc905a6035816904d20bba0b4c1d306ee05a4040806b2792019434d868f0dc60bbc1a2858306a6168c1fc84491e61160e914932724f111269ff8448868b05a41d542ef82d2020403593c900763b8c77586e10dca1bd4900867b0df1074e03593c900763b841348081007601ac9e48ee102060194958806b279205a47bb808107420eac7bf86e10dca3c041a28f85240219ec7c0847f0cd211846bb416980d602040e9816906ee00ec3718b851dd505a613682d100ca0bbc0b44455837a038a203c06525f5074e03582d101024f24032803b1dc209b40e982ef803a09220e9c03b27923b840b4c26d02124baa040c06b00ca00ec0408ee502d2041c94281a7807609a4772416981023e6403593c91ef205a431b8f551f120ebc372867b1f3619a41d38daa810305a41d7806b279200ec0408eeb05de3d6a040c06b02d20ebc0d38081080e0ddc0e9810700ca01f2225c1f50455101e08383af279201947bb8f51074a101c02292c6880f3d440cf85831e010d16370855d0c9502060358169075e069c134806b02d20ebc0d393c9068a0ddc0e9806501010d16372867b1eee3d447c083a50cd2156c6cc41d38dca1b8c0238045264e012c9c2848115f62bfc21f8af8834f4f2401d844b1dc505a6035806500760b440b48ee504da069c0b48f9900d64f247bc863700763b94082826d1eaa0194958840682d301ac16880650076074c775826d02d2069e124801d240505a60d381d30b4a00ec775806b04da4f247bf81b127e20b4496d83451f6e05a424680c50b1211522d2c05b00be3cc43328fac88ab041413682d10e3a1c843f987d30ea61dfc9dd845527d51626032858883a701ac0e9810504da0b44153c065054e09222c4c1f1049111561bb810504da06c4168806505fa4df21a2c10504da0b441d6831083a74f2401d86e308aa3b820d3c06b27924b6c032803b0b4a069c7728f991ef23d547cf826d020a12442ae93f10c6e257c2c48f971cd61e743f9871d018a03a49588f04834f01ac9e486e10dc6069c7ad8fbb1efe0ddc37583ad074634820d3c06b27920eb40d38f5f1f0a0ddc1d18344834f157438386e11ea21bac1d18d9c80d71a6c34786e10dca01ac0d38f411e7e074c34392010cf60d441d587008d0f069c79d806b1e823cfc34d868f0dc23d2c37583ab06a20e8437e41d3834e3cec02e8f47011e01ac7a08fc71e7e1a1c37183af1e7206ac1d280f52666025424980c50e361fc43b0870503a64a3ca00829d0c8e0a640f886568e0b3cfc372867b1e9219a46d34665838a4c220e9c03b1db6041c12b92131e99069e035803b03a63b947cc81a70cca06fc382466580763b940818f9f0aba199216cc04b23f9069e0e98f6700d63e2415e805d01161b847aa81a701ea4e64062871b0fe21cf43b082d9074e094c17486630cd23e6c905870f8b42075216ccf9900763b947cf855d05b2041c332d2131f121b9433c8fa10cce34c216ccf9f1eaa3e24372867b1f3616fc2d586691d01074e035803b03a619940df82d91dd61c161d5810300c24ca40f3470187421c1433487011edd1c1637086e31a3a36c41c98ca08e03305437086490dfb0cfc65242ff8dc20bfc1c68cc087f31b8c1bb83f88df7340c32a8d068df300ec3718ee11dda0ddc31b8bee8ccb01ac34d868f0dc2199416c8f8d1f761bac1a894310742329237ac03b1dc248243838ef08ccb01ac1d541d380d6)))) (q (q (ReplayFast.packedGroup 6 0x6ec0c9817c97df08a41158323066d2fb618680e1099d1936045805d059206c43264beb8d0a1b9a5f4c5010b0d2f9e1e383c50d452f963ca83fa87170d1c1c592a904752f0e24e9238970f137427b4b858ce21b9a5bcc5b703d92da60e2815a969300649604b478032487a58fc251258111560318454961b19cc3734b0185621b9a57fc377036205c257cc2b30dcd2bde280815c95e318ec3734aed822e058a39fd34f0e7d2b961e083ee93bf006c90f497f867208fa394c4a512fd1c4e04f812d0e521c4a4bfc51f0819212e42581c692fb198c317496188ca02824afc3ef0c7e11fa4adc51f0511256633786e6929f0eec1f5494d80660fb2492c43300ed246635286e6920f14240a849038f364ada47dc79b27e923d61dd82888fab4dc403947558faa1d52425c74d0e9e0dba3ffc02f02420cdc11747f98bd20fba3fad37100ed1fce08084750169103e07e840f01650f061e083bf0d451fc602782b508f202d23f6c06f254a03ea3f2c2b50dcd1f86364858d0de11f7608584cc8faf012490f47d5a6ee071a1abc15d0d9a0d421a7c34f0d2a0d5a3e9d31d07f91b4e369837280ff017403f465780ba195a0e8c05d03a11f46023921e8133123c04c46f780be1bda0bac05d02e91f3e04693ba8f9b0afca0047cb811e39aa3e2c2c91f551f0e02f937a8f7b124498947bb80ce49ca3dcc5f924850bae03382ea88b3019c22c47b783524ec23d9c2c326791ebe219923a80e70164039406f80b201ba03ac05900e901c602c807082e3022c0b8423b80ba08ea051c08901450a2e046828a82e7022c0b943ff80be0ffa1fec05f07f9027e044809e888f023c22343fb80be0fea201c05f0805100602f840084830174120423d80ba08f211fc05d047d054602d81508297016c0a5414f80b6053a0a4c05b0291111604784448143022405040a581120292147c08d051d0a36046828c8f5b1fb43d947a58fda1f0a3adc7f50eb51e763f287ce8ee31f943b847298fca1ca23cdc7f125dd1e663f887d08f0b1fc43cd476f8f0a1dba3afc7850ebd1e3e3de87ba8f171ef43d747838f7a1e623c0c7dd0f991dfe3ee87c48d071fe434147798ff21f2a3b9c7830fad1d8e3c187ac8eaf1ee43ea47538fa61eda3a7c7d30ee51d0e3e987428d071f84341474b86ee06c41628396838f01740e340fb822a016c965404581f601149604747893a34ca39ac065242d080636282008e670254926472f80ce47e2396c10b243502e604880b8816b024405a424780ca091a229c09708a5115e04b8456849f0194127424b80ca092a124c06504910936032824c8537025414d4293812a0a4a14ac09505290a5e04a82968e5702548fa4299812a0a62379c6e10de51bbe37086ee87071b8c1c146f18dc21bc227cc6a909f1056e031815a82c3018c0b0416380c6058a041c061010502ce04880b28163024405840b7812202da0afc06302bd0576031815c8bdb1a9c2f644ff8d5213fa27dc6a909f513de35484f689fb1aa427e43378d560cda36cc6a50db11b7635286dc870b1b8c1c243818dc60e020bfc09302fd05f6049817c8307024c0c1440b80ce102a206c06708191c9e21d806a8e47122496841678362059a390c03b26dd1c7e1e192308e3b041c909471b80964882388c06523cd1c1e01d8ef08e0b00ec777470180763bb237ec03b1dd51bee01d8ee88df300ec77346f580763b8a343c03b1dc1199601d8ede8c9700ec76e45a580763b622d1c03b1dad162601d8ed48b0700ec76d455780763b9226cc03b1de5112631f86e6888306f403192aa881f11dc37344098812062c0c49062881341fc0c790ae829b0cfc0a64407a5c2073a1fcc04924410e2e0d8805d068e4ef21a2c0230062102217fc5b503d50a26033840e850306fc2cf423584aa4e0a0e9c7b90f010536164805d036223d40a69292834f06bc0c2c34311e105d616481b106ee4a4c1ce814d8e961f943be40c5867e0d048694081868e03c40da88f080fb00ec76c83431dbd01b63c187a480d700ec34d868f0dca1b8c0358165046201f41d58353120e01b47758f991f1a3cc49ff8061074231e404093c91efe0a0c06282b7008a03ec96340818d361a3c035823106a601f41d5806d1e624ffc7c68f99074200ec7758f6d05c609dc9aa407fa5260a0c920406d80d6059434d868f04620d4c483806d046a01ac03681650ec601f47c4803b1dca1a6c347823106a61b843728f67068601fc13b86791f42199c37d8d0a80ff01b403e8f8904a601ac0b28763068600ec77286e3012601fc0dd818500364b2434d868f04620d4c48383f916da10fc5b4406d80fe01ac03e8175010209a403640c58dc21b8c5f38be5071a2faa036c06b046201f41d5807f03764b24957819302ca1a6c3478353120e0a24220843f01024f2426c806d02ea1b8c049818500360fe41a0834480db1b949e482b7011e1b843718f291e223be479383a1007e03ac14f840717f22fb41ca806c810301ac0b2869b0d1e08c41a9890700fa0eac03f817503764b24372838b0b060d1203fc06b02ca1a6c347823106a6241c03e83ab00fe09440408f551f120a041d381650ec606a402d808f120e1b8c1a182bd192e31e42208b87053a0a0c6d68f78810301fc035807d029a09a403581650d361a3c1188353120e01f41d58289088201fc128814d011e) (q (ReplayFast.packedGroup 6 0x1cca0b8c6cb0ddd027e1bb829f013e05c4001800f1df9027e39c87370eb21c543e78005013d3e361d0826105d13e2e0dc82cd27dd3bf615d8efc9f1306bc08a81509f0f016c0db8be29f0b138c7c1c3cb0d453e0616182409efb1aac8f84f7183ca3dc27bcc19f0346046493a4f7782ba0d627b8c4c50b7d3db6401882b0256203a7a6c06302ba00a40714f2f80ca092401580e29847275404e899493131b8c373496d8d621b524b5c4dd12cf1b34351495f87aa25462e485d492731b2c37848ab87a618542ea48978d5e1b5243ac643015e0ada430c85f10ea225c430888f11561b0c327889c915721d436c886110be1a947aa8f5f1156229444648ab8ba618ba430c85f10ea225c43088ab11cd229632086e690c3212442f8875112e2184110864706ba2322430c23910be21d449c885f01aa034c43088a510ea225c01582471e9200b436286c30512257c36b89510c8e3d324a8d0cf229e454c323850712a1257e04a8093228e44441bb915692733d544a348979eaa23ac44b89391eaa25e44c1865513161b0c4a3c62f0db124e6110835d119521d642f8f5510ea215c49c888f0c8e224249cc93906ca239a49cc365115523fe3d287da9157191c47448a590be3d54443c887112e25e43068938910f22944478605110d229630f8607126921d64c488eb06ca225a42fc85f10c321d447f8f5d10c2159447e48758abe23f242fc819128e3d7443a895f10be497c4b388aa90bf217c2a4856f1149259e36188a90caa22ba4afcf5d100a3ddc7b78f5d1e9203540688093106a05ac4af925f0d86167c7bc8967050625442bd898692cf0254049910b067e444a4afc09301223dc404e80290032152409f8f2f0b7220a404b8091005a00644af847c90eb251c7b689671eba159443a49479eda251c4b6855f12cd251e4b58f7d1846251c2b08954984725ac6118f7d840220c24b5cf7d0ae625ac7bfc6c30de13df6280881901aa03447be86c30b2e1bc27bec5011eee3d2406a80d10b3a25bc1c9885a92df439c1a1915492d725bc4aa857912d525be2ba857b12dd3dee41a857510793de68648343221d3dde069802b049d3dd618683b09edf151c7354f6d9eda3dbc7b9c8050aca20d27b8d06d068641ba7b7cf5d10793db62b58819184620140488093034204e41af88129847159c41646f398461bca7b3c63b1ecd3dae2b8856512811db63bf876c9eab024404a82fd1ea93d7604880931eb93da62a18da09eaf197c3ab8be29e5f02440498f571e5d3d9e04b8091098611fa7b2c5c90bad3d8e1418f51812a3d447b1818b031e42aa7b1cf510122025482c818920f13d7e04b806a9ebb078c0cf4f5b850610fc8bd90dd068e450a7abcf57068e4274862819120d93d6601c806e9eaf02440499101214206448374f558c7a0ada7a8c091012a024c83891030322428a7a7c393124d3d364748393130d32962478ca49e97185c30788969e5f02440498f2d9e5a3cba7a4c02901a2056a796cf2d215a063c83d4f2f9e5e44127a1c2ef07613d06268847e9e7f445c896818b21153ce647789231e6f0d6c4674f358122024c0cf4f3386b622d2798c0d5018e1342797d0a5032241ca796c18903164172795c18f21013ca616981fd04913c9ea028f25a54a0522791c10904ce07d4168822b061a3c8631c86e6975b0b440fa826704912e3e02880b4840b2eb45ce83d3171d080e10182050d453c7e0fa826b04913c762da859c9e3704543294f19811e12443cd4f17859206e499245878b4e161a78ac109037e038a789c675093a133a788c2cf054a0a5a786cf0d203609648a64f0f8206020a786c26104a6097c8054f0b8c2a183c6fa4def8c0618242fe8dee8fef1fdc3f34f078a8634c626e8d308bb717242ed4f0588c2117482f4c8d991a0fea781c10b01fa419277ec29f1df93c06219842921dd3bfe02981429dfb027c9d493b69df74efc04f465d8c6e197277cc111022a414a779c12324e9194e02d86529de306bc0b893e102953bbe14f81f3276d3bb602b80349dd7125c2f783fc854f038406782a69dd319a41744ee78a263b96252840c9dc709f41c04ee185660c4e07f80b486170c4c066830a9dbf0c9c1c04edd8682435276dc5c70bad3b663bc87be9daf1a5419b4d4d8d8e35320a2c11902f905060a2801b02813b5634e85ec9d971a4c92f43f38c860fa61f4801f07e53b1608080b49cd71b1492f4ddd86420e1a1bdc38d06f536c619083369b5b0f8c27e4dab8d9a0d4a6d0c4dd09f1365635586e69aef078c1d64d5f8d4e11226aec13709f935662e785cd0069354e2df8d5183c2076c0714d4d8c4a1b626a5c2fd075d352635386e69a8f0c841c04d4585fa19ea699c1f70529320e17b83aa818b320c062834322a134c609c84f89a3b01743c99321252e4c94005823c9a37023c249879a873b0ddc1ce4d15969a4d847e04d079a2a06bc6834d159a2a431c0db91189a2b06d40d881b92191341e0d981b121cd330607980e701e2421a652c3b9084611ae1fe846b00e505b60df810b02d91ef602d85090f7a48dc0a84397857e0e941cb4ca18d561a9c1164c9f807a03c4131842f00e5324615f83a517c6074c1cb4c8d88d601c2641c0c521c531f60e0811f02f931e632184809847165c60ac6c90ddd303613a93e6980f0d040a44bf782460c840be4bf38232) (ReplayFast.packedGroup 6 0x130c2dd534b898619da9a4c7332485257e30a895ea68b33341ad8d82a68718ac7e3533f86b632e2582c56d16094cf602780b8a66f1a5436c4f8387923e0a99ac62b0db12c76019801f07960ef42f68627044d2c6e58e9335163615a459353358ad615c47024b1d8ada159c2b78b1c8167013c05952e7965a15c47054b079ae215c45834ceb99d6361a96ed2e725b94cce3b68332a66317f44b6532f86d62e0a5e5c36917954cb63598d8ea6570f2c2e84b5586ca2d52994c367174d2df61b58b7ca64f126c33d4d7586d235d26e9c5330a7e374a675c35b19a12f2e1b38bca98430d6c6754b6196c20d84610532388ce126c27b84df1f814c76310860917994c5e33d82f90c614c56354923ea627025c8f684f709f20ef4988c13100694c3e3078615186d4c366cb836319cd4c2e7e0849b09054c260e689aaa51f00c47e04dfd8c1e18446fe4d5d87ca357245bc8b7251e24841af88d6a60f037c0ad5305805e00c414d80e11f814bfe0f18f78a59b037406f92cca5f700c400f814296af0db45ab52f586d20dac5c552ef8caa3a1a63ac96d18e94bae77f927503414ba61b48a36a5cf0da41af8c92a5c70da46ce52e186be325a96fc36914854b76613836318354ade95b8c2aa5b70d8c60e4d498dc63522968c35f19cd4b3e34786e6a59b0a6c0198fc0a5970da46cb52c98c0625b2963c69d0d221482962c61b0da94af608584d0a56f0d8c60f52b18a5a498a72ed2b11cb94ad60868310a563193c72a52af86ce0d6c5b94eab8c9219547554e578c92195472b52ab825626c2953c4e50d451ee62aa85208f5f1ee43d7529f8af625ba47dc0f911f54a6e4ac85eca53312fc33d52939f860eaa947c36911db0d6c4764e5b8c8e396a945c8970daa1acc62e450da3ce37ea0a3c1470a194a1e02b848299e73acc1af8cf2a50b18444af528385fa0eaa6eac1fd05a60a6a297c53b0a7a14bc6ea527d8a7614bc527526993fe48be4f4836313c922de45b88cd06c622c204fc2bf013d069e12c81a68fff045c3ff4d2b81e634aa7cbc2bf1f2d061612c81849f1b0afc7c64ee981f23ba278bc05d1e2d161e2458586a44703d496247bd836e1ef21cec2c507390e2e164838a846b0af411a51f9820e1f4204cc0f3013142d625491f8a0f7108c83d50afa15e42d24b5c6a912d53c2e2fe8f0a92c303b44b04f13821a3c4a78ec1bf1e393bc608a8ef0981b04346064c07836a301a3e6c0f50f991f2e24787ca8f870b1c3e1514384d2488a867c05722853d1e01f90ce9e8b06f40ae4f3d8bf63b6a35dc38f0d750bae08282ea807700ec9174f3b8116023c7a392451e8a023479e93c924d23cea93dc6e3030600c495680df24f33f04035510b8386442a395c2d30e5549de14a82cf0cf949ce1f684f6a4e317d47c052698bea211a926c6950705490e1938350a4831acc36a523b8bf21b6291bc6011db534be6978001001a3232918c1f5049548a63cd800d07f5488e02493c4a4430c841c1510984ce4ee27cac101016d3e062358f949e5707cc7c049e786d2279a0c4c1891e56442290dc6bd0d661ae47665217a41648562b0920f8ada2992905ca770aca267a904c6110c0a186c75c520381fe0abc18751f9883a434a8fad1e7286a37e28f3c64f0c9237ca303c6070c0618745ca46079732181c6fb51558c06295a3dcd07f0f7142b6519836913d51ebe83f90490f5e413283fd0ad20fd45461eb83d5171945362fd86110c1e37da6f7cdf11bde37aa77dc0391df5053e954814e880f04540c580e9080d450e13a82a50bd244660fb822aa2230eec397473383fa1cca887c2c9067e074277dc0e71df601ba885c12524e9101e0d483a3080e301a882c3090c7a0c42881c10922030c248518310a1df07d412750e38d221a2434b869d04de07fc1688248a1bb01440584279820a09e27c8c5f51f2141de2d98596831306440c49076802b0ee400a50d5836e14240a550d3a1a610a421791d0a1a746dc21a91baa19f064407480a0a19315542a990c589ba13f27f1c4111fc541ee20d907a883f107c215902aa16b42d48dc8437237542d6216842f23a942be20b842308424722856c421083a108c8ef50ab83e6195a161c2c3266d429681f84132069428e31e86e6a1431b0c36e509d81b601840138fc1210f1c9c37e4fd1a082118c7e85081804e005c1f7863f07d541fe83f8433086a475283fd1cf086e474283dc415205d41e634e86910a4d41ce16493e88ff3009c00b87f8a0df4b540a4506d8c8602bc241501b871a49a278dc1af1e353f56875834322b13f4e1b0880688d7004c002846a9f8f1b0c36c4fbf8c7217b27ddc0671f76107421490b49f77019c0308fd508223f4a7dcc3431fb53ede452822c9f6b1b1436c4fb3907212c44274faf9f5e1b147d84faf90723ec44118faf0a7620aa7d8c839104614d44174faf80ce018c26e85269f5b090495481509f5720e42af88329f531b1c36c4fa7802e009431f8643045d3e8e15283089f430d3c40a4f9f908a208c1fb882e9f3b201c40e836110293e6e31f8d94901f2054403835d101d3e660328063069d09e613c80829a571c243c8841d1a550e5e0d583969f2f0e8412982e89f2b1bdc11e4f93864e0e0a7c8c2cb04793e3e27b81428fab1f543d547898f121e7a77ed23324711f3e4d7899906d2264a39cc1fd0552))) (q (ReplayFast.packedGroup 6 0x50ce27186a2a863126c5a6542f8a622a22a16c53514e9317e626856118bd50a636c86df0d8a15325dcccd506ba2ee25d5ccc506ba2eaaa13ce05284b01440d054239dc635f2a10c55f0ace39029e7c6e327c53abe1b38baa9c4b191c75745e18bc24f3c7014e0b9c4a159c2b48e0a9c4b39242b68e24a833128c2294e3586be330a707c1f72815380e7078e029c0b06740d080fd0169380e70285690abe380a702ce050ac638d26e2cdb50ad2371260bc53d16ab14fc5294b5396a60d8c5aa4b5396a60db460b5411a48a1482a04c441240d35fe6bf85411ac52e268568a5c96e32dc41ad835d17114fc61b4836b06be2d9a9f6c36906d626e29f3caad14ba14ec54153cb86ce273a934d40724d1496e068925a9e830da41b58b7e9ce7024404b80c701aa3d0271ec55f1c7938b6a0083808a5f38b4297941b150538b671693cb1ce54f7e2af8e3e987b30f4a0c4e2d9c5a392429c8dc4a79714cc29f8dd0a783024c1c1408185920202739cde70a6239ca850c6af0d6a1ac46824fb19f2605e4741c15d069d230e46288c32831388e2a089ea8bc3178470bc321185f04e419b45e1a79e17846174c2d8abe30ca5b0cb61185930f606c8294985f30f461f4b6396c630ba6fdc55309ed31d644b8c74987b15a42af8c3c8bc3388c1f383e107c61b8c6fd86a71c2e1b0c37385e50bc242849ef86a309ea15149f6832f281248cc9128f7e9c2f37ec60a93f12822388c1f083e30dc637ec9fd83e70d4e154c9e0941d0dce179470b8fb127960e161c18385012a500270bc55309963a0c2b4855f27ce385c6dc861b23bd4fc66fd8c1527e1507e049809507094fc671393f0a83b4ffc27c54119c4637ec35386e328221b9c2f28fc6a83714dc2a08a4ea7cf15a42af93e71c2d3cd606380d103da3cd2a0cd401006a05ee0bd83829c4f3e4c0bd8e26a82f294c29c8a889c4f3e4c713817902b9504671183e306d23a0aa04d3c7034606745c7817b019200d2a00c32d065e00d29e3c09301220682926ca0506ba26e275ec6b50d663252711cdfb182a493475e922b1f5650049f6940909fa04dc09880d5094612949198e2307993af6a0093cf1bf64f1c75e84fd282250569e5936187061a54377524d9bf63dfc6fd93612499501ea069406a60f49145a693070a555046a0693c0a49b49343785361a6c213f40c993cf1d7a50441d693c0a82337ec9e3940d873e4f141ad8a1aa80f4f145235403833a068407e81ec96e32dc41b38ca2a6174c2c24053c78d4e1b8c19386cb1f260e040bc9403052a4f1c10154039c4e038449c93ff0b2e145427b53fda806284275ed3fd1bf6501ca0084f709fa04c49ea8e27279e3af2a05c2cf05293af66fd8cbd06ba2ab475e89c4a81348942cb8f350386496aa03d3fd1bf63dfc556540386b628f29fecdfb27fa500427b84fd02624f549f78e27864e1b2c7138358a80337ec9ffc6930ddd4f1e3508693278d4ff66fd893927dd4d869b08dfaa7bb4f7454b53fb8d4e3c829fbc56914114fd61af8a16a7e32ab49f7c35f14214fb635386e3065a173c35153eb83260e0a9f3c4b11b7137ee6fd93cf27cb157c9f0c56914c937ee6fd93e0a7c718e448c53e1a79e386a6fdcdfb152d4f7e34984ef0db9388e34e85cf0b9a4c4427e4dfb9bf635249e786490ac6388a9eec56314cd37ee73f93cf1bf54f6e26e854509ed496e06e925a9dc70d6c6624cbd99c2158c65e475d8eba3b8c8f253499dbe1b349a453d9864e1b2c9e353d3a7ae4f4a9e7c6a7279d4f5e2b3855f1c754f4e9c68e46a3d7177447f91ea9d7b18a47e34e159c2a37ec73f4e21877a115a6fdc5631c4137b66fd860f0c3637b26fdcebd0c2a37ea9ccd3991b2d4f3e31f89889c3f01340584e158ad2157c70a4b358ad62cd2709ce131c3e158c32a8e7c9c2715a42af86551c25387e32a8e1ea79b0b4433c4e839d06158c2af8e249d073a0c2b48e188d031a0419953cb83260eb29e3d3490701366e07f80b0984330846cd4b41a78e3a0c2b28b40a78f157c2b58b38987f30fc2b18c5e9c4f1ccc1c04c6d98da157c6304ae38c2a42b2570cae115c6159462f4ae18abe15ac5704e1b9c4e157c2b48e1aa78b0da41af8a049c4f389c2b18e84a783157c2b48d72a77f35949dec6150a82175c585d1f30da92c26584855f16154eee35493b18c7626229d7c3cf025213f2590d3af164215a45a053af8ae215ac7124b1d8c722c72704ce390ac63822706c5631c19351631c8b4d08ae126c6a28b1c964f33142af8cc6964b2c942af8565164d2c9671a856b164935c62b18d70a757158c70553a99c7e157c72453a3864e0e1a9d0cc4b2737158c61d539986b6339a9cbc5611d354e5631d8918a72318f44c44d498c723522597c56f165d38462b0856d1c212cd62af8b34a71b15842b38e7e965f15842b38b2ea6d7126c9b553878caa3a529c2c5610ada386a9c1c56113e54dee2b0937aa7031584746537f86be33829bec61518654dee2b68c3ca6f3159c2b08e82a6eb15b470c536f8ac2159c62f4e0f8ac215b42b38e0ea6db15842b38e8496c70db45b1536b89862d329b4c56d16414d961938edf0d8e1ccc1a853638d8e0d429b0c6930de14d7e1af8cc6a6bb0c0c1d5535b8c4e19fa9acc245069d4d5e2b38b409d67159c7595355a6923b7a9a9c4c30b7d4d463639334a69b) (q (ReplayFast.packedGroup 6 0x136c3088baa91db362462b835b19a5142e2858b9f15064e5c4768a830ac24e1c751475d950615843ae8ea2973f3dbc29b48ed8fc214da466c8ed1199142e2858cbc8d732e7c2b086b9176231441ae8ccc8d731ae45d48c4906ba330a35cc4db176e1ae42b18c3b173a32e46cb8db4976f373462b8cd3176e18645d5c6c119e52e7e5d58b9f177e339c1ae8c62973f2e7c5dc8c58973f31bc35c84d70ada4dec5cf8db91976365e30c8cf297572eac6254d71a6ca35c42b1933e9afb1b8c48c86451afa365c706d3510451365e2b6937b19760d6c6b94d7d9afa312c77193511d5d33d663785611c1931be9c28e408a1731bc28587a4982705e492d47a595421584541475d8c923a7a285c50b0d7735dc29b450b8eba158453f85610dc64e5454286491b0a38cc35c857b09b6372c28586bb26ca333a3aec6e3272a1d746cb8e3b1d32377c1ea86110f491d763ae86490dc64e5454f475d8dc64e5474e8c131c8236747508de30eba4a12679c5c9062e3aaa66ac0cf0b3d31be6378cbc99a333442b093aa99a34dd471f4cbd997a1584663c56314c132f69078a7698df14dc92e8d7718de15846c38cc70d9632f2663cd8726aa32f69ee8cd098df116c74d86ef0d0a38643238e9498c34a8479e4c4d82f20e0a476c8ed124130fe26284bd01c5178635094008a6f14dc2f08aa50a6e51a2461d40109f914de725853706420c9c63088c319e631ba461c537062a1a8462688c30a5a13e427b8129079e176c61f48c3987e230c6638c4d18c214dc193835f19ee32f435793bb28ee183c67a4c3f98c214dc19089f49187230c6638c610a6e0c9c9f748c38a6e0c846308cc7189a0c9c19686a1256e505461f84fd1aba0f744614cc79c9631845564c4d989a318429b832719aa0d7c6708cc699ab318429b832118bd318629b8cd518c24f7c19393f499ab14dc1938695062a1a849ef8c611c8a335429684f909ee04a41e785dba666176a66ac6ef0abe3352722cc6127be14dc193945c988f50d49834c39987222ac6234c618a6e0c843d6c55f13e51bce2af8aa08a6f31849a487ad0a6e4fbc3794c618f5a1bcc29b93ef0ffb3b7c399817b1f611eb629b8e4b1559142e3fd87fd0f821eb47b2850b0bb52d560bd838107061ccc0bc8f768de714dc4fa8c2f0a6e2aa463086f30a6e4b6c32a8b551c894b8e1b28a10a5b7318437986af0a6e51dc30a8a52a5a3183c35a94768de714dc3798c2f13e93a5e1ee84fc8de714dc3798c0898c314dc7258c6118e53a4e02b83ed18d300cc1154c61985e313229bc55f27be14dc2a08a508a6f2a7429b934918d214dc6308c1527be335674b8ced0d6a3352634d37f13e531869bf93df0a6e4b6c6308c6906be4d246734c698a6e4d249ef92db0d5e4dfc63085c9277a0d7c6554c61989614f46318bbda6fa225c3f487c112be30ca29bcc6127be4dfc4f98c690a6e2ef474885c70bfa4cc48f985d6977b1abc1b594770bfa183c5de935d1d253a5e3578cd586be51dc3078ce927764fda634d3df0a6e4f7c6348e9d1cde1acca3b85fd1d2d31a69bf93df13e64f6466a92d106be51dc2fe8ce498c3318463493df0d5e0da46cb85c9277d31a6630945727be4f649714c61a6fe31a4631865518c131a6a2b937f27b231a2a2bd3df26fe30a2a03d40713fd4f7e2af8e4b1541142e20a850aa6ff30bca374cd58d661ad466a45378a6e2a1a9b7c209043200d25c0cb8106c62db29afc38303260cda970d47919254b6e37994209d530da46344c4da8e63132635c63b0905313672593a88de717846268ea925b61bcc635835f27b233ba96dc5e1189a5152754cc4d1c96178471acea90ace3942626ce3525b64b8462686f3269215849bf936e989b4b8471a92db0de631349a4935ea3cb183ca2b91e4a5c34b6c72593791c914b6e2b393de985330a41b492da98534b84614547f9842319aa3ecce9276232ea70cce9f276238629efce3527be1bcc9a4944f28bb0d7ca2e547b941651e61b18a369c6b4f6471a947928e651ec1af8ce18ac23382a3dce350de627d2a3cce3527b2392c7248cc70de60d7c6264e358ace4f6437993df289e38d49eb86b30a6e51dc2af85fd1c711bce9b081790de54f7e72593dea8ef1b54a3ad1f31ec951ce7259378998b0d8c66253e18ac228ea9eec363150539ee2b08e7a9c974f847258aa8a6db2a5c2b08a789c974f849ee93e10dc64e5492e8e2498134db47254c0198121584600547199c20e3c7424eab8d061efc7b247b5812e1ed2712ceab1c4a3ad2a37c55f0ace29daa36c55f18c61924632546b84d61b62a2fc05308954f862af945f27c151a62f094678abe2a62a2fd45f0dc64e542af8a9f28c3157c3248a9c9cdb15dc2bc8e6ca8bf4974a2c545d8ace2c9a5ffc55f0ace2ffaa2dc5770af22a1aa2cc55f15454936926835b06ce26d2a2bcf650ebe1f2271ec5671c7951562b39454a80335741ee940091ff23fc336544f8ace513aa2ac55f1c6d514e2af8e38a8a3040c0d1544f8abe312aa26c35b141d303e1ad8a0a8f4b3a246078e990bba1d763d2875ca89717fc76d544986b632aa99fd33f1875511e1e083eca88b508c625544397ce0a22a20c6450dcd50fe2928527094a166aa16d42d149950bea178a52a87b033c2ce543b89c647da379cd471a660384379543986ca2812a1ac4a31699) (ReplayFast.packedGroup 6 0x1a369f88b52865f2a1452f853115290a4619785331471065635d817b0a5a14dc14883270d1a18ec26185c3032a16ea346c17b0a5a0a443468b6914ea2b8c4eb89fb06d2362c29c8d6895c705ec296829114ea498c5624a7582f614b4148868d16d205c453a89d715c52da635483270dc61374366896b09ee0f7465c4ae395c62da41b48c5b0a7230da5b4c3690c922802571cae30c9235ac29c8d8c95c735bc29c8d8e94eb0a445718a7515912b8e148817118de29d6958817a93af0c9c617468d85224d240bd829102e21a343ae8c210a662a543248a908d1b14b493187a4852305ec2968537052218ec26193b10b8616ec3468195870606542f0c47f1a2a113491642918522178470b8c3c919f276429f89d68bc30a440bd85e1119e276e53f853f14b1233e610853f186117862f08c3c919b276429989da8bc30c8461785370fc20cb62f0832c8ebb374c6e485391c6117862b08a4d0a7229d2197cd630a7235ea196c32d0a7e14cc6e7432d9c5614e46e142918eba501c29b86e312320a440bd852d0bc23dbc19685370dc624647b78c3a865b1a84196832f1aba13dc1ee8473246616ec609859e8bc314dc7b782910eba05ec2f088cd0ac22ee42988a86919b1584619853118b117865db94451752314c3248c5685231d740bd8b690a5a2eac14886a1062a13e427b88cd02520f3c2f089850bb6233a3aecbbd02f62b8c5cf8ac5177a05ec70b8ae3173e1d72571c52d16aa14dc57184bd06420e0c2de81790b3d30c652d864914bd2ef670b87a516d305ec296921c96ab0c849af4ae38a6e170c29b81db115603842cf85ba915734cc6a347fda1da3f7420e90ea8d730d744e7417b8d7605ea285c52716d214820bdc50b064e05ec62593c5064e48ba285cb550ffa22ac28586b902f6312c5de8c3915c52ef663188aa96ab05ec45593d927892b8e35493b115c62d5496585631ae92d56a3a8b549157142c35486b9276205ec6258bbd115648bc61c8cbd18624a2c3f487c10706064c27f83cf12a2310a618c615186130e6354853727621b8c7b484dd0d9a04dca2384f698631aa49d88c30915714dc2a18c311886185494587e90f82172461c88ab0caa3102618cc330ac630c25ded3d9245d2d5644b86d506d24cb235cc50b177a05ec3fe8cc316aa1ae45aa92df02f51ae61b486b914912ef60bd8b5506d2319a5aac7fd02f6312c2858bbd198627ec2e4930f16aa137427b83cf0baa47cc63a4b55a61e4a2c3f487c112a20f3c5aa84f699871aa437182912881319e30a860f1ad5318e9e2817a987b4f1491747fd8a6e142c2a187fd177b05ec3688c4b24d105ee625817b187a1a541938bbc987b142c354853718ce4ec40bd86e3187a3da426e813709ee318c366944698c7312c371850b0d52319c29b93b1187a3da409b817b09ba13dca0386c5288d30f628586a918ce4ec44618c3d02f6319c2858cc31899310e621856318c5330e9f58cbd8a6e16f42e18c130982167a65cc5d104060e02633cc67158a30f46338c97959231be3248acc96ab1a4c5aa4c6782f631bc29b86e3123219140bd850b0706319c7b493db032611cc2e14c678a6e142c371891902f6191461e8c3b870630ec0bc859f097a170c0c98c4d9d9613e20bdc50b0d5214dc2a4817b2762230e550856314e105ee28586a90dc65104633850b0a6e1524625817b064e2334461417b8a6e142c2a1817b07060e040bc873302ba0d3c6264c678a1614dc2a48c4b18ce14dc28585490706150c098817902ba0e043998c4b069e501a633c327280d313628585370a92312ca034c3d989649749ec9406977b497ca0342918a6e4f046268381177a0a44377869309ee35741ee8c3c977b2ef46334c3b9876064c2de4c6f8d2a497a633cc3f0b76170c2c88d5098cb0eec20548c38d424f1c4614c518fae09ea625ce170a1531262ff8ec8987713fc23985ba983b0d7c4f94bbd804a0a5235cc6af28ed142e35d850b14fe158454e450b9892158461d850b183a1ae46248c4b1d520da45de4c3b8a161ae462485611b3a1abc61d947698971aac9d8921498931ae460e850b18963144632850b1892319c1b4939a98cf4ec4342935498cb362435794770c2a358a628d2dd189729dc35593b1198d1ae660e850b18964f6435c85611851312e9ec850b183a1ae496e4c4986d2312a35cc6b9189231442b086ab0cc615b41b1947c98a31ae435593b10da233142b193dd1971312635c92e10d5615849d8856d1ae530ee30a8d64983b142c60e8c3b0ac22a7c2b08a9d0ac219245514c3b983a1ae461d8561261930ee35c8c1d0ac230ec624836319d131262b0836318921ac46724c498c1e51da61dc5611b324b4464b4c1d94fe3074610ca810c922a1260ed47b0d7314dc3f08e268a17142c35c86bb064e0c845d5cbab19d615846104bab98ce158462a46b98a6e3dbc5d585370dc6246432283270642497460e81e3031a1ae260ecbab183a30ec19085611af930ee1939423064235c260ecbab0642303e9bd93a0975714dc7b785371aee2eac1938321176e30741908c0e983b15849cc4c0f8ac2318a5dbd34518a12eae29b8d770d1a4ec41938321062a2eac2b08bb7141e0d6c51d4bb9a89235925dbc5c918b2319460e8c3309ae1b04950928497571a349d88327064251144f78ba9981e35ec6b18d851926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ee6098cf327da2f2a021c167008625844b3853b27ce2dac2aa8bbd163a49925b5c53b0086059c4b089671c152d461128bf08a77010c0b3896112ce2d4429d836d182e26fa5a8cb5102ce010c4b0896706da2d764e28b5b8ace26fa5a8c04302ce25845a889678c721a9c373869b213a089419b812f042201ac9b5896708de120a5a8c16712c2010c7018b5124ca155458ed38b0e0a2d6c2e683df16392d6e7cc8211044a2ff43da80c701a207b25a8c16716a12d5ea1c89b896a350e45bf4a75832648824b0c167008629d45a88639098611fc24183df12c23f025a8c16716a22eac5be8b6a96a32d6c5ab8b5d0ada2d425bec56d265231125b5c56d1af12d465be8c2494eb059c53a8ceb02ce309c53a47b58346067c09787b486f70a0c1bd42a185060a8258ec6390d4e4a6c2414967969a0b9c65a496185ce4c9a1f3c139278e258446783e692c3233c27e84e123ed0f9e1f38bf0919f0f8426f84fc8f772c7422b47b5812600d2237c09708dd1c8e24f859c8b4b032406c83088b470b3c14b459b8dce4ed40cf42e781c20b9a2c7c1c102b9148e06e93c285cf033c18441679aee0e7c02186390cc61a9c29189890dce163c14e82fd056e088c107806b27920a6c982928108764914966932726360ae493a86f50aae1c842cd84971e764dcc0b382e68b1f1a9c31c86e70d32061c1d681df03b2020c2c4858f00d632d499383e31f8213f409c8b1c8b1f022431c82f500d6155c21d87b51f4a0b34390848509461c0433b805f02ce03b42f493d10df24d3c02089608a47010c31c86a713121b9c291822105fa0adc03592cd260a4baa291c3ad03b215542918f0f0e0a1bd42c488cf053e4e9434345238d1e1a64177830705ea01ac38292450f6a14bc251852089d3070408f815a88df0ef401a40b589d22802021c6390d4e0244021846f016a148c0f186e7213a013c1108d0d252a170c2a8858f0b16495a05ac6390d4e04e4373869909fa08942f483e3044202d47628cbc8a47352423780450422088431c86a70dce0a6434385550e0a4f9c46789db050628a429e8a2288df010c23786a70c721b9c34c83ad00d606646d68d4489d30dac4e8446f809e010c02286390d4e1b9c23781e31a96089c6868033252a48b4843446f80861a9c31c86e708de12ce6a2806a88df010c35386390dce013c02280af044e00bc01981f50aaa1c14297869b0d1e1a641d6835100d607640ad922d0a450a2e31b828a84ff1eec293404388de010c6848231827204b627e81118d420cda042c6a712ce1a9c62b943a8087352423780450c72198c0c386a718ce2dac68483310dce1be411282111a1a0a643808687011a010c09781970332160c2e185bf010a154477393d50a021bec2d2848908222d44778827f1e35010e38086f90b46010c382842509d234946e4828317f5010e38086f90b42010c0f085b50aa202d4391850108b611ec21d8721076a10441fd92110965010e2d180430e0216840c385bf010a067477382310df616942448411022212ec09692a30f5133560658cd49a1b130c7624b6b96d6024431c86a71a12013c5f8909d0dcd2ff69328f9917f934265ad8c1316ba33ce9f689e899d7159c5d54ce9894a48e25c1cd61071234323dcc6910d3a1ee25bfcb7f0ace2e0a62cc31f06ad259e18f896696d700cc633801f0c72173411386a7053233a429784e30a7633ac5de836d06c62dac29f8c5899d714bc022831f24ca1b349f381970d460db434385570b060ddc4db4ce98066007c11380450aaa339e3828d94999b0db44e8435786ae0d3a663c0dd01c248e498f4cc5882a40ea633c0af0c721a9c15786e7196a01aa5afc6390d4e319a5aec36906da2d7c32a8b5c996b4c9c5a64c678d361b9a62ccca9195a14f465a4bfd825e47da5f8d1f71926319a5a8cbf116a20db45fe4ba997523162661c38d18f532f607f867e99730eec6494c739a420a0c6d74b8b87120a0c6844b7b96e62dec1c48b8a96cb31cc5b28b669947506ca0b4c278ace2d5e7a08b57184d3026a108c0898cf04bc19b4c578d9a4a9a5c7c12f006911be6338c57077a11bc5c780cf1f81324e1918325006931de1948c768fe701443f9451b8a36322e28886a2919f233c9f34c81a36a1bac8f14c77865600d263acfe70a1240fa639c38f07262dd2637ca4d0a7a294a633c0af1c42315a631c7050dcd2d865b0940298b3347c1c98ca298af18e43538be095c7356c32a8d5494eb2b8c53a4be180d61b9a148c291148d2d6e5ad92f517c20d9c6d94c558d9a139419586a2989747b401a813109f12eae5d58d86988702bc23f4c4194922b341b48a0098770e341c78c808a7730ec6b68d870a76367a61dcd7f0a7e14f46b34c39a7c228da61bc3a1074644a2619c38914612a26a2d8a970af62a22617d27d285930ae55185751529308602f8d2e982727fc9e58a4697970db44d94bbd948e2ee650d8361139d2ede1b1836d13692ed6688839319252eae5da836718a92ea61c7838d19152dc65b88b9f9e1a0994130825b1ff52dc692689b296d31b1c5b4411b823604743514b6986560d425b1c36714912d860df819c96b72d8c63b4b538c0e2e5c6fa860b1c0124861c9896e91af07b40cd4881924222041b288d695c72f2c9978d9e94eb31cc5ad836d1855275e3588e768d1b1a3435dcb7116c1) (ReplayFast.packedGroup 6 0xada5a3c8ef168e0d8444d4b479bba23bc491821b1e6d18465a386109c933b5c36c4b47818e2d1a5a4c82106b620624bac0c7169118463088975198a25ea4bac6110bf225d42ff8fa9127525d67d489748c2318442fc86c31c7e17cc36c897a9c8b0ddc47b88d3071e243a71fc0d30056093c04b9003012a39042f789768d8738fc36185ef12f538fe34a80d30056093c04a8093070e38cc4748977130e24242f983931ff938ce7a480d30056093c04a8e331c7e39042f988e713020e4c4824e418c6e3fe271fc637201938ce069802b049e025c8108fe120062f3c1a388e69c6313d41f74b8b971622ba6eed41f1906217a4c1c09501263772456c8ad13060a0c485493586ee407a308c611126a25c64ba85ff127524d62fc86d901a600ac363824f111f17c4800461192f625c4069802b1c62223c49a861112f24d4412788e720020cfc80f4e3181a600ac128824904b64002713c095201e025c81b863712ed388631f85ec9b3b18f448c4d9196162542596c6151b392bf69ab8b2c95f72bf46a0856b15f52bf62b2855f15f92cee59d856b1d092c265848b3d8ad615946c84b35966a2cf42b28e7e9c334e7c0d14df58ad639226e9c12b132937162b68a4c9b771a94355868c9b6b011417782b69b670dac4e24daf86d6271a615d2a10ba91e1e95d878695132a246158aae9acf03e46b3437d86320a0c1be4dad8a261c7a1e4c3c91f81253600e894c9b530da451e4da587c613da0b7c16f0069346612f88ff91fe17725facbf51b4a0a0c68c478980b2016c02f8fde87b70edc223878907b5367e0278ec49b3b257c29f8b0a9b333da42a18d9780aa13da6c6c4c308f5362e4cc89af06c626526c2c2c9047d35fe6d48d19072632726bec49724e1349e1418d23087e349a6bdc49d081935e61e985d497bb18ac36f4bd5979e45b42fa91cc979f17c42f791628e7f09b41d4461fa0ce42a40c590b08c0f181c30f873f179e180c5e6473f8bfa183c5ea461f8c16185c30e8eb68c0f181c5cc8bd10c222f72303c6071c02186476046078c3e181a0ebc637126d03a607481911e8e1cfc0eb4d7581c600ac1234d7384c601da3f9c7e50fe535c601683ec8407080c1494d6d8bd2331a2c1d27b0b0535ae06580df099d35a600d8d649acf0b0494687f69acb00c41f64d6383523ef40a44d5ba666177215dc2bb05d1355631b913e96ff0d0c5bf4d49820e020a6a2c1c523fd34be0fe82d3048d01ee08b807b02b534ae16883109a4b500c0de819c8b1f047c2c74047808e050a4efc16102be032c4ef4d218452112c68fc31f00a60cda688cd1d07fa195e00680130cad34365248aaf039a26c262bc63918ad342624c866099e7045c0af4ceba526351a25bc487096d331e02b822e998b17e47d44cbd82724992466c8cd13c132b613a83aa99571b3418f83509923183c1ea853f0bba47cc9624c8da59e1b62633d1ed09ed315e18186270cf10de63ba8378988b48b4a084c3780ae11ba052c3b9091e017c04781af281e4f44036933b269e11149db816b0149117e07c845e818301640604c279956157c65641ff83fe092a612c09505a6038a1fdc48f07720fea483c1b7120d304e40a835b10392ff607880728fdb039c01c87ec96ff0d048a74b2f882e4712592c341067e435a4b3ced90bed235e76d91f312d922de932822c8fef0b04774439d83620e7211ac3430469082e362820a8fa702bc63c47bb965e2c923dcc05b25c91ede0d58c9080ff0a1403f46dd8bea1f4c7c845e3885200f403845259a56107491a87b70022000c64642fb85f60bb4071421d80aa492409f420b8a8e1b720aac325066d027e3fb88968087010c10d8043042e18e402186270f764d2c02187bb043a18e4313820b1826027c1f18bf10bda1a7427e8131014e22dc01a40a78122025c240409f80861eec60988b70c721eec04f80430c4e17b42e685250aaa304c10e930b014e4e7c0aa852f171209fe8579031198a41320aac20b0bda17349858091006a1494348869d0aaa331c3dc827f20f248b48778c5102aa08dc23d4525a48a2f0c23d409f8bc6027a13fc15720f105de0ab852702a733a4292409f8086082c3dd821d18260f7c46b80290aaa1a9c9348c7702ee14bc04f412582ae0d5204fcbfd0086082c3dd8125182608741ef88d724d2061c04f811702a6500a04fc3df0d4e15549348029043a31dc0bb840b04160a645c4859524d23104313834f16fe341c8a187af08ea2a2404f417789ca1b340ab827f18ad05be63b8c56824b010c313820b0f76087460983df11ae047c0bb80290aaa04945c4926908160d3c8a1824502de1eba092c125023e05dc2aa943f0d9a49a246bc03512ce024c04880c701a2235a609c6270c721a9c181924f0dce19fc2f6846700d52ff63dd86a727611eee02182170d4e18e43dd4bfb86d2204a45bcf99116d2fc62e683e10bd92f2e0f1818c975730dc8c583a722591eee3dd8be0970715842b68940813f42648c29195224646cc075809e96ff099c1a74b7d83c6068a5b5c38d140525866e285670ada36ea021c0430442258258ec1bb24e9275e0d1819f02323bfa4b3c055028505be25f816e91332e0c6d9488189c60f321f3c6cd2865059e90d89d68087010c0b3896102720cdc93283e70d4248c403085a509fa17a44408b9f11320d8c43d496182ce)) (q (ReplayFast.packedGroup 6 0x12de07987d5096d21760ac8daa8f5312643cd444388ba12dc31b87a90886111a414c3390f8512de22e84b690370ef41f7465d858e1972406cb2512dd20065b58a048f6b4aac500461f871e330a30eccd31a7a0e246c444079a7e337c1c48d8e85b710742089034833744848d890fb2276101c84b4191803a00cc1f7409b82724f1a043c36911750086010861f010e259430d892e8043026c010861f010e260c485861b11f10086010809b8c3e0644400402185b600841ba880d0c3e021c11087b50c3a086c04880930336217443c8f631121008630f82db0122024c2b28021033e21ca010c56503220b6c0438021012200b401480190056186c04d88bb02722192409c63f1115203630f88868f6b0244049819b10e622b47a8461f85b60644204416b8506025c0488095012602748429071087e05ac48441898312187a204c021012200b400c802b0812204c3da88690ac6157c40648139182220c2af8f67118920364338f6710d510262b585651ed63d9c4aa419191120cc416d8087005200644068813030e04f40c884090c76222c42186151049102641a8829087e21320c8c0970122024c204888d220e064483a481385b60244049819f1009203619882db003200a40a18889010e0244049819b0662204c43f8d4b1f262014426880d1ec6206a446c0970122024c20490a691170f8c05342db85b6222604388530c362092443c853010e183c42146c38d86250c2af89408d87158c2b4895485b70b6c04386c310f9220e4608563117921fe1b488209027204c1af88188d871b0c00c802b05b63d5411746c381aa00b435386390d8521f65fd882085b70b6c06880c703da079c9e3813910fa3d9c35d487d810e21f4421860f10a521f606880c705b6079c9e381390d561aec06a802d0c7e1b0e93c86e68d772e0c4a28563127d0b6e16d926501a2031c36181e902721aec43e863b1c0521f616d926501a2031c36181e9027221f4043887f0c1e25942b0894a90ff255c2b0894890fb025c10d88870c721842361c6bb0d86086c31c88868d87078c43e863b1ed61b0a43ec08710fa183c436c9570aca21b243ec9650aca21ca361c08710de17f443646bb812e18460358d9485b7260c043885f014a3d5411082db111a18744b942db9e96021a143c15d06a5026e09f87b50285021e043802d005200640158efc810f0b6c1438087198a086c4b8897a810f0b6c4c18287010e241410d89010bfe23e2043c28705b6029404389230136245a052c9830426217a043c2db050e0e7c043809b05b60a1c10d89708137034c06889830056093c06a8097012a024c2fc8fc70d76084c43f86d90d8a167c5ea809b23d2157405288a6810f0b6c1438251010e239c1c48611042622a414189768d771aec7a788da8d77220c1c488f28c23024404a90830072039c04b809522f632948bc42db810e0a1c42b8cc50bf20b6c7e386c30bf2034c6628fc7283e184403480950056024c127827b0d7621f417c809b10fe220c5c5890e91070e341c788d290ff44542f9910c90fb33142fc8fc70d7621f4475835b11951aee35d88c690fb193c32389868c2317e416d8fc70c221b0c9a8891f122e181448846c3924e507c47b80d301a203540158f4911b61b641c986c5049e167c489929f1229184606980d10bf23f1ca0f80d50056184436188b5071a21f47a488b30db21b14127859f117e4a7c460487da6a2200646588c70c0a22ea361c5f91f52034c06885f91f8e0b6ca0f80d5012e025401586d90d8a093c2cf86bb01362f3c722835b23d2157447046bb86b6239a308c5f91f8e23442fc8fc70c224d444c589810c0a24f2308c35b11e50c262fc842321a50b6e7d48ddc850f021c1438cc505b6025404985f91f8e1b6434a86c5070e099406880d50b3e00a40b180d30042031c6ba888310fa227443f888b11120e2494f42db8bf23ea416d4287810e099444d42858c7e39ca052c8fd0506258a04dc5f10bde4502043c0870bf23ea442b4087810e184414282870436026c1848087014a223c4578e268613021c18485f9014a025404988c9266e0e1a04dc3090bf2026a184c087050a3774143c0d3018e0064015830910c2260c1134285850a0a1c16dd41f10c10a1e14286110442021c05286bb24761b0c4478e26850b085c30840a5818e006413992c081373f1c79c40878c22025c0488087012a024c72582db113e20044778985124623a47a4890d11420e247f4900d1f9640848098fdb050a0a0c14380eb091e0ee40d78115014a060495c843f0e6e026c0b948e99c96248c47488ee9193248c47780d3005625ec12788c9121a23a64c18f36919322841c485f31ff9227e2fc8fc70c220b6c2fc888f119218e433c488f81a600ac127889f111d23264bc89810c9225da457ce33113e25da450c0950126403c49a8fec913f17cc71f42db8bf22d1c7e3891b1cee3d2404b8095012622bc1c6889f05b625d410d826906b6031446482831182156c88942db9c960254474828322ee0b6c43e821b169222ca44fc91b113e2284110821711660d9c43e489f92ea086c10b835b113d22be4798e7f115e088410b92af11a139fe1c48987012a0a0c8bb82db113a0d6c10d88d09cef246ca0f88d312ea086c799491b9c9617e448d8fc7124e195448b4b479c962d1c4914e4b81220254a0f885f0c82) (q (ReplayFast.packedGroup 6 0xb04475905a829f0d1c0a78d84834b095c45d4185a52e3caa07dc38b034a03ec832818520c2037c2148914801f003c82e41a581f641940d2848720c6122c834818520c207146d69066838b10f482b80fb20ca0694245906920ba07148288347037e41540e18ef901ee16bc1d18d62834b03ec83280f703491ea628c905081ef03cc07b8962834b06941c5452583ee0a9414a41a5830a418421e9057034a037c2929239248a0eec831905f011e00f412c80c08a4b10f44bc9056830b10f482b852520a2417416480fb20ca06f482a80f7030a3f2420e84890bea09647c0452581f64194244843d20ae06943d4905501ee14942849069038641748298ef905920d1c04587b88a4b417407d90650f52415424480f70a4a3f2421e905701960b2400785f3242641aa3d4c0fb20ca122421e905707f206ec0df8fc920a641a482e80f30a121f12248c2ef1f9103ee07d838b9f92061606587d681f741741c5906b087a415c0d280df01960b2407d9051038207140de905320d2415404580ef0922416c33a83a3030a1cf40ea85a109a1061621e905700ba06940c2449181f641440de905501de0704829808b038a41a421e9057034a037c0658255074a12440ea85a109a210f482b82c900ba069433187cd0f521d82248c0fb20a206f482a80ef0382414c04581c520d210f482b82c900ba069439e81858f361254248906081f710f482b8347059206944b880fb20aa03bc0c24971887a415c398929704b210f482b8347071641ac0d280dd20e6071c078905920b6250e1528c0c871710f482b825d128603bc82a81bd03764144829905d068e03ec1c59235000a1c244b8494392ea10f482b825d034a250c83085f3084634444bcc2c920b9250e9229063087a415c12e897920d225d44bd9405128525ee047843d20ae4dc478b905c92eb10f482b825d017e25e4834849512ea41824bcc43d20ae06940e2905120e641724bbd051068e41724bac0bf087a415c0d2905d092241a40e2907320a11246248879c92e7037c06584d092cb03d40788963a0aa0fe47e44957874241724a2c7cd20b90ba616082e88ef709ac835443d887a0374877443d92ae258c7e4826704d6416c83580f1087a1c0c64f8d7320be10d4211896520c910f64b1895704d641ac4a290691f92099c82d80f100b20ce40d2877b25aa03ec82e905507520afc1d0843d073641440ac8a39103e15fc473497180de01d4079842f084641944b7d05f12cb481483040fb837a06ec07d905092c709a44abc0dd12ab07d4124426184c2416a4a5cf1f20d5252606e8248928b07140df9051087a415249fc509080103ee07d9052887b3f24077893f20a6070c49e826520ba0d0482e90690dd603bc0d292f703a610f24a0c2a5061924fe82e893d1282418424b893e9283045482e893d127e12344a0906485d3199c1744941834a3f244a083391e4e250e902905e9283072482e910920b60ea41d28341140924fe08a808b034a0d043dc493d859a417249ac8f520bd1d0e9608fc888ab042422a426d84da09c482d804b20d503e620d80f88b5b0fe482a81a9091203dc1a083a30e8624d497687410b5924d61fc90550352017c0a48009059a06023a1c3f920aa03dc0d487430b5b16b40ea49278682414248fc27320b523be477801f2581246e00f921e922f10bc48ad2390776417a489c89b099d003e0da805b068e243c992936726ee003c120490f8012002c7d6490b85720b4482b905d03e60d1c482c24125523e2247dc66911f524060ad90509193140428488c891fb147c83440118022004c0a592a9047923ce3c88793246a4a5c0a5800f047923be153923891d7018408280e291d3107421090650b66419a473c1ab057e1e6a162c08d058a4c92470c3c30e5d236e1e08eec91a7019477b8ef500de00dc0fa803d006a0f0482f48d183564172465c3a703a923260b19050918f033c0199238918b06d482e48c18b6a489245fc0f300e522f602588bb85de416a07cc0f90cd612ea45ac41d08223f2438d905e9167097c1d082ba915f099403a43c989460f22456c08d215522a60d281ad035241a4828849f0b6614542cb48a7867e417238ec25704aa41ac7e488a10e3a4192450c04b20d622849238fc8914303e41658255113f10746be489b88ce417a3ced24520c5188e047848728c908d611a905088bf4fa482842e5a0a606c482e404b84c217bc20d866901f2122402583fd26420b92025c66901f2106c244804b05cb1eac44d404b876a417c00980070cd20b0407c845f05ca0a742f7841b26e24ddc3ce8073047a188c7e490570ba6012c134844a88bf17bc20d82c10cd203e424487650ec21da499087990ec63bac200865f08be12ec1d983b90af2116c831941920d1227682d866904a203e420e889d20d6227c3b38f8d20b9227e3c9870b1dd6001c039489d858203e4128841d1afa09ac82b489b88be15a425d47178e2e14aa44cc899206210748e048998822105c8224891a7ce223e6378c170a8229e2446d2651117014c09f48899afe355c1c48d04910f33fc6d183891a9d220e4418c9b0726345a441c38f071a321243fcd7f071e0e34643450f8a2e143c3514879900230cc524480190022872435cba911311ed63da8a8490d331dc6d5486794e227b41b48a348fab1f54860846320c91f56232845d20c5) (ReplayFast.packedGroup 6 0xe1c830802f04922eb444e416d870e4184017826d0491048e08f906902420e1c830805f20a2008c01480fb20ca05b424f905501c606a40838fc902461404283907720cd048e1c3906100be414449e810f0ca63084047841720c647ec82f4121804600a407d80e501ee038c24f9064823f048482b838720c200bc82e811f0246259482d82d105fe17bc835826f0491048e82e838720c2043c02f9051023e241c976812120ae06dc28481af20a6048c02d893d005e4d9c162905905a6093c1a98dab0d961bac4a941218b0a195c82d838720c217d4090805f20a206dc284893d021e0bfc487936682430e1c830805f20a2043c167905920ba0d1c09089068caf259402f9051036e0e1c8308509127a161e2fa871d05bb347432b8402835f0b7482b805f20a206bc82d89650b0d06be32c80e1070e418416e90570bea017c82880fb059e416482e81f312160d1c48285010a0e06bc834906701ee41dc8324659870e418416e90570bea017c828865906860bfa32cc05f20a20b7482b8587868606be1c39061092e017c82881af127a022c08787b885ff0e1c830805f20a2043c011802901f6039407b80e320ca127c24d90690f7a418a16ec38720c2017c828810f004600a401780fb05ba039407b896520ca416c1688f53046e093c124849b20d20ce4137906320d617bc3de42dd8b0e017c82882dd05a60b4482c905d20b60d0417f42dd8116017c82881af127a016c2c38181246a0e1c830810f005e03ec127824906720b749b3890720ca1404283906920ce127c83b4587870e125c83042ff870e418402f9051011606bc087893d26ce141c833850920d2016c5f181d327a24afc57f83770e96061c3db839f05fe41521c3c387023e41722c2c05f12ed147602f9051005203ec086905d1ea60d1c82b43a38686415a1c3c345094a41a402f9051090a06dc24e906501ee043c49e84a120c6023c3dc42e584aa20a4002823a82434aa4795411f924e017e08f874900be048482d82d120ae417416790590a3a418419f87c2823f047c829805f0242416c82e82cf20b20ddc168905703e6038449e803126760a3c31b82568243048428e906082430e8c82b85851f92097c02c811f20a641744b282e5011624f424b8be30ece04841d0896505d21dea090c11f20a6017c1d1905720ba0b4c82c837705ca2594045893d0b0a3f2402c849703024fcc090825f070e0b5c1d083991ace2dd437486eb20ca0ea490090688b0b047c829805f0746415c82e82d320b20ddc0908387019a006c58f905d07f241541d282d704d20ea45ba43a380be033400d83a304a209543a143a392ca0e8c834849905ca017408f9053011624f4992932117c64a5c07d851d20c217d47c881d100260ce4201850102c1147602f80e1068912e601e8914874700c425c848d092e41941d190608973259482e82e5023e414c045805f01c200c44ad90610bea443a172c11f05c90e8e28f872e873b09647e4405f80be4172149c48f04af3f0483141cb81f6095c12e905b11d63f220d8d22d20c5017e08f9053036204840878023005200bc07d805f01ca03dc0719065093a127c24d906120d2418c375855d03961e843e5839d20b1072e07b9065093e41a424d90630aba02fc39b875302e616140c385a1039648f482a405f823e414c0d8805f20ae0174045893d07462f8c0c09325252e1d4c99082930a02147483085f50806004c25c451d8a02047c82981b10062147c28c906920ce1bac2c38bc320c90a4e08f9053011624f40d8805f20ae01741d18be3252e00c414985f508164182149c05f20ae048408f802f073a4164795833905250e8e090811f0932125c249906920c2418c28e871e8527047c829805f20ae048449e802f073a416419f8292873b0e0c14d429383620174045827d06ee3cac1c38c890e9a4ddc9f993250cb20e7202fc6ff20c224a482e8157069a047c8298023005203ec02f80e501ee038c832849b093e418c83486f10aba1bac3928e6e80bf00bc12486ff20c2047c829892920ba0ce4128805f0362022c49e8023005200bc07d849717c606040e987670e6e1d4c16e906512c6038c781810d20aa416c91183a3072e0a743a58375052641624b1d065092e06c4087849b093e418c834855d0dd64bf40b942dd892e09441368fc9113a107413782dd0bde41aa37fc11f20a624a482e834d02ae00c438f828920c6129483486f10aba504a2bec5a7091a01642198de50fc247d46ff8ddf097615f437f4905859614242fa89049287123424b849320ca4184831809708b124a6017824e91cf1234a1b464d80ba07cc04680f704b20cfc32681c720a64ddc78b82c520d206d4828811f27aa249483348bb859e250a414c25517f91f163a892c30f2a1c0c1fe800700e90e561ca843d837241721cac43d011a0b1c24b805f01ee2f8c94b940f0f2a107407d893f080241442808bad20ae20a40b0428d85a209bc186829d0912128c21e906328561e343c9933b0eae0a9482c82c70c6e0264330828d072a41723d3d05903e20a2e163828a887b17d41c5cbad20ad0bae674801f071641ac8fe801f05d6416c1fc905501ea0f0c831808f0776417c832847d0faa121c77390670b5e109425a89290f4e239c82e438b99d20f0c1dd905f0716419423e87d5084e292a1c5cce9020e246a0e2c0fb0572)))) (q (q (ReplayFast.packedGroup 6 0xdd42d19058823f2eb482b801120d6047c18680e1059e17d482c90610b32417c319862f2472491492e83b320c604848328f130c7e1202090c49301f23f2407b842923ea110a08fcbad20ae0bb408f85f520c1047e008906b0c662eb482b811f20ca03ec9228073094a41a48318487011e03dc1cf80f91f9201641658f7f20ba1bac0dc8be303a60e6c11c834917b501ce033807301c5047e07d85f520c2127422c8073805a48e2008c38b0be2004407c8fc900ce41842118932802303e47e482650716008407c8fc901f60b2c0088fc301c6416408f82c325861c0c0399061092e0482039c0f91f92245c07c8fc9097201ca008c2cb004203e47e480fb01c21214008812120c2116425284a120ca41a48318435087a188a090c4231f01004607c8fc9001e03ec00881210f264a5c4bf815a834b23f482840f9a48e41ac0d285ef20c217c482b80f9038a03344638248838b491c83580f9034a17bc83085f111de415a0d2c1cb034a418492388bd20d506960e2924720d6075407c81a5054e415a0eac3f920aa1294834849d20ca16ac07c85bf17890716923906b038a09840e2924720d6008407d81051ea6069482b41c5a48e41ac01080fb038a415c0ea905b020a3d4a0eac3f920aa41740d583a50482419424681d4848303e46a441d5a48e41ac33382d701f2419433e88951126359a0e2d24720d600840e283f920aa0bac83481ad20ba090482d89650cce07543e6424185d641a482e86eb07f241540d68499248e41ac01081c500c203ec0828fc320b20b0c456874d0ea203dc3a9877320ca197c68486630c6e134483185a117d223820eac05d248e41ac0108061001e1d943b093771a3608f483181f10786012401a40f9923e03e40e5c2ab20c906c60d8817c82eb053482940f984a20fe482a83a701f241440d481cb02ea41820e5d24720d619ac4b283f920aa072c0ea87450ece25120e5c3f920aa16ac120417581f241442d6905c81f30fe482a83a7248e41ac335825102ea234482e82bf0f9a072c3b490610ec6122407c424185d641a211ac9651195073e00780fb02b9072e82a80f70952003c07d815d0a32147c83485c1091620ec41b92b282eb0fe482a800f0b5616bc0ba41c99142415a0d7c1ad20a900de82d84a90bf219f40fa84a120c6023c25290690cd612144b2800f0492094421e80371f920fe482a83a71ace1cfc48e4037886a016404782c1090a23ec0608f05006e0eec9194185830a2eb482d418584fa0b5c0d78251030906c61ba8396835f41640e4905b20ba0e940e581b120b641741d288d103920ce44b2800f01f60ea40c28245143e29041bb905302fa061c0e787410e8a1dc43b381af06e5072e82e90590126414c9d18377075223da0d8c8d1067225940078375064e0e5c3be81d326e24bdc469834d20a106be1d389650576180c4a54185a0b60e9c12f81c9075226e20bad06727aa41a20b6d05b04c605b4384874f019a43bc19c89570da505b60728bad1ae6416a0b4c25512ca1fd20a8c6690975053e82881b508bd048e210842d12dd02fe00780fb02b502f611a8fc881770ce433a826f256a41741cf93f880d3003c07d8af6802300844b2905b01ee419407d8069023e11648308423017e02f482880110a1241a411b806504ca415c2f983430f8a08fa008d0510042259482d80f720ca03ec034811f08b2418421180bf017602f40919069046e127c0329057039617cc00888f307f9048e828802112ca416c07b906501f601a408f845920c2108c05f8123024224fc03285f320ad048e21187910f2a48d438690d5000622ba08fcfc912ca416c05f82d1059e415c82c85f104ba0b0c08f906108461f1208fcfc912ca416c168905704ba17c4167905905861d349f9905d0246003c07d815d02b6147c19c90690dd63e2c0ba8375023d048e828896520b60b4482b825d0be20b3c82c82c325861c0c3a6923520ba03dc83280bb029e301c280800300ea10bc888905e824303ec07280f720ca00844b2905b08b2038c830849b00be0ee4831411fa4ea414a02fc4231dd5016e07d8065184a416438587670e061e6402c80211ea6416c82e896504c6199c2498d1b05d20e4432e400f80620e1c830800f090a0a4a007c151023e41a402d805f20a2048c82b8121127a0e1c007906082a3016c0919057070e418402f9051127a0544007c5f5001d0546070805b0246415c1c3906100be414408780bb01ee2594832905b0a3a0b3c0a890590e6217d40c2405b823e41a41c3906100be414407d85010a0e419c02d80f702424194070907680b7017c82888c520ba017c828812320ae0d1c0b6812320ae047c83481af20a60e1c830805f20a2016c49e80230bea06c499281d126424ddc38e824120b6004c0b483fd20ca107424841b1823e41a4018808f036105b601880e102da023c12b416d82da416c091905700be414402d893d264a4ddc1c39061127a17d438e823e82db048c82b838720c2017c828805b127a0b3c82c85f5011a4a447954123823e41a409182d320b2023449e82d120b6259402f905100b641740da879b0e7a038408780fb02da41541d28653036a1404387859682db048c02f905101c2047c834838720c205b428085071182419a0b6c12305a2416c4b2805f20a241740da82d320b2023449e810f0ca5048e091816d1f92) (q (ReplayFast.packedGroup 6 0x3e47e4825512ca01cc82f803d085201bc060870300164b0c453823a80e7012c83083bb0096418491c905d002200dc82b82bd12ca03e47e48059009641842509063094a41a478c876100d241943348f9680df00f421488be80d3012c830806f002200dc82b82bd12ca01a4831808f01f23f2402c805b0096418412a920520be00f4969406fa0ba06d40dc90510e5241a2034c04b00bf4914830405b802200dc82b82bd12ca03e47e4825500b6053c82e405b8096418400780fb02ba147c24c90688097003c07d804b0186016a025c00f01f6012c19c8901009600dc1d1404b806e415c02590650bea03e47e4801104aa0af411f92c30e061d443b9879500be25947c0842120ce003c07d806f000e22a420190550a02057482881b720d2127c3968f1d0cc61ba432f405f801e03ec02dc05b15ee01a4247849520c6017c8344069802200dc82b82bd12ca161a02fc04b20ca127c07c8fc900be105c474889b0999017e008803720ae0af407c8fc904aa25946be405b802200dc82b80f90179012e00881c9006f03e47e4801120ba017c832803720c2012c83582d7113a01a482f803d04be03e40398fc8806f017c832803705a64164070801112ca03e47e4805b0b32417c922906304d6047a02dd06b248a016a039c1810e160e843b387f680bf004401b805f20d6199c82e82d320b2016c07c8fc912ca47ec82f8c9f0e161d9c459405b83ea004407c8fc9006e0b4c82c82b901c2034c032800f20c618dc02d8c9f20be015c01a83bb20c2108c2f78df280bf00dc1699059011a417415c801101f23f2477b8ef500be41843a38bc3248a0f1c831849304d648c419c83e7069641440da92f880bf09ac02f806983ea015c2f488b72461017e135923101f23f2482f8417007a00dc24b82d320b2023415c8011030a415412f896501f23f24060843d20d205c4900403780ca03ec01b906525e2418c034805f20c101a601b906500ca03ec24e80e3005a2f0a02fc0f91f92017c211894a80bf252c1dc801112ca03e47e4805f0f2a1c346b9403780ca004416b80fb1e3e41ac01080e3006e012c8304011a0b60e2c07c8fc904b20264832905b00e603e47e4801120b20b0c961870320ba1234326401181760264832905b00d2019c008906b01f23f2407d8fc303aa433c250866320be418c01e8429096d02ee82d80110389026682d801120d609d407d801120d601a424e80bb20ae02640338fc320b207cc33a807306160a7407b874926760a2c3ce40f781f208dc7e440bb84de0b447974099802241ac33a8069093a13445be8ef51dee074407d80671f8641641638f1308b601cc0f98099061a05d482e846908e6418c82f84930c6e0edc223879f0f464ddc3ac87571e560a3c1c9866081330e7c07d825105e211640499053029a4172034c073002241ac77b8ef520c201a404c8675017603dc82b84cf09a207445be81d7181a116c24b80f91f920b3c82c817508d211cc831905f0c6e105c223934707f905d6167905920ba0e7c07c8fc9001e03ec77a898902fa09640ba41d787720ed4489906283a347c426740f7802201a483580fb00ca09bc1688d751ea63f0c76f8093012e416482990630c6e24241bb905c8177004483580990cea02ec82b826f1a5502ee008906b013219d4034906101f23f2407b906303a2417c20b9061002241ac03480990cea03dc83181d120be0ed405d81d683a3119c26740f7a0c2004404c849720d619d4034807301f23f241dc80f701de41540e883fd0f1a075c99d825106220c2c167829d20b207cc14541d7892e1b740f988bb20b1074607c8fc9084213442dc906681ef023c00880990596418424b906b0cea01a403980f91f92003c07d80bb1f021084268906711d216e48349055035a074416e833911910266034906100e603ec83280f720c6075c82c80951f863d4c82b806320a203e47e488c512f202620ebc0f720c6418407c8fc920ca107403480fb0482415c0eb8f52848301cc07c8fc928561e4c94b823784b20b0a07bd06500d203ec04b8f5320ae03dc83041d5859e25020e5c2cf1f4503de07c8fc90596096407c8fc901ee227a05dc0f9073901a607c8fc900d209641c54069890a418407c8fc900e601a483280f7083a1bdc2358ef71dea3e4482b80bb20c6128c834839520b21ce437340bb890a418403980f91f9201a4832841d01ee11ac37b8f9120ae00448358ef71dea10ec2538b85051901a60088073038a121407080db01aa41ac07d8675046e126c186906920c60a7403490571176416431b87b280d30ee403484030f1a1e4499d93f301761cd469787a6817710f449e80ba80d3142403441c584ea41aa034c06920a1060620e88be80e70044835827500e5048625484290faa12dc1db88bf0c8e1c0c3c2844680e72eb482b801120d601cc2fa9061248a048483286751e26481463c830a824301cc77b8ef502420b3c880412181ee00448358073175a415c2fa9061248a418c249808f059603e47e4905903e618dc08f905f077616642058ce905ce41a414e828b0afa1d648338f870f51047e31b84a9092600f421487d5076e0f6c22185d312f901ce5d69057002241ac08f86630cea0bd417e9065059617d483080f701f6250c1cf80f91f9201640399245094a418c834808f20ba1bac0dc8181281e4fcc3b983990cba) (ReplayFast.packedGroup 6 0xdde4e3836713ed0dce55b834b869627da1a6c883110d0d2e1b48a3e86931ad43578cde839f0d740e74347857a3bba196c63926b50b6e20d82da85ff06fc5bc41958ba606520bdc5d302f505f6344817c85d7168407c42e98c7636320b3c6d102cd01ce0c9807285cb13746cc42dd81ea1eda169c01b0ffd0b1e43e885682cf1abc0b342c5865a1e92161cbb717710b061af86b8857f185498e42bb8c764a62155c3bb078a13f2153cdcf1bc615e46ec42a3985251fa149c05324c106e60dc86eb1ead0236046889908421064209902e811b0234149842d084a40e2149d1b7086640aa046c08d23710a3e2a485ba82fb1a4434f869702f90a369848a4285171b8408f427d8c7a49ba136c2470a6d051e31f83e317e23efc34e85cf09fa3574988409989aa051c04c42638a9213e2130c64324dd09762bd870684af030c1f642478c8626220fac1f509ed09063548af0847f137c0618e96811b02348e7423d8e220e0211dc5d70eda07ca11bc2371d92195476742378c92193c76342359d9a3b4c3238ed080b3022402c930284671b2c1a84205985e50bc53c41fd80aa38c20fac5bb281216f20f9c319066501de371832700ee3e4a0ebc5e50c5d07562a486de810b0c7c04241d38f821dac34085d6839f0d844f440fb894603ea0e4c067197106d68178461205906c60d881b51745071e50383611465071600e802f027d06d610281b107a22e4a0d8d151040906be4d48a7d025627e20d5c389072635ba0d2c19f009a06720c2c053009e06820c0c11902fd01ce08c807282fb2f9c205417598763252001c00302db48240b686150c123ada0b6d20902da3b020b9c6850d1e47c20b6c5d3241231220b4c0370c2a2c2a0a8c0330531053e017801b0455052674792ef1d11048e1f284fc82430c7c6d5821f02ae00d207cc0f90d5e2a8a08fc6ab063e49941d583ad06a2014c79140fb877a3f0207cc6b30d621ad46728e7d1cd203de2c6893881cb15bc58a40c38062007c09e40c18aea39e205fce811cda3a8205ec1c324e902ee1b589fc81331a4c3508352811f1a9c452408d913210a481d40778d4a1b1c7d4926326c60d4c1d590e31916163a039c1bb02fd01c631e8643099d01be086921880db0f3c6c8406986320df414182a3031e0cca02fc4dd1b49016e1e785dc8097154c27c40378c2a1772009cafd0ade37d2008c03523da3a5a007d3792751003608080b08017190c62140098d3e1a441a84007900221e41c78393143d001624580ed08c215740b9873b0e6e01b438a8445000e0282001cdef1e1645347004001a0ba0b34000849320c6125c02f40018016414400280e5019e03e47e4805920ba06d4000905b021a41940069057068e41cc12e800320d5000600080f91f92003c12a800903ea415a007c00501ca03e47e4800b20a241740da800d20e6415a006c00103ea0014066824e8013001406680f91f92094412a824720ad000682e800d20ae0044000905f001e023482c81fd011e418c00280c9186d0006008800900020ce40059051036a001407280f91f92004c82d810d20ca10a4792807080270044045905300120ce40059051036a001407c8fc9001e03ec0098f0320aa0e940a493a70e62061c0e981b080270ce4005905120de03e47e4870304be01ba008c00b20a206d407c8fc906722eb497c905a800700443cd87b90e06000c2f1807120be10742cc90608023001408690650016414407280f91f92023400490590292433c91a905f0e12178a006c00b04660d3a005c013017e002c1288011039e1b34921400b8026415c07c8fc904b20014005810920aa043483280e501f23f2402c800d10124dc482e81ab11cd0046009905700224b0c05f8339038e4164788800a80272eb4005401180160e2c38180f91f920964006c0050016043483281cf01ca03e47e4892520ce1464830841d00ed002e0e7800b20c2146483380f91f920034219812320c900360e7800b20c2147c834851920ce03e47e4905b001a415c00280e502d21d043d5801120ca122c2d381508023073c00590610a3e41a428c906720b600140859055035a16a411a400ba0b6003482b82bd01f23f2412a81cf0a02004438192bb2586002c2fa823d00260ffa005c0110e06416c0069057057a073c28080f91f92108483385f50a2a002c8344011801e03ec0ad80f91f92416c006905704aa073c280800501ca0ce400890690a2a419c210807680230af407c8fc904aa001424a8011035a415478188b503020b940038be50ea1004600280e50bea0b72006d05b039e001407280c701f23f2400780fb02b61b341a5825f001a1c0c469400d801a418407c8fc920b6003c82e82bf039e140400280e500b24aec008906b084605b483393d520d2125421e9228802300140668f1e801b03ec007815b0696073c3668005019e3bdc77a8be72471002e24a92bb000a039407c8fc900b21004201841d001a3c0c0d7879a800b003c07d804b20c2002c00284a520d206dc828807302b900160058005118a4142002c07300d2419402d804b20c2004401b9057057a03e47e48255001e03ec0b1833901321c0c961823b047e001438f88f520c6048482f409980e601a4832804b20c203e47e48011006e415c12a806f126901ce82e800b009641840da81b90349002e034906500b6004401b9057057a))) (q (ReplayFast.packedGroup 6 0x48235cc0171aa51a7600b92f08d2f005c46d4011802e0042344c0171ab11a1600b8c668d03005c71642fb802e0bea33fc01719d511be00b846e8cd7005c5a84085802e0212334c0171895199e00b8c928cc3005c61f465f802e31da1c2c0170709197600b93128cb3005c78a4657802e3542329c01724a9193600b91f681c7005c0714035802e00d230cc01723d9180e851817a8be7091c0ca45e58b8e1af463045e3802e037c6b58d528bab190c91f45c18c7648fa2d6c9eb06be281a2d5cb130aca370a2d4c6e10b5d169e2d28a4c81cb158407244a389463d92145c6cb051516962b08a508aeb15846ed44a389461f2228fd1cb237e157488f44bb802e4dba1a3cb1d034506d631f848281b706ec0c981e681af0f7427b40c98eaa0d1a033c017026a2e3a031ca3300c329741b18a06804f045c0ae4025836a3f32011c5e51231005e00b882f00c63dbc7d54017802e018c28f80630dbe497c349921d002e13dc2f4861917ba178a00bc0271f56005c1d6892d0b56009a00bc063002e16a42d3401780c2019c03186d901ae1a9484e80db0192005c01285a50456074440384bb004e018c352909d0046005c0f1813f1b2a17043218575109e12b441345a580c642742d1c5e71231035e0318027195a1b62033c061004e008c00b8695066e35dc09f40618a0217cc03180670046005c7d58143104616947b680d70d8e203c2d185ad00c23e7c85e406180c61a9484e85b90c0601822d6c06300ce175436b88451f3e213c30290be8b4b018c013909d002e24640f1933913ae3e9c77040d780c61b643fc925f002e008c0a186a5213a036c06480251eda018406b85ad0b4a18a40e8822e8b57078c2d54623882e456a2f9c5f30a5a3ebc03145f38a5a009c0318023002e1b7c92f86930d2a17540f185f3066e04fc27b85e90c46178c3174623804e018c2968cad0dbd186642288590c9e213a2f9c0270a5a17540f1806324be1a4c7358023002e04f4131882b105e14c441145d5804e018c36f926309764a2440744bb804e0ec413a85d480c717cc0318d77004d036677081a280c720e442a84bb004e036418182d7109e208c7d9861b0a8219b43ed87eb0daa1ad40314603a1021b9a2f9c8030aca20ca1ecc3b507b1036606c88068b5715bc43140d781ae03242dc81e889770eac013406589760cda031c06500c63e82030c06700c23eec85d90b7082e3f5a2bac57500ca01848a48259202d0366128909d00ca018400b802501b22e7c65086e70bce178c31a40d984a2427406c80c9002e00942f985ab1b2917ce12885ac8bc7427400b80250b5a149c11545d5804e427406c80c9002e00946ca83b10b570ac42d5830c8b83427406c80c9002e1b9c158830d27f62fba2d6c017004a16b411345af8c7636522d6d09d002e00946508fb68b574fec115457580ca018412f85748b5342749f145a7a13a168c00b80251b3a08aa2d2c18d004d168e01380c900ca0c0c3158c508b0f04e427e4585827213fa249c49321cd15f63208918804f0194031834f004e207442a83631029009e7cc8026888b135c35e85c707aa30aa013c81d088a2054013862b1fa5009e013884f0c9e2112013c859102a11147ce8629107e48742228f9d0c52208c033806500c6009c00b8fab1ede15247cf83ef10560f547ea451f8a923eaa222c81d00ce019403185850afa147c2228587084616665bf90e08b0f019403180611f723ff228fc06700ca018c030851f06820cfc7ec842321a115f640e857d00ca0184471858710f60d9c5cf88b1044216922c3c21b182622c22c2c57d11ba24c41ad83611172086c442457d90461b6436288450bfe15f428f88148afb019c22291a907ee237a2bac2532009149e31e8d948a3f01940318341067e4362222c06500c611148ab451d8926439228ac5c70bf61752284c055284901a63df87c90eea1d7c3b780688a0f141c2848eb90c3237da284c60d0c0237c2283cb9917a217fc5eb42db85b6412459791d08a0b44341a190c68a07451c12c901089ab0ac493744bb8d4213e225cc3d302d10b6e85a82db207d12de8d5863722f912d66f68ebf1bfa3b3a251c75f054112862b39452893f0bbc78783b084d309a49c7449790e221cc3248876892b1b3429390790d321a840b743498d660d22051c48708c212d438c80a287cf47b427e416f87ce05ba249c4930a1214148d24493a34e141c8d944918922124c5738365161d124e1b0836d15e512465678adb06c62b420dfc5c3037e16ea247c6291f51122e5648489948a12161b489fc88d7132433d446798ea413a22fce251d61113e3958350873b14cc5404395873a0e5458144478aee15d46eb43a5a2fe18dc8df41b7874a489a0d6c1ad036e432a222c34321d10a7e973856f26d1044e4d6812b13f903ae8c19097053e464a01fc03f01d60a7c089418f837a0eb429141138226063c389443d821a1342201cca314b908d611b82348803137c270936e87ff140c28290e087fb11fc86e847a87b717fc2e38d78878b187c69643b9803235c21dbc9e7145d0ece2b28a3a874b33a483c43a381a621a21cec44f072b0e54588839315cd0e6e0738f588733480426e920709ed0e5e54189af025627fa1cac38d07122bd21bbc377147d0e2e52289cd06ce27f21c3c4c30cfd0a361468aa886fb2aac52281cd1359) (q (ReplayFast.packedGroup 6 0x1e761d583ad03b2194a3cdce111c0e158c71b47778d621dda0f8c32103e105160a283368f3331cc5fc4795843208243c9c66700ce0cda3c8ca3d0ace28da3c6cb070ade2c123c2c78506c6282c2b789948f0b1b446c5856f146d1df66118a08837312640dc477b866e053c445473f81ba0a546a3473d8e7e15bc39e47778d661ad466c477386c6290233cc63909860f8c1c3934109050be617c86788ee31a9c31c923f00851db61af8a148ed704e446784f909c219323b4ccd50b7d1d9e50c835f13f90c26184907b2056109c81c476582320e0a3b1c9b906c626d23b0c9b506be26ca3afc6670aee0cda3acc0dd11551d5e5e3855f177d1d561b18a3e8ea7393c2b38ea68ea315846c9474d97fe30023a5c3df1c41046e08d813e8e93013c02981a289cb13940bb474787c638823a2c6a70c7e48fa3a1c4df2495186e06780b08c130bdc99c45fd8bfa186c8aa45fd8bfa2af43048a5a8e83159c6e5473f973a15c456a473d8ada2b4a08bc0dd01960c32004c6910d3e0d4c08b815d01ba002239dc06f0b7d1ce697489ee8e6f0914071473595121cc684c904b21fa1fb489145cfa79a0922004c5cf04920022396c36d131d182e9a0867c82ef1b340bb41cd9352073455340b381660ada2fec5fd0c164d7410d90ad0c1218864fc83691481182e396860b0c42295a396c9bb0c122722395c3e31daa3692394c64d0b9a0212392c63924dd1c765d683aa836f17340db471b898e12fc0714615a4a6046a2fec5fd1562182452a45fd8c2a17f452b45758aea2a2a38cc56d14d51c0e3818a7c8e271b8c2d747038a662a3236ed25318a9185e019801f0455163e2c7834e857f1374295419d857e185c15f819d17251b260ec83ac8c3f032ca1e460f9b5e27da2f2c539138115de09d85768b5b15842b38d408b5718ec9a5459385ca164a2d3cd9709f1164e1f68b868b232a542998a84831b0fe40c6449588960d420e2c88d038a055c24a4577826600d22bac53314f514262b7856116610d662c7835888db15a42b38e0687cf296c8f383e688cb079418083b088c30c8410c845d870636c41e4c119027d0f1630c80d68143012c050804b078a379c2af8de0878b35dc031438995d215bc65443878c760e1a0fac4dd03e90ace2a18b8683eb3da42a181f4813f130c2e1404b80960acc031408b854e15dc2bd8dd080a304e41e4404b94ba16b40458a5507120f142d381391442027c29684f909fe0144025869908f2365204fca5b0d6a1b543f4877707ce0e4c04f8649272615646ef43e7802a297a1e4c70309f10f160318d77184d0e263078a5a868f15d46e340e581ca16aa0d5c347191e0d1c0d58d0e868f0f141c4861f196d005692e801480c31c54519401594ba05c4030801505674d74098427d80ae18620f8c3e70705070e370827c833b182c6f54061946605c40304131940e0d944dd40a181422c62045c08b1335049e0938b170abe2c52093c56b14a500560458014814315946f0408b8aca294200ac0151335021e0938123006901be06780df03cd005604380150b4e01bc1d6941d03264d82037d25d010e0eb404381e3182a154a025c4f909c20a3a01cc06f0761005692e8014804b00947e8845d08ca3f3a00ac0870b4e070c025819d002a1a4c27985910d261bc41e4872d08f9005604383ad033a169c04381c3009604c46bb81370d52175422d86e10dce061c5f993010dde1b2c364920d10be33cc2a984031bf6000c63290ff224a41348ea909b07ba11b43c4808b022a039c01c803523b602840f88014833b169c04381c31aee4ffc37086a90dce11e460a8dfa80971b8435486e7033a0acc27e804b08f21b240d081a303b22c74779925885671b8435486e7033a1384147847905650a3e1a381a0833b078c5be819d08f211dc27e910b2529070e37085a70d521b9c0e1864480a313e427f84e109be0fb42848051068d070e0e184cb0dc2169c35486e7051e04dc37786930d9248342a984031bf6000c8ef894d0cba476c15a909b08c2292a2c8c19f22161bc2147c1c30b4e0a3c37742b389fa179427f428f8d261b2402541c38b4e070c37086a92881070e2d380870dc21aa4373828f252a35ac0f181c31ef10a3e7ae85910b260bec99c41c385664ce2043c1c30b4e021c354826d051d070e36e81c28e1f36fc2b18de08bcb13742a941c3810e169c70b8b88810f296c2d3808714aa28840e183190402293c52b85e509b629420e1c1c30e1e1c4a38ac9eb06b6281a387c0870dbb169c369c5492439070e04385a70d521b8409c86e703863dfc5b0910b0da60a3e52985691495070e09c854904c613fc26f805707da11cc23c828f22160682043c5a70386244449d809b010d142628483ec83872e242d381390e1e1b7419b8b6103863bca389cc2d18691c3e5c486dd0b4e04e41189265066e015c3508695039213e4385c70b0a56154a386c05717dd1c2e2748d248e0704e408846dd8dba2e2237fc71b1c311bde35c865717be038a36ec5a70d521b8409c86e70dba164c08884f909fa16d40d1819d08f201446b292748dbb169c09c8ed70de11b4e09c84fd01363a5c1f28667066d1af626b85e48c2f185c2fe8b9487cf053c0bf40b781fe02da00bc01707cd125600b849482df005c0b74293802e0a4a200c01708010e8e00b83a2828f005c0a34121802e) (ReplayFast.packedGroup 6 0x99613282590a0618dc8b648998b720ec2223c89920090a9e5c885631719022e04582a7088e37a244dc2b11b2922667ff84112001224e18486ab0c5e08842f383ab26820eb4084830d01ba03840f48893259e497a44aca5b0c8e295a449c5b90dce222e68a806a91131a3c48c46238c4610a420e91588c47188c8b2487f9c82400a184c0e5043621fc2328cad0dbe1b6434a833704321f5c09f803107de102c44382db86120b6a443c5b9075922163228d94910710a420b90f290ff32b4a14487d873621ee43d8429086a424a43dd097085e424243cc69b123121de43b84350846425243bc855083a425a439d0430c6e4042438d0af214921a62dd87af094a23d2431c10d17d921663228d9b08f921568e6863723011bee38086f908221bea427c4f500a30f74028483f955a14d4549483589963cc4414c40109ee13e41ee813309751d6619b8829195a18bc11085e91b4a132c046840d01830384067923d1ee902fe06080be83e31d640f8469f8d3e0f32414c277271510fe5d3843f17811b063028bd68637135c360831b0a1120962b7856113450c6e2e483d5185615bc18d8996904715bc2b08b388fd710f495e83b0817f39c475a857b017d030673680c1017d165e252859683df0cdc02981ee8fb748f495e47d59dce0f32286c50d1bfd1f3631786d90d2a05cc3bd47c3906214e4412478585d23f04916806f26a5134e40983e30c7e233c985804f002e083c05880cf02023f04269477793da158c4f94773a69a130c17481bf26311d566a185611a711d463a88d808bc3130c2f0934c8e9b2b642b28bba8e17334c2b78af4898b4b5c05884c50b850ade04880c701a60c4415b414597ee051219dc7cd28aa39ea091c74b0c9901460918336806f208c01b833b00a2282c29f8a0680a30cec01b852d0fda014461e46838d0614e45318563150d1a0e525856314a10cee1b1833a8c2b18542b8856514c918564d185631339141e33c899286770cec28387e114921954520433b867600da2f1c82914b5141e01b883314650cee51e854114650b0e4d085391335012e3ff8336806f00dc0258bb71409012e01b804a8557155428541c38462026c1f0866a817b020c9cf938b28a1012e36882c3009501b66978d46801741b4237800a80970d944dc40378096285c036804b038602f401b85fd05561fa43e0878505660f3c4a887ea8387012c05e87c303850aae4b68a14838732642b58ae6817b012c01b80bd03861f8415586470a0d0aae68186551a15070e0258037187a02f47838a0b0ada158465d85a919ca195467640bd80961f540258c3d0bfa086c19d83cf017a0f9c0e1926b1429070e3f487c112a21a0a05ec5fd009630f40e18537006e34c404d813909ba1b443ca8835066e086401882ab1c0a1a5405e870a83870cec1e7821b0386284c8508d908a0f1924682404b80961d321c4c615027d044e0898a808097012c036c21b1879012e3aa85fd0d6a01b436a87e900961f044af83e680db012c61e806d06c61dcc32a8a4880db16a41b1856d1469012ea3c8c3d06c61ad401b85fd0eaa012c4258b3d00da0aca025c06d067500de01b85e3142d00de61e821b0bfa30f43bb86d50fce1ec43f487c10bc600dc36885510a0e084c0258a0b12be335c67c84d70ada499c65f8573269a1f6a025c04b0711141e3bb83e70a0e2cb4505404b809605ec6574781802a3732341ccfd0c8e33e22f1c3631d7a17f436a87e90f8217f461e85e3193a086c76d8c9a8bc71f043b9821b1db61d5219dc83f0b0d00de3bb85fd0daa1fa43e086d10676018c61e82310436178c1e780370ea9178e19d87770bfa1b543f487c1107e04e410d84fd079e319437f85e3142e254466b850707ee1bec1208cbf0ac6338a2f1ccf912a2340226dc0dd0bc50cee3f686d100c61ddc2fe86d50fce1fbc3c083630ee6290c51c85cb07ee17dc19d868309b628ea425c6d11b1519e62b289f28a0f33f467c864719f5048e3508122828f051c33c404b8da2012a0cec19d0a0d1dae04d876a908b130c635483f8136100217fc10b05fd1d2e2e6874a890f137c74b4443890e110a0d9c2651a3100160d980048e071c0c55f42cb859635f20a3c813028d20ee679815502bd20e651b853f146514ce511853314490fc68d49029082e46821e0c3c100aa0fc21e9c3d507a6298241bc6ab043e511a41ac4011d2e1e52419c53914711026355821915c907b606380d103da102202dc05b046120be54f855f155520ae0bf8382905314fc54048279362159455148238e9a285a40ec81d0ade26aa40ecb2b0aca38ea40acb3b0abe15945a1480fa48a03ec29548078a7214fc59185651c55200e79a87949003157c41a47ff8d423a5c09147f981361e541ee82308fef283c3fac56114151fb6507856513291fae577856519c51f6e664856719dd048e19185770246199a3e5d187109645d201fc03f232d1d361b18a428b5b1d343e5938d050616b23e5c7cb050634d42af8d368fab2c9c2b38ce08f9b515472147cba7ae391a3e2c4df09751f0e1b189950ad628423dec38d096d1ee636184f709fe137c2bb47b7954a15ac4d345098a1229ea3d9c30f0f3d0c4e15783128f57057c67984e109f10e761ce8a908e5718fc39547a98c923aea3d3c9a70ae229a23d1cab914260e3c51f47a190fe22223cfd0ef04f5))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4319811100ae31943a182110e560f84265875f0f5e05ae4c1816a8e8718cc201819d029e0f9c88c844b209a45d43d7825912e605743e541118222227c09d833504221f8c3a188bc8fc7492c349861906a2034c4aa475981ca00fc36f925f0d261a543ac812681cb0b2c01f86ab0aa6039410d821904120eac13a86d91f521a4c34786950d22029419b875f0dce191409384f5044a21e442c42259af611a41e640e5807e0b2c35587e30422089407284f50bd60f844c4926510be1d7a072c7e3007e0b2c2a980c1081a1fac0728fc7117f0b6c28648bd8ebe22ee4c1886081cb089410880c10bce177c1d5934111661d7c30c80e507991f8e01f8553059603043f5862f11621b6434a8337027608ac019840b05b6049a201c7e3080522d610883e10ebd22ce06380d3061922c602b84f517dd22be4e288658abe270a165d283007e0b2c11082130d5618bc0ea819d10c921e638f82da8bcb17944e742cb843e0834110803f04264a0c31782cb012e1c7c3af83bd113e154c43c8fa91f8e190c158923109962e7c16d88a397362e543278b9685970b2c1d5450d9862143244fc6df033a21fa43cc55324fe21e2165c03f04260884317821f041a0ac49a08bad210e21e436f819d10fe319444f84cb0f5e100c84d904d22ea475407382590595227e1ee8e730ebd21fe43f87e3117121fe00a8403011616548f148799232154a432c4d90dce0ac41d5483f895612c4537481d87ba39cc2bb47e3994620fa088c11109f51cbe80084131ffd17c66538dc11a461cbc49045ef8be217bc800472f9b8236e42bd8db68db73b942df46b58d6a4014216915a8d6b10cc2128ffe8c4726b44d389af132a267c35a8c908bab0b6c05045cb931e15bc4df43eba392470421a903085130eac382831a831b01541f7403f807e0a240c6938e851300fc9ae85cb075a175431186df007e1b6c1f586390ef60c84191831f0456028400f82890f5d1b6e01f83eb0ce60eaa1f5c5cb0baa188c36f83ea8c4700fc2a886d90d1e1a549ae93e30ef51756941803e85130a2436d923c8b970eac01f830305fa19c42e583eb0c4a497c34a877a8b97154431288790ef5165e26186730dce50c4843447590e63f9c233834319b5118e805900920023f6443f85ef1ce9111e223900688c3014c0fc86a305261734115416b926e24ac47c88a310ca05ac4974447a2ba10a48b743c99aaa0d0431b90cc84bf097c12982592031097e803825f22950dbe4589006867b0cf41a1833f21c90cf676e9152863719c46ca43098d36367212ac623088d00fe01f881c82172a3c54e857b158d03a663483ee81cb120c5a64075a2120eaa01fc3090da217f42a882c5007e01d444f8251073e0cc413482770412084c23082990f9501d69c7803f86121b4416285510bfa0e7c19888af01d2094444f90ff00ea319402b821b0412084c1f483ef08c2039401882990f5e04fc0c191870f9611d48619125175a00fc84d40758da20b142a8904d239200f445c8a5700ea293c5268a5b0d62172c964870909ae1fa43a787e3067a0dba074c3090da21544162870504aa229c074825504420a2c18486d1058a17f42a888af117204c2074c25506121b4416285510e0a229c12a8221044a0c2436882c50bfa15444578705073e0c6c1e485a11f3602e484d81312392413413f84290e3e477c8ed872f093a118c01884cf027e042c86180e922790f261848255044a0c6c36882c50bfa154445781312392413413f842923be132c3a5872e863722bc18486d10aa20b14932813f006222d212ac8af06121b442a882c50e0a165c12a801506360c2436882c50bfa154445788b886370fa46ca847310d1095618486d10aa20b14382825500ae0fa41f78f7d18d1095618486d1058a17f42a888af209a1c1435591c906360f241f3806d04fe10a48ba91df0e5e127430b8f7d03a206c40868255232d0f269328d1f07923e4a18dc3090da215442fe82c5115e472482687050baa0f9c13f842923be1cbc019801f04563df41e9831a8bab347c459459786121b4416285fd0aa222bc2cb80150d5622e402b83e907de00cc2ea822a917341348e4827f085235ec8ef48b78062007c09f459786121b442a882c50e0a1aac2cb8321116e015c1f78ae5006204fc93286ce916f0c2436885510bfa0b1445791c9209a0cdc029813f07ce00c413f84290e5e477a2cbc3090da222bc16285510bfa22cc68f805707ce0d24a3b904d239209fc21491df12e6165c6408ab891670c242fe88b3111a00c41f7888d006222bc18486d1058a154445ac40b04fe30c2459c6d1058a0f9c1a494770637284c53d831b151522be18488a5043622ba458d15d082e459a457c3090da218ca3e6c7cd075922b606680dd03d122a62658f310245229e2f58d9490ab21cc1d2841710a92296368862c8f9743fc8ba83430f9522861fc8f42913f20ec18f81ee913b0a947074893893a10f2184c3091047208c54147cd821207a406e830c8a072f9c919944287d70b14673430986124e3c4498fa90dbe1b643478695066e48c40299429027e00c420588870a062e7c3e683eb05b60a9a3e6cf9b0f99140e7d486df0db21a3c34a9429066e014c09f8119110e00c420592310d224e3c1c18f11075a07946ca82b1029e0c342f58e2101c2114c16d82a704cb0994439825b10fd) (ReplayFast.packedGroup 6 0x153409c82310386385c19b8d690d36365404581df0fe20a3a045c139066e1a6c6ca823100ae03641d8400980121b7c92f868f0b46002436f808b195a18ba13ed0f91e023f92004c08b007e002413e8d7705120f7c142866a8513002402b803f04fa01441f783bb1aee100c382828901160ee41f34051813604e402843b98f5e11cc6ca427d807e002413e876b058a1c14453427d87d20ee44a6813904fa13e2144c0090bd20a22004c03f011616141f582c5093a1794932821b025e35dc4548241001238844b045e587d6127401f8585058a022c6bb822101da19ac018821b11520904098449d87d6086c045863287d700fc6bb803f0b0a0b1404583eb093a178612083e6893b0fac01f8585058a022c3f5849d04fe0f9a1f5c03f0b0a022c452800e8513022c316424187d60904213842920990906822842f23bd022e14482410bc2022c184c6390c4a222436c408b851200fc12085e10b2e026c09c808b109e0cdc31583091d25178601f85510aa6178404d884e8bc3078c3b88bcb1a963a4a120c289007e090436f925f0c4a1a3c34a9395066e04e41f44241851200fc3b885e10272090427c45e1807e1dc414482c507d21c142d74289851200fc11885979aee1532144c03f05121b7c3b892830b2e35ec2f083030cf9178630b840a8b2f0a2401f8d770dbe08c416287051b2a18ec13f8960851300fc1188d77040a0a22279c71f26d60b6a120c69909be015c12083ec898b0c841c1873f03010ba657882e909861c7c37d44af94b6292c2578a52897b16e416d4475a1f610a48784463a03e1044811403f914200fa21fc057012e0ef43af42cba47a0eb20f8c83f155612b453340c983ba0ec2045c6d90dbe1a5427a833680ff157c52840419696159474d403f80824d74165807f01da010401f808b0192015c0f888b500ae3a4c5f784c508c507c627a88b116be0cda064c07f00ea010401f82cb0d56032427b86930d32137c92f93fb087e0674205847503e2028223ac8b905b617945868b9e887f4fec31840c98082022c165803f025a01fc41d86ab0a920324098c13114b903261da80c9075503961a187fd11060392064c0c9087e185c9fd86f90e021c9c2088720887f211422b82f51a6601d42a48845210e49bc33884b5139626d4062843f079217f419f84b680ff010401f808b0596499409983b500fe13d4231847526ba3a4a23ad3fb0bd20f8426c80210c99118e31d85e080ff0c7c020807f27f61a3c221c71d06a101fe165803f00fe01049ae803f0116152402082cb24ca0ed44228d1f0d56348430b91190c62102c22b80c905b60a9a064c59711310106165803f0082015c22180ed116a0b2c22180ed007e022c02080570192118c10488290ebe19141de861088c7015c06486ab1d262fbc11584f30c5e075430384d91b2a07e42398869002a1b3a221c041007e499409984430bd217ac1f0864d1b2a008426c4443807e0104932813305960a2c04580570192498c31684430412000c26c8d950c8a11cc1ee85c30b7648cc1404443807e0b2c045804100ae0324931862d24ca04cc18f8e931a42181c26c8d9508e606fc1ab40c989ea499419b80ed0d36199c4278d9507c21912020c03f01160b2c0968133076a010427b84df00fe03b4200864d019103b64c1885e819313dc26f869324be1a646ca807f019201d4205883b025a04ec1158607223203b4322802b264612f434086ef075a028414090af08ea118a064c5e70c6a1914052882880ff13dc3498699023d0106165808b007e04b409d854908861cac020821b00060eac26c8d9501922162020c72b007e010441d8443011604b42a482cb076a0e7c03a80ed042206d437e807f0d83225452c407f85b61c7c20680e1019e0c345cf89cb00fe17f43608ac880ff0e94439842900fe43ec1a191728dfb0a5414c80cd01ba038433f44b584ca285c1b28ac481db181c26c8d950c8a11f4064c71f01470b6c1f34041888600fc045812d0a920b2c1da839f06720a2c3958041043608440da871d117e103438f80e1019e0a541868b9f139626ec03f802510e617f45d3407f998221ec03f85fd085e10d421f91bc80ff0e94214919322e6460c03f80c8808315242d086ab0e861c7c23e8645131236549d284d90df21c042c486870dfa12d4020842701da349c0514743851622fa395c8870115110e01f808b0a9218b410d8632876b4d049ce411190b24e72072cfe31fbd022e072935d01ca00fc045855308061c1412082cb02224fec7494111876a00fc045855302210ed604580e50aa6100c144408b81ca4d7407282cb007e022c36f925f0c4a1a4c34786950c2e4e5419b813b24e5022e07282cb007e1aac22186d91f521a3c34a869124624e5419b813b09ea02e47df86e70c2e4464395840b05b61b6434793951f8e198c04542a794b209944dd408b881648ac22b808b076a0a9a395c673076248f43ee444381ca0b2c31286170816039416586250e5600fc45886d70d561d6400a859501161c1c3f186250e850ed61da9009004a40f42fa8dbc876b09648b4915f22e245ac8a283b501e6110a3acc62511621b5c35586fb0eb21f8e00e81f909e22fba3acc62511621d0e115813b02591cae33a83aa81cb00fc072875908061cac10d8835000618b443f904d07ce319483f472b81ca00fc3ac82cb073e)) (q (ReplayFast.packedGroup 6 0x1d201cc0750d360cdc3478699007200240359245075a110438b40758756002403a86cd063e00e4045811f05663df4110883681171b3418f81ef175a0d5203ac3ab007201d4004830305fa0bd407683ad03ba4424329858b03ea4fec0aa86ab15e23dbc749877b0d421a54190871704061144318819d096a06c41d289ca80eb00e40048f6f01b23df4109822100ea18d4303810907622e7c0ee83e702aa022c1f481b122c20a9c878408b8a861f841cc808b0f5d042644d80d9875603b406c8109066e1a543508db11e2200e40048f6922123dbc1d681dd02aa1c5c922849d1f3618cc25a873c8213002401c833708ca0bc419284bb0d2a1a841d681dd01c60554202871681b303641868053066a03b401c80090fc20eb4220810903ba19fc0878f9b10c6229c7b78633056622fc1a2813e821f3dbc31a86170ef602842a183990b26127415f40d981da09d4178803908ca086c1288053268244240048f6f073e0eb422081dd01c6162c0fa813f0062043c08c83ef2442341c78880a101b212f429440d98a021164001829701b2052c952887c8117150c15983bb0b2500e6045803902230eac34d868f175a0d42060c6e51115022e01c869b066e014c004908701160804165928f027d022e01c869b07564d0419b800901164d747af868f0dca1a64035842b086249142aa84f5090612fc08883aa811700e40458213044218d4231408b80723d7c34d833700a61a3c37186990012022c10d8209014201ac2158431248a155427a875f038a1bea01cc039001208043dd408b8f9a0eaa01cc0c1250600e400486cd063e0c1c01c80c104260834045864300121b3418f92650d561374099881d014e08743ed84aa8183002401c8d1f24ca022c060935d02d50306366831f0d56063c09181ef0182046a0c7c6ab09ba04cc0fc8461102608aa0b5c03900121aac10d816b0dba22320b5c039043618b400182090516002418f808b12d64cac2e883dd078e1bf459a88550a19048e18f877a82230bd417e818f0ca503062aa81b6807300e43dd40a9861a10f201cc08b001216bc01c816b037618cc054833703924312054c009248a16bc355813b0266048c05492391dfa083406040a987ba185c202811118f202a40e8411188f611f432181108377260c0dd885e82d700e4045800909ba1aac0528829109e145c864813305260cd45f34039811605ac45d804b02d622ec04585af02d604c409986330012137415f87db12e6056c180884f0072481a180c7db07524d0421e830d093631e215fc7af109e0b6a10ec1f908c21a5c35182930c860f2c23d41c5889a1faa0ddc6431ce505ae04585af00120294414884f219204cc10d8213041212ec31683ab05e20c040b589732432056c34e82bf0d2222020b5c2db098a0282045c00901160c7c366816b040207bc38e835482d7002404586cd063e347c93286ab02d62f9c0dd8ce90aaa046c0f7922683770c7c36686ab17ce137409981f91df905ae0458d1f24ca00240e281bb0996022c20f800924ca18cc10e86cd063e1aac26e813306a607e40ac84cd0e5208840b544cd8c66005426688ad03d209240848b9f1145133600486cd063e12ae1a88bad0751107e10d81bb0c5a107a0e2c13f0052071220fc1bb0996022c932821d04260a2c286408b811600241008b1a854f0d0c4da421d85b608743d7408b81160eac0dd821b05ee221214bd01120163fc40a690288117022c58d40a38aaa2244051408b875606ec8848633054e36c4788808b248a12d4457408b854e36c443081bb066e0c9414b808a854f06ec1d58009027604cc153822111661a2419a8633044222cc26e84cb0d5619341f0924b0a1e0b6c09842a7866a06ec1d5813b026618cc88484cb00121aac20f9245093a0a941068efd17ce0eec28b8081054d127618686172471107e0dd808b87561aac580808a852f233c326408b9d26022a0ddc00903761b141008297063e0c1e0f78352852f06ec00486c50db2189499a820107560bf43bd80ed0d420b2c30b82f505fa194c91c818e8377002435583ab06060bf418381bb24ca347c18f86cd052e15540f7877b036e046a0e2c6ab0aaa071214bc6cd063e1aac26e896b026607e4230822b01aa18e42ef84cd0ced06ee58d82cb07560c0c00484dd060e0bf407682f501c606ec19b8695031e13f40e4c0570391063e0c783ad0cb214aa0ddc3ab06060bf417a830701da038c0c791090012107c1d681bb0cb248845a6849d052e12ac10e93fb1b2a028433884b5033a26d43ab80d9068212da255d23900660eec3dc449d8a5208749fd80a10c620b6a23ac5651385107e1d586ab083d111e35a844682ab11040aa815a88c7181c26c44579a6222443824437886e155404040a38c6a028a21bc4dd0b0d10c6922850b00623112215cc470062115a212cab507aa2a0210ec4f504390c3607080cf0619107e58684ca87d7157482143b98f5e253c040c081048210dc2158431205d09fe13f90af083e21c2144cb450aca3a32142c28508c6105c21491a2850b466c80e841d2331036623a8fe68147132c1f485e0811718c426580a281030904040842d084a4122040d0350866471201fc03f209246c48c990fb010245ca01fc03f095612c45d2403f979212b45d04009914200fc004808b0b2e026c4278230811700fc6bb803f0012) (q (ReplayFast.packedGroup 6 0x25c1e18794838b4e543479334833708c4007417597ba4cd434a83370272054a0b6c03710d505ae2038175072630ec689415b9cca396c73040e581ca09520a2d029236210748d4411fa04e469c20e91ae820b18745da838d071e31fa05cc2d302bd01e606e811f0f3d010605c804107f21f5c08385c3042601043eb80cb001201e40b581c5028a09a413b821b020e033c9cf80c1020a0fe405c815b02da3dbc36c840d0d2a0cdc45b81fd0cfa001c0e185990a1a062c0cd81b3882246820c5c41b082a466a0b6c1c5028a1aac031800702da2bc40d9416d8c4605b4897908f0316446a0e2c32108b9056e169815a838728640ddca150223193c50e404180820c846d8821902221d9409f41b781ba047c0db411180820c841098110821f08f413d40418172002402080190052031c06880d503ce043c09f81bb0a923dbc2cf85bc83770104004882110320d8c42b41b78c5a1e7a0d9c03719a101060528213008105ae05c80090a9200dc0aac9af00cb15945504041808201940208009026604ec3e284f7025a086c1f683bd00d6055448c8bdd0c8905a68d69025083a46920aac037118505360a689ae825b0f7425d40418172002429685430a920104096821b079e213c03188c3069205a43d3404189ea02e42a485430082002405c86ab006e26bc03182e9029b15c4538413181d216fca1a87d481d335ec07441279dce16fa020c0b90a92002401b8c97008102e605c88011079043e0488093000e3cb440240b984261eec098810f001200dc05c8bdd168102e6004810f006e082410c875f01720cdc2438695266a2c8205cc219021e002427a814d271202e4058863b098e11ec0aa8126829b13d410482190ebe1864087800903d61aac0a691f902d6256458681b30aa64e5499a86910f3e35ec1e680e1169906ce01b8201033b2b340c7cac50caa2afa0b5c5570b06192c2c4818b0729053610482190ebe00240878037029a0bbc13b867c829b13d463583350062082400486ab02d6049c0a683c3078e01ac2878595081a0384127800715124234406877c82d713d4635815f04022c82087c10f02630c84088cdb1115604cc06e882a821f002410482190c321d7c0888277021e035c36f8130821f04443eb820904321d7c08382770012043c2438e49026300dc590410f806e13d4098861f000e043c0938a89233e109c8d741318a8a2d02088c20904321d7c0888209043218640048007031e060c362812709ee0f742ca8a89099604c2088c20904321d7c01880090222002410d82090432049c3af86190d5613d40ce868f0d22060c2a286e70c8a08940a6816b0c3610320cec4f5066a00241048219024e1d7c35581830a8a06742ab8be7029a25cc3918a89204e467c20b91a6833b0e542b2856b28e22c220c7d25f030700dc11a416b88fa0556922814c82a715342aa86c526690536003828482970cf4502413183e246ba08fc0dd01960c3a08dc4e90705044624380b9000e07ac0c18f2d134a15a44ce410f83d6001c8978d0d06fa193c0e68a408213409420b91a481d350c41e640a9a8161ccc13d40a5904a482a051c53d1059028632387a88137393c2b08e8a807351dc76d8aba804b2d3c2b28e9e8013228401280090d9a0c7c2214025807235dc01c8009004a1a6c19b8139007e3ed405086250442026a050c0090072009434d8337027200fc7da80a104264a0c31740a1801200e4012869b066e04e401f81350d1e1b9434c809b266a03a430b83ad033201ac985842a8137002401c80250d360cdc09c803f1f6a1a3c3728699075a07640aa819900d60eac407842b04ea02a4241403f8aaa115a012c0250a4e0884004803f004a3ed4641862e80db0bec1d5403f804a00e400486ab007e006401680c701aa02944c1809b03a218d405083ef086d00fe012829d0072061c01f8e17042618b444885550146181c036904d22ea02bc12c80ed9df6426a01fc039004a042464180ed007e0ec2084c20d043e1e4a01fc03903b205540ef80a1004a002435580330062007c01f887500160744070829a807f138c30386350d56132c0518139066e1a540ff8b9f007d03b60128c830d5647c426a80a2804b009401c8f9b0386380a012c025075501d625885b0804b00e40048109004a0c0c0768337026a03a403a8fb5021e14dc050410f8d562c3421b40ed807203b401283030c2e1e7406f86950d42053c084800902b601d47da855502a60aaa03ac31b004b042401c8009004a0cdc09a807501d202a4087862f1f69043e31a8437026101d6004839f0662094417882751f6a442444885550a4a000c8ba87cb230e13a4892814d23690096076810906460cd403a822b01521c34027814b08fa043c4dd811f1496294c0128741095e06cc52a410f81da042403a80a9066a1c34191822b009e11f434a8321021e0fd416b8009014639ac36c852d0bf2044408d87970f061f043ef85dd154a49b43a9414b8d2a0c8419a80ed021201d4054870d248a043a091c7810c92372208fca4d14960f5c52a411b83e210e2088c3d308da390c1e88e1c821f18bc36c85d480eb0c841928695001209d436c8074821300e409c82311c2e0cdc02b8051064a0c4c14740d981b2117a045c08b01b3302432493d2811738f422f40758d2a1a8405088910aaa0aac44981c90c5a090201cc0390222) (ReplayFast.packedGroup 6 0x18ec08f86d10012154407c84c3037e19dc07f80e524ca04bc1358c5881f305942fe833b02ce03e20b2c0f70b52026a07dc0b101f603fe182846a816302c407f846a81ef047c07b8cbd0c2903de07b816d19ea059432a89da82db17f40b641758da21c0c3ae86550b2103de08f817501ee380a0bac11f0d961b8410c8209063e1b44355818d02ea499409782330782140c13480150aa209fa0c6c11f063e09ac1194175802a201c2fe8b1b02ea1acc35882eb0ac238ba0bac1750a11060e2c783828147165439a409b823e0c7c051818d013608240c1802d805a025c2e8806b12d5060e932820902661b3418f86ab030610fc0358696830713740c1418d81361f0c10c82090136047c051852d0c3249942bb80d70d05060e29684f68147026c2f1809b014604740c0c64913b504765608ac70c8e2b2a051c11f27b2086404d8009030204740c180a30fc220f20c1c6d1023e026c18f82090d961b8429686ab0f2a05bc5f392c70b1a22420c0c11f0d961b84355838924c9047636885330eba15d414888cd03060e7208ac11d02ed026e04d811f022a17f465e814901f21ac43578ac0822b047c9ec811f0d961b8404d8cbd0bfa0c7c00486ab041208640c086190d4617140a481310fc22cd457d8b09022a20bc0c1c28323c906062fe802d0ba225ac43681810b8e04c20c0c86f0aca25720a4ca990aca269a098c5d70efe1fbc09886d48137047c052809b27b205ec0a440f98daa1fa43e08038813700242fe80f90eaa1d440c0809b12da2ac204dc7e90eb6026c16f82a1156506066018561181503e60ba86b1094203e42b08a7c82eb1b54a3b87e90f823b6c74885611ca905b60b288d70f35059638c8e0882631ac43598a8c82470024425856514760d8c507411f801200da08ac9dd0ad62642087c3830302037414a8380821313d40744105a052468421491b081fb038412740a181420ff423f80fd0ed103ee261848310360ff2053c0fb07e101e6053807881f703ec80e8423233103ee2178415203d03a645b818c81cb06fc0f385c2818b04ec34240b99dce35ec39d840c80a302e402881088173466480e8421233902861de91fb01f61cec7e04079880213f2028c42d0826407a020d12b074e4622002c6ab008201440028079272222ac35583210e260bcc06686e327f62d5408d8e17001200dc1f487d7021e18ac4ac826b1436170c2df852d0aa2144c30180e51be101e602080510d56001403c80a115e23d9c347869b00d61e5499a8337077a04e42a88772814300240288041000a086c10980790172028431581d5266a1a5419b86910d262f741048165018a1aec3ca40c587d204c42da83e901d24e94062867d04ce041438c856d14da1954539410b885e10d48cd4105944629dc5308a7f13b23d6c50540c587d22d3427980e1049e05d2050c037033901e6004804100a21aac00280371ede21ac03c863b15e23d9c261806b0aae1e54226939f1a2901e600480511ede010401b8f0719a1018e5788cd0800b001402080090436084c37186ab006e08d448c86450be62acc0508ab4800b010400280630f29001602881831ede086c01880090082057c0028213066e0a3c350869b062a1a5436c8263123217e41358645020a11c423c81b3081a3b9406f927503861414062880d0aba2a1c54c8a9f15361af453b400580a2060c7b7821b0062002402082510272059410980070aae246432281150dbe1b6403c86930d2249d4928810b000a07241dd8ee508fa06642df410b88e60892002c03124ea1914019829902be00b40c3816d077a11e40cf85b5094e038c15c80050b4a048a002cd07023e1264085800500b221da0b6c2db14b205b452b4115801201440c18f6f02ca0cd400385570d5604547728be71af61b5c2dd41158d5601040288183066a00247b781650436084c09c80070aae2464322827500660a6413582d5022a00c40af81c3018a066c92f833d0d261a44356832f079a11cc2e185bb032615cc28286ed0ff6156c3e08a9914a2512c54d419b84d6031410d8f6f02ca155c09c86d7081207642d9880d02160f241a1863721b50456016844d1f0611a432b86d70b8500168108fdb1fd2408c7e5811500090416082834d0f4205ac22281aa82eb37142f8416d8caa297a0b2c7d707f247e43b4406390a6216c327884880b7398c2b08e9e80a3010402882130a6d014602080091006084c0048041039a05d4021806300a200dc435802d00660a640b683bd077e016c71a81ef03fa17fc25b8eb280b704e427c884f066e509c18a816503f2016c2ff81f482db002401b8231043605b4031886b1c6a07bc1ea81fd0bfe46820b6c15317b901460e68009008218ac01b816d0336014400741fd8ace3ab20cdc1cd0082002401b862b033507be72f8e590caa399a0b6c041039a084c004803702da189c31585f903de0fa409c8337284e0c540b2805b03f33b0c75c86551d7d016e0fc805b06f21efa0fccae31ac107d671485691d5907be01b82311c1505b6004862b02d9073602081cd03de0104118808a83df014404541238246372a0adc15b1cae39720ecc2850a1905260a485611c9a394c3278e4e83a31a4c34883cc839b073403586ab0436084ca2041b38d421a7a0c1c0090305062e0d9818b2332109c8d141b3a35206cc8d841cd877a01041188e028393)))) (q (q (ReplayFast.packedGroup 6 0x15b44df421f8da20b142b684b9149907b6578838705de13620b3c13b0d5604c42fe81b309b247c4090c13b001232f410f403d8276002409d8003007a190c0ec8121197a090201ec03d0276000c04a82b7066207b201ec13b01d61abc18f80030d5604c42fe803d197a04840b386cd1b2a091c26c810f1b69059e368852f28ee4f4a090c13b01d61abc00185fd048a076201ec13b01d61abc1069265026217f411e803d116e04840f586d10a5e153ca3b828d227900f622d81eb0da208349328053063e1aac2fe84e70ebe059c1ee852d28ee0a347b091330366154c7fb85010d9a00f45f38f83226e44e420b83fb0f0e0f62122c88f0319090e00182418ae2073211ec13b043f000c10f413b827608f417b8233250602ec0b880b58c9e02d211ec3ab027508ce4e4836b13f105de3278c40827705dc368853b026218f417c40ab815604ea112c63d041a0acc937843f00d5087e0e6857103b1085618f802901a20a1a103cbad0cf507be6c1836d17610636a3b856d14fd028610680a124c9002e097800a8263174c36881310c6105960158019045904c60988165031a4a0c31e86d10ba607bc00186d110ce000c31086b10da22e2431e82070e7214fc25c4207842a081c001811f0a8649bc32e806a82cb320c0018165043e05aa0b2c16500061b44354818d0b820892118c0350457197c0ab8daa844b310431086550325087e2b38738831b1b442e9862c82cb1b44001818d10cd04c664180030c42171c3688b8902ca17f4098421d96120da4570421b8652090c1a84219815a4a1a109c00903e3048c1048d7703e108269ae80f883ff307450741f183e21d9c32381fe8407513c62f41ff8eda31b20fec68f17d507e63f289d683eb15bc60d412382461fb41af850683e34fd44fd41ef89864c5c2d540138e9a15ac00941e783ce157c2b28b3e83cf3a042b58b3680d301a47b241d9946a0db44de41d182ca2e220e6c72d133107263c6836d0e79070e2b887ce837f270c0dec563137906e632789f8836f13e42d3825709ed00962e380248367000c9c741ab8062139206bc4df01ad067616681b883372be497f40b7816e3e5433e417782ee18820ccc64703274b7c4fd41778912191c0bb8a42831b15a40b5417786d212140bac64713f505b61938359070505ae6d489f482cb14e4419836913e1054670d8e131c2904ee00d8137051d0456371832726aa0454348896a826706f41a7412d8652092208fcf6905ca13742a180c302ee04f208ac3271dbe1ccc0c1410f9baa0d4205dc0bb1399042660f8567183503ee71189f481f31d841b2836b13c903de0b581ab07ee1e82076c36d1486192452240eb8da201340018ccd149102e64e3836d147d02c67c187d281471aac79040a1916e0482026c1710099021e5de8079976e2d5a026c0090099016e076904c809b000c5de804d06da50e2026c0030ec5009635f82390c02259c91b4021a5c6271200acba70ae22b6a009c55f15ad00365078361147500162a492628007001407c8002800b001492e80038426000c009821b001a028c0ca8ab68027084c00183210412043c6d880038006028c0068013000a08d4007863b063e365404393ac8027084c05185a900060034004821b0026016c2b08e950c8e3a6a009cd3b1cb200546c3400381461fe4001807904260034051821b0432004c31d80fa800701e40018005063e084c0068009004a1b3422780a104d6013404b8021131a243449187bd1309013600280a1048a028c18f804d10ba1c6a050ccab0009009601282190412000c1098079014618ec00480b9098602c40508482817300342a9885702cd021e133826b070d01e6001800d0469009607b8003800616a405140038426000a00acc051ca2398c72f82df0bf6128a001c171000600343f08b408007000c0068b408007003441182090146042400680090d560054001862d148e045408f8087026615dc0b3802500f204b491f815101720b7c09d82db271209cc8c7918d082203aa09dc5b308d20744378408788021ffc043411f818e034c3eb87b2822b032c3eb81b6810f121c0b092ad010d04263a280a281cb09a41a840a381ca001405180f98d8e0c7ca35835081ef499400240e98abe28ea072c2130dc21aac051821b26865102051c00d1185026e9c08e5080f32b742b28c10801b084c006403f83e212ba006c21b001900b61f08576801b047c2fe831f013603dc03c803f001a00ac016400d997a1b3431d831f0d56499409d8133009a47e400684bb07ba12040728f84809b49940998cbd0d9a0c7c25d83dd18d6028c305403f8136047c2fe80f700f20134447803e809b1b3431d831f009a49946ca813501fe487c072c4d9014709ac1a8404d8c7600240269265021222dc3c2403f80f2026c07b863b0bfa1b4405181531b2a00fc13b8fc4814701e404d80f70c76047c0a9804da4ca22dc07481152616013409f4079813603dc31d811f001203e465e80790a5a328c261809f037e03fc0f34079813603dc08f80f9197a18ec00480a3098603fc072807902760424058884480f3047c65e809b098618ec2d48009014201e2051c09b01ee047c07c83390da209442a9816502da024c00c80290122031c068921f02ba028a0b6d2650412059e09d83c50aed059631d931481f3026c07b80f90b5205d207cc09b01ee) (q (ReplayFast.packedGroup 6 0x8d20a7c0d9002a0b94031c00f023a1b3418f85d309290056005811d009a1aac00780390ba6005465e80950d1e018c11a4015829e05440058039023a013418f800f002a0834013868f0a4e08d200ac00b00720474026831f0d56003c2e9823500a6185c9c5844b22320d443478af1002a2b143188b9f05ce114c1324151a4ca04720a7c009023904fea3183aa823b003c005853b0072036408acd7702a9043e1938edf1e52060a06cc1150017002c06880290d8e036418f810f1ede0a1a087c10f00520064932813f00123cd2087c2010d8e085206cc5d3001e05940054067937e15b44de400b80161b1c92f85491ede003c2e9806702a2025405280d903c6352c11440d981d2158403b406780161b1c92f85491ede003c2e985cb012a0364033822881b303a42b089be812b0c7c0a79265041a009a03bc9ef06ce28da033c6c724be152436c86a500ee1b2499c92ff033609e405781b107d21be2005c6c70d4a019c04a831f24ca014c10680d9023a3ea49c8925f0a9a043c0508e03001619d443a411d81b20254033820d24ca014c00780090f76380c3c8800b09522d74417861305c219b43ec87c11eca4f4a06cc00f012a019c932820d0329025604a8067001e05bc0b8928301b2003c0b78aab0372498c2a28077001e174c055811d1c2a192470d411d8d921b1c3528643015e166c08e822c83732cd43248814812b0254033855f001e4a0c074c0e913850256363809524bd03a64f983671475025604a80e8831b26f44f68367146903a62af81711545025604a855f031a03a44f94095a8de20bc03380950a8a003c03b86e90abe1654055928127ca0984383864912d1056e0ad898e832b0c7c3638201004d063e4e88b63140103a61b380e882bb1654383414f863e053c0acc35112aa0d4c06e815c80cf019c0b88aa7155e1954554406782b2003c0c786c724be153418f86c70d4a174c0ca92650c2e4e3c09a80672232112c0fd83550a361b8c2d68686832b174c3bd418f831e05620c9c6491551063e65e8094831b003c432418183021e441b3820283032d6c0b74159801e05640b7818101d20d9c3d6418182b2003c432816f938a28f41b389f482b726641b38992804f0d4c1a88949004d0566004800f0ba608a20a8c00f0ba605363178fa8826708041d686c903be03fa096c3ab075a1b1c456923d08aa0d4c096834e824b05641a741218d8e0474124808b8266022a08ec02f065205ba07fc3ab01160c347a9400f8072003c42b86c70dde0472056c56f02b500461958124801f04840088039001e35dc052408b96d23a0a007c00f00b74d440b8808a802304840088005007202b4641805a815b000c0b3405b9aee05340b880ad0606130c31d80ff0192016c1fe80e11f8200c40c040ad82e208d200bc73718a100460b880ad26a2004459a88150c92079a008c0ad02a21b1c10d92630d5209b400884e109de13c400b4011824202b40a88d5d07561b2410086c704363ea41378011004e0d3a008cb69002102b609080390319005e00b80ad051d06369ae8234830305742cf8f7126b2038a0b7cf4506a5059e6bb811e826f51bc9b6412182424974090811da6a2047409b86490c9e2aea09bcac30caa2af204cc0990a2904860b880390006063c62040d781ae19a41f2813709fd045601c80fb8de62ab204cc7c70f1613b202dc2bb01c500f67ae8f728073016c0048039014a016c6bb803c8073016c01e80391aee047c1618565150e14e45284039813217f444b87e90f821abc01c409982e200f402d8d77104d00f602d800902e200f4447803d040600f42fe8c09112e1fa43e081d30bba13ac53b855f14f100f60b8803c812b157c03fc56b134500f604a80fb007a14b42fe807f194636840948aa9022a172411d8a2880ff150403f4095812a02644f9855f13e902661b588ae812b059c04a805b26ba51b40dc8c70812b17f444b87e70f621fa43e086af0da202540908edb1512026454641679546157c557401380260dac570405b82de016c0b38003076607320b7c05b02ce000c1b684750399059e02d8003197a30e41b6813b937e15844e141318ad62712058c6d10f9e15bc08f873880b702c4368805b07661f3a058c3690da2016c33c87ce80b7016c39c80b127c1016e09880b100b61b447b482b302520f3c51d813b0ac6219a09dc03d032606544f48a1f0632176a098c6d103a202c42fe813114721fa492041318f8217f476d862082431f040e993af0bb902c6058873906d24e0a058c03d06d2274c02d85fd0da202c43f082b318820f3c0c9895113e61ddc3df819523de1dd41db837b0ab2406a058c6d103a20da44f886b30bfa51dc0c940958f82074c2ee8129079e43246d0405b82d603a40b583690f5900f609d800900b6025401e813b000602c4368813b009a016c00185fd0262499402980c72582136442d86af0d560764090818d214606042f140b18c863d9c15b405b8276000c09885fd0ba6059c0b786430162016c6ca849f09b102c6106926500a60c7c36680a10d561e4c00591f909b22b94058405b826204ec0d985fd02ce1b4416285510d5600f40b781ed01d60a7410f8187015e03b402d421f82ce02920b7c13b0012059c09d820d24ca014c18f80030d5604c42fe80eb03b21abc0d984d9043e05bc2e285d70efe1fbc44b883906da) (ReplayFast.packedGroup 6 0xd443728f29175a112c03588751969004600b80130d9a0004001800b006a002400a925f004e149c00986cd00020c7c1aa85110022000c35586170525009e0008017006a149c000800328bd005e00780130d9a0004001800b128e0052009c001063e000c00b9265025e056436586c7004e003c0218012804f00e40008017001e004c335801301d6000c18f9265025e05643638cbd004e0764076856d03de2ecc3238bae807300040018017063e499409781590d8e1b2c0078013008600040018017063e499409781590d8e1b2c11a4027800618cc3a54017800200fc0018009002e072400b803f00720a7a00bc0010012005c01f80350072000c01381d90012090a013c00304220c7c013868f009a1c9411a403f8002005c01a82110c7e0c7c00181fd004d00e600b80010d8e0c7c00192650422009a01ad2650001005e000800f0027000c0058013002b02e455b401380061b1c04a400f801200060078017000200e4353864100263dbc29d8015041e1c741118011011600d42f683bd17c100567b7803e8027000400b80151f5214ec0b89283002500560008017002a14ec01fd2830c65005600080390c821a9c00780171a9a005491f803f013a0e2c327818e807f1a9c32089892672078c36482af1ef100560078005002e0054074815a802b1c7400a4039801e005c000800b06ee00e40b88fa924c61a947b78ab90c5e2a2c31e8d4b0b6a3c3c373825d1531003e0078017014200049c7820f00da14ec941805b0446017c2aa8891035600d43a584cb007e0ee45a991de801f005c03681710142003c021863280db016c10080170302016c00080a1041e0804931806d1c05016e050805b00ee005c0008e030a5e152c11192810e0a357a03bc0a1001e016c00081710086100c2a98a890b2a01dc265803f23b901de10780d680b700040b880a10c82003c00b9263021e1534055928115120574937400f802e003c02d816e801f0004941800e802708d405d80b50465003e0078001041e01dc0008017001e190400980af024a04fc1d6408b8b9a08c2009c077002600040078017016218cc2aa874b0356022a058d263041e01b6111871d024a004401a868907be01b44408519069d01b6226806c815f3ca412480cd05da02ca045c20f044600d203bc0130002003c32080170d4e1534102938f18c5004e000800f002e004c100805f8c8218cc1078bf1044600d40ab801107460922009c01700be004c5a0405f875a005c45681208073183c55b40178002005c9a8800b042e00e41b940178002005c02f860900ee3dbc2458077002e3dbc00080c900be182404586a70c8202ba02fc01700ee00e4058805f007201dc00b8f6f10ce3dbc0e1405f819200e403b80171ede017c3e7856f1505032603b80171ede00e4005837280231b34008407780ee085c00040afa47e05da045c621157d01de00b800b00720dcc0028a7b1c22005c005803906e61b1c36c8005000201dc057826b0116275a03bc0390016005c1b980050a1100e66418000802f000410b80a08003000400b86d10072219c2b181348073000400b800b06961d1401c80010016005c1a586d10086000400b84890002005c0cc86208073005c00086d10f9e159409a4017807235dc30a80391aee005c052863f07c608fc98583b509a5005e01c8d7700160522000c03901fe005c000853b0da601dc064856d0319032607f8745019103fe00b80c9000214ec0c78d4d0716193c04e40e98ade01da04ec9c914820d9c4fc4017807235dc0b8801710460eb401c80c9013a03a431c86a709661b9a074c1e509860f8c0da8e1f09a5027611a8017807205c46bb80170072001490b4017807203246a68001002e0ec47b78117061a167c7b880fe802f35347b781dd03ca03fa000c09d00721f8406480e90c4e027401c848f002e010c08f85ab000103a6064848f0239017e2a1805e8003219c4f087cf02820e5c000409d8192123c04e87a4816f1c7c6bd8c6508f5027606480170072001409686270c72051c0748a931712278455f886707ee05c402187cf016e027478493fa825b04b401c80c9000a1d14461412d8072001408ec017046e3102064c0c9001629ec2b08a988193002c01c8005156d005e01c812d0606032408e8627065a13042648016825b04740b8848f0469047601c8d77007204740058508823b002c00282888003027499e8000807304cc01c811d1b6627d208ec039026605440b5403982e204cc096811d029a00e40218013026504b6099812d0176047608e814f0072010c0a8821d026505469ae814f825a20ba099c03902662ab2096c171025a064c557414d8016183a09aca3b06d227ca099c0390de504b60b8946128b104762af800b153103a60be8c650bd901de03b89be807300e408e816f0abe03a208ec48f0141036600d80310455028600594671549018e00593511a9a0dda02dc56b02b500e601c8d4d1c1900e61d680630142016c36480390d4a077c1d5830d1ea64d8c34d84491c05028603180390265018e01c812c80b7053401cd2630072151402d40399f520eac137801581160eb2007c7b7001700e40058857023a0c7c005804d001e00e42e980150d9a0284932813500c618c410682350c7a173c1a840a1801e047400a831f0ba60364050877a81b3047406c80150016013401c814f044a))) (q (ReplayFast.packedGroup 6 0x16fc88180030d22082c0ea8fc700c6026c046840b00624bec14782b100720224901408d9aee0004046409b819e0384048830f0afa0fca048d39527c60fa2030c0811aee1b7c00081d51f8e16d4252809b00060244003801700c1026e06780e1220a19dc18840819aee017e040805e81234e7c021407381221b6434a820b1f8e00046bb809b283e0e0c1c081790e22167c2df86b903c201cc1678db118a22dc204dcd770122082c20680011f8e001c00b8097838e26ec51980030e29005e0a280172346108c811409183aa4e7c04893012716000c0214095942a0d6c5204091a73e0fe40d1408d800e062a03ec07d143101264fe80258c7600044f2802500be073c4d98889266900960128049011a0eac17e83030451012602489fe804b000401281f113fd009626180010c761a947b789f1004a27dc3128c8c804b27944fc8091060626cc01283f713d5024631d867a811b189436c86df0d221b143a3854c80f74e0c4f740498002082402f40398066007c1174037812248c401b812f008e26d404b833c806f48c40248037012200ac01c902500f6023201cd231009200dc048802b22a600e48c58095175626e201cc091246200e4220808c807301e40488049006e00ac19892312682422c1cd87090e9e00e419e837080730124015908b18fa3cfc01c8efb1cd60a742918aec812b03c415e844117e643940d391168123025404840979cd6057a04ac095246201ec0a54095a462025412f92f3175502569d98091806e48c4024800722a609648124039809212444358f3e806f351c6d89221023200e40e582a501960c2c01b817e807336c402986e3246236ec02480392316452c19f82c901222d9c5b98bab07224bcc2208a752032437c47880f301ce46442079088812300e48c5923122960cfc6d8825f25e62eac50240399b620dd49188039012a025c048825f04a6040c03d8107224e0cf48b788d911aa123416e4097a4620254190915305c6046c87240959b620e845d591530882094c046c33d136900e66d8808d04a6024401c8baa81230c849188b6702360cf2046cdb100a6488491891530742011c0469231067a2d9c960825e811b07047358aec80934874024408b8c9e19245e9407188ee01c476240898c4e3efa043c5b9010e25cc26581a104da49d2043c153266a1a4c27e4077800228344e0807706c2002451c408581de240a02eca8d0c9e2a42014c16900ba00a2040c003008d00d601a851c80fb27f41ad8a4480ef27041ae89f080bb10cc21091a2808b007c019804500ee01f4125806b0cca017433186e10dc6007c01880330876491423787210df21bec20a929d09b2162433a80890dea4b642ab85f50f4206741d792010e0d01f6019824b003e011403b80310066199404290870e4e491423780810e421be437d825b0bea104c086849b09a2136438286330a8e057c03e8a14810b007c02286650dea094c03580818cca1b8421d87210bea2f6203bc6e100ee32cc65b8655196101de371801f008a00cc125866500ee1b8404280811bf1021637180770dc208e45cd80818726155a03bcc7b16ee08e46944045808a4b040678107018101b60008a0706ba26ea031ca3300b7000438a404b8272012a027c00118310126026868c808f000404340438346067c08c8046806f016c02180370c76130c10c8771007d00de0218771007e014c02781a3007e014c0248057003e00dc2db85b509fe018c0368d33011a038491c406da74a05ec1a34063807e015c02980370b6a13fc2db804f16fa012400f8043058a162c91c808d00da1c3a02fc00124d100de01f804f00a62df402b801f00be010c39993a51a6603840c2837f00c614b40bd807709fa0b94349816d006e00f203bc09b00db000401b40638dc616ec33789591b2a07f434592390a42060c934405f808607dc02d93a50dc64fec01f801f00ae0124029804f0e9249dc2dc8b7d00be36c45c4405f81022f0c13f405b8a6e4e92021c043279e4e92021c1f7007e012402182290c5602a2013c027082a10bc7fa4043807e014c6d893a4807f07dc1178003223100f65de800324d100e606d9220806b0ffc249402d820a042c8118427203900ae5b28b7a8053407c20c9022804f44c42118ff280331b8c370806b0876155c07b8720802f10d420d901e802b000c05e4013950214c45484011881a102c067891a801f297c56083f71529002e08987b50c9e06ba000c001012e01ac005831f0006000406a80d301a2031c0148f2f06ad002e0078001058e018c005809d0716191c426400b8002002c24782c6801f00240008019001e002c015808f044d003e0008171001e00440b38f5d01490046000800b0052006400980110285004e0b8800b091e000462b8011112215549e380d1018e024404981e90312125a008c8130d85003e000800b091e094419c803d0032031c90f80d301aa03447a680910126154c2ce84030e623dec418400b8002002c4214001801e0004001822100264994008831f0d9a1b8c227800901ca00546a682110dc203643b8888d005a03142a181eb0c9634341a886e10dca081c6d585571a8a1bac383401586161a1c37a80150742155a00ac6e10dc61e645fa864f1b4d0046000800f0026347c108808b0109003e00986cd00020c7c001800b00220cdc029800f002a251c10080d9111a) (q (ReplayFast.packedGroup 6 0x48747358d7709ee198c36083310282012c4ef801104e201cc1fb801c80e742cc1a1909e80a3003c85e401f8cc61b04017925f0d261b7c90e8e6b24c6193c3238051081635ec20680550062007c06f844702c60d0c13e8f8f09f60cba028c6c100ea01cc19f805080eb09ac5ed407386de1cbc216842122b10156205840d006603f2017d25f0d2600bc02186df00aa189431583cf00de011c2fc926300e601bc931835d142901ce5b780731799015636f805503ae00bc92f868f24de04da02ac3cf005e01bc02386df0bf2487473592630c5201d402a855f1d0d01562ee87c90ede1f1c3c787bf23de211c19981f3062e1b044728cd91a0a340c258831d0af2194447f82dd00a901d66788ea500e70c5c6ad40558a6a01d2017c06f0662497c34786931aee01cc0178261011e06da017d25f0d2601cc13184f700aa35dc03783310dbe04f40178d6c80e735dc03b8d7700e501de2b78561166501ce59485651c71011e094925f0d2601cc0238bdd0252497c34984f91aee1a5419b921d0015011e023807724be1a5409483370d2613e4012835d137d011e03d80471aee139c03b925f0d2a04a419b921d06ba012c5ee800a80f7497c34a8129066e009203cc35d139901de931808100f2374c040807b24c601da040c07b1aee04da03dc129189901e692f81290d2613e4931925f0d2a04a419b8c1b0ade01e203bc07715d501e692f8695066e498c56f8d77021101de92f869502520cdc93181f524c604ac505404da4ba0132039c4f9026d01c61ad801a80c328b40308a310caa28aa030ca2700e601c451486d300c101ce2b08a2280e3157c513406d8bfe0122030ca2f0002280c1af836500b70094001804a8093012452d805b14660024012935d00d9016e02d804914b60e7c001806500c1019e00180248097012c4e8813b00e21b4c457404b939619544e4402d827600b40df880b009501860df802d017a00244dc86ab0b822bc49d889d1136e0e342ab402d8b96002403089cf131e019c016856b138a18bc0ea4067801226e44c78201138249744e88067026101c601389ce805b270c0de802d0e8a2742016c8af005a022c4e6406f80120092033c6e9131e14041cf85710b9626f42a484c30b76027c037828080cb00040e3406380024ff2030c00100f100f6000803c80bf0004926405d8002503202cc0010545012633186c0808f139c09b404389ee04da012c0430009005e3688016800b27e400289fd0c9e2802002c025181e00944f689eb140215a44fa802d13ee009c4fc89ff0d6e171c1ed85ff0a9208043df89f10ef20fdc0028bdd0bee279411c89b28087009c02189fe804f1b44013404393f205d44fe8049268627b403d80170ad21b4c4fa4027804e017a016c043002a0024313802d002d010e00a8627008e00b631280148057017c0048016804300540158001155a00849f7800313e900ae00d802b002a00049fe8aa706ba27147e38aaf26ba193c555402b805600544fa402b8036005400189c506c2002451e40278002084a00dc0010036000450b80011f8e287432a8a148037017c1098a1a802b0054013801b135e07540524027802a009c0ea9217004e07547e385ab0159009e00d8064803b017454a401b802a00040914015800235dc04b85a1030e35dc02f820b0db2005403986df0b7216cc206801b0572000406e8161019a1f5c00e868f03aa3f1c3528027066200ac302807d0986428c6cf89d68057000404a4027819a1f5c00080dd02c2017c3528057004e29044fc8a1506c2000c4e440278f120ae40c385a10c0a18342ff802b00860fdc0169135207a43dc0d4865b004d015e03b800313e1010e500800313a100b630682b90b0215fc0138ff5120603d480a82d10bdd009e02c8085004e1fcc83e402b90a220440518840803b1e2402f8fc7000200b4021836106b600ac001807713a22724404801c80871e2440b8a1d141a007450a402d8f12292451c881f003a2902015c78913e228044fc8811003b0fdc23391d7226e06b42bf8084803700546bb805f0dbe01cc36c86950b6616e40fe801b012600ac06586f70232007493a402b800200546bb805f00e61b7c2dc86d903fa006c0498fc704160754347840d0d2a16cc0718179005a068c8fc802b0d82136c2398007014d00ae02f8fc7000219cc048879f21de2e7c4dd802b014d00b69cf819708ee0cdc267867300c1006e0cf81a5020201c200bc00101f227fc1608a1a802b35dc00a80170982038406a80df0cc2033c000805f03aa006c188824d173e019a00ec381055a34ca00dc0170936017c000806b0dbe16e40ea86a5002a130406780e100061e7c0fc830e802b005c067939f243e1f4404182d9002a006c5be805f0d4a1b7c0ea80870085005e06780e10002020436c868f0d2a005c1c089190e2200b490f8083003a314401cc2a9052900b604086d90d2a005c1c0889d005a000404086d91aee038434a801707021c4410580cf18a22e7c03089bb1b620b6c53a86da805b000404086d91aee1a5400b83810e221a3c48c81d5019e026c6288057055a17ac88c4017810235dc000820b1f8e033c070803900c643bc3cf8b9f005626ec00b8c650059018e6bb820b1f8e00443e886ff036602340314061800243bc3cf8b708073020436c868f0d4a1b9c04086d90d1e03846bb86a500c2) (ReplayFast.packedGroup 6 0x200140168003004a157c02d4005800a002401a803b0b4200b400b8021000e014c00540078b42005c010804300a60032002c009006a01140168017003600640028015008606441f4801f198d00160228009001e001c0028014800f35ec0934005801e011400d80190026001400882b503450016016803b000a005c021802f0012006c00b85f90086014c00384a9006a014400e89d51416012401391ea803b00b401d8005003a00b401d800506b60132009c0170086014c094800d801200d4022803b0a5a00b40114007801200d401d802d001a001c002803d005e009c8cc802b2039003e00d8017001e004a011c041008e001401e802f09ae009c04c8a15003b0d6c025400f802e014c0048035007600b4007803c802700242dc800d03c2076c2da8045007e00a434a871f0816103402a8003006600c40708c51004649d400980390701001e020800700ba00dc00e8a73009e0e3c504401b8b42491c0104009802e0004004801b00ae012c026c64f0099002600d8057001206ea00dc02d00360102028c02d0081011e0288a8d00b2193c02f403d808e00f202cc05100b2337202fccdf06b6317202cc35b18b5010602c804080bb01643d1401980b2006200dcbdd0035001e02c800680b701640314057a43a006a029c62b0035014602c8a38809f016451a404d80b22922025c0591481012602c8a04808718a400d40358a92006a006c059003600b400b802500920c243158035005e00840068a39148215a451a863b016e01b4021404980b2006c016802500020104024835b142a012c90e81108097016400d802d004a01241ad804b0a92014c031404b80021fda024c01b00b200b45208041009248743278a488093016400d805b14821b5c02b86ef149100be02c8001005d011e02c8a37008e0d6c629864f189d011e667864f199501167b7801a807b0164016800111d900d600d86c5007900a601a8029008e012c815403580ba40d4024903e804700d4026802300a201140278fee80a346f42ae911c804700a40238022809b01340148047206501368238045238500d6026851f006a014202ec035005646ea02cc05900b7000c2af802080b332b400b40578c9e2912029c55f0005010e02191d080a344848f0855d23b1013e820855d208d013682783eb1fe1012620880488097106c0244047884e0122022c42f0091010e1fb80488083000403e400986b6002201fc6d9003500f699a80168077497400d402f94260d6c51f40239fd61574816401d803a17ca00fc01d23e1004e00e898880230074373400f8ac2000a006c0710049000e001800d1475000e001800f0ad22a5a007cd77001d000e0018a65002e0714011400d805a00bc0124009801a016a001c0130002000c5078011001a007c0048b5880070034000801300b2000c5c04037895a0122007c02d001e00940178a3a801f0004007802d03fd003e009800f006e152453b856f134500de03f8a96805b000c006802c806b10a4024402b883a0122014c4350091009e1ea8048803b1a9400dc0270025005e025800d802e002400b800d06c229040268a490caa290a006c01b001a0024032401b801a013c1b5803e801b01442d0805d0dd20034030804700090036128802b006a00a46d8805300ba0cc40288f6f00ae003400d89190bce00746a3403584a24e3a014c03d00a2010c014400d84a200040358045001a15ec01d4029801201743748001066201447b7805704a2497c349803709ee1eac6328007140a285401a802907ee0bfc03393b9008100de028925f0d2a0cc40048f6f00ae0944000803700bd019e80f8259229d01760008067002d00de2988037066d005e128801700b9019e0268a1c80a300342af805080c30944015405f8002282a02ec03f004901460008a10807f00fc92e800106ba287450a8655142d011e128805f06ba00040068a11001e0d74021c0010a921fd201fc00106ba286a006c03d06ba01bc006403d8002283a006c001001900be000944c80472a7c54d86471539007e000836b06be2db200ec2ad007d004e07d8013022a291a009c01300ba0092009c009007900461af8066801f0024012801124be1a4c27b800f003a296c7358013001e007436f801f14b618a40088331008e008c6bb8141005d008e007801d0dbe007c3148011243a39ac011402f884a42e2011ca5b017e165421291c6803f498c00e800f139a0d7450c401d8dbe1894315833124be1a3c6ce822880231b7c00e86250022498c3158a1306ba271a00ec01d0022003c36f801f0c522ad200fc00f00f10076007926314310046007801124c6286492f868f1b3a1b7c31585d3066208a2008c317005e171c1e780470dbe17e499985d8801f007c90e800f155e39ac90e86630022319400786c1005e12c454a83f70a6a473c4b987231512474a007c0231cd60044632801d008e4874931805119e6003c87a83412349008e92f86930dbe0cc400880231aee39ac90e832f04c6169c0db81731aee0cc409e8119018617e41c289b100c2278c55c8069158d008e92f868f00461b7a00ed21d24c62872008d25f0d2648749318011003e007467b8d7709ee1c2a00fc64f005d00762d080428023497c34980430662498c36f925f005e0d7400f80470d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39792 : (runProg 6 (evenMask 217) (s39792,get4 s39792 0) p39792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h55 h64 h76 h82 h94 h95 h100 h109 h115 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39792 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,Z6811,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4798 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5270,Z1790,Z1790⟩,⟨Z2670,(R Z5705 u100 100),Z2670,Z2670⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4138,Z6942,(R (R Z191 u76 76) u100 100)⟩,⟨Z1027,(R (R Z4865 u12 12) u76 76),Z1027,Z1027⟩,⟨(R Z1975 u110 110),Z5422,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),(R Z5820 u109 109),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4400,Z7294,(R u71 Z364 71)⟩,⟨Z1225,Z4976,Z1225,Z1225⟩,⟨Z2189,(R (R Z5499 u115 115) u117 117),Z2189,Z2189⟩,⟨Z3328,Z6056,Z3328,Z3328⟩⟩,⟨⟨(R Z649 u109 109),(R Z4708 u115 115),Z7671,(R Z649 u109 109)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5119 u109 109),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2420,Z5611,Z2420,Z2420⟩,⟨Z3611,Z6476,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4000 u12 12) u76 76),(R Z6850 u95 95),(R u65 Z24 65)⟩,⟨(R u82 Z908 82),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1827,Z5325,Z1827,Z1827⟩,⟨Z2686,(R Z5734 u117 117),Z2686,Z2686⟩⟩,⟨⟨Z269,Z4196,Z7055,Z269⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z4881 u12 12) u76 76) u109 109),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5440,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z5836 u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4462,Z7390,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z5520,Z2236,Z2236⟩,⟨Z3386,Z6172,Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4742 u12 12) u76 76),(R Z7774 u95 95),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1611 28),Z5141,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,(R Z5639 u117 117),Z2454,Z2454⟩,⟨Z3666,(R Z6596 u95 95),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4027 u12 12) u76 76),Z6869,(R u1 Z42 1)⟩,⟨Z943,(R (R (R Z4833 u12 12) u76 76) u115 115),Z943,Z943⟩,⟨Z1885,(R Z5368 u115 115),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z5767 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4284 u109 109),Z7158,(R u7 Z309 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R (R Z4897 u12 12) u76 76) u115 115),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2064,Z5463,Z2064,Z2064⟩,⟨(R u57 Z3034 57),Z5860,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4524 u109 109),Z7571,(R Z489 u76 76)⟩,⟨(R u28 Z1347 28),Z5040,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2259,(R Z5559 u109 109),Z2259,Z2259⟩,⟨Z3471,(R Z6260 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4759 u12 12) u76 76),Z7808,(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5170 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),(R Z5662 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3776,Z6684,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,Z6894,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),(R (R Z4849 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1928,(R (R Z5392 u109 109) u115 115),Z1928,Z1928⟩,⟨(R u55 Z2851 55),(R Z5785 u117 117),(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4340 u109 109),(R Z7258 u95 95),(R u71 Z332 71)⟩,⟨Z1200,(R Z4944 u109 109),Z1200,Z1200⟩,⟨(R u121 Z2119 121),(R Z5481 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5984,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4634 u109 109) u117 117),Z7610,(R Z544 u76 76)⟩,⟨(R u28 Z1399 28),Z5086,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5586,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3545,Z6344,Z3545,Z3545⟩⟩,⟨⟨Z799,(R (R Z4782 u12 12) u76 76),Z7846,Z799⟩,⟨Z1746,Z5192,Z1746,Z1746⟩,⟨Z2592,(R (R Z5685 u100 100) u109 109),Z2592,Z2592⟩,⟨Z3833,Z6758,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3979 u12 12) u76 76),Z6815,(R u1 Z12 1)⟩,⟨(R u82 Z892 82),(R (R Z4802 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5285 u109 109),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2674,(R Z5712 u115 115),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4156,Z6988,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z4869 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5427 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4408 u117 117),Z7303,(R u71 Z368 71)⟩,⟨Z1229,(R Z4983 u109 109),Z1229,Z1229⟩,⟨Z2207,(R Z5505 u117 117),Z2207,Z2207⟩,⟨Z3355,Z6076,Z3355,Z3355⟩⟩,⟨⟨Z653,Z4724,(R Z7698 u95 95),Z653⟩,⟨Z1554,Z5125,Z1554,Z1554⟩,⟨Z2427,Z5616,Z2427,Z2427⟩,⟨Z3635,(R Z6500 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u12 12) u76 76),(R Z6854 u95 95),(R u65 Z28 65)⟩,⟨(R u82 Z912 82),(R (R Z4819 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1831,(R Z5344 u109 109),Z1831,Z1831⟩,⟨Z2707,(R Z5745 u115 115),Z2707,Z2707⟩⟩,⟨⟨Z289,(R Z4236 u115 115),Z7064,Z289⟩,⟨Z1106,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1106,Z1106⟩,⟨Z2030,(R Z5444 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5841,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z4469 u100 100),Z7440,Z440⟩,⟨(R u121 Z1276 121),(R Z5016 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R (R Z5527 u100 100) u115 115),Z2240,Z2240⟩,⟨Z3415,Z6192,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4746 u12 12) u76 76) u115 115),(R Z7780 u95 95),(R u7 Z710 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5148,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2461,(R Z5646 u115 115),Z2461,Z2461⟩,⟨Z3690,Z6616,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4032 u12 12) u76 76) u115 115),Z6876,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z966 u115 115),(R (R Z4837 u12 12) u76 76),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1895,Z5373,Z1895,Z1895⟩,⟨(R u55 Z2827 55),Z5772,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4300 u117 117),Z7185,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z4901 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z5467,Z2076,Z2076⟩,⟨(R u121 Z3056 121),(R Z5866 u115 115),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4568,Z7583,(R Z514 u12 12)⟩,⟨Z1359,(R Z5050 u115 115),Z1359,Z1359⟩,⟨Z2280,(R Z5563 u109 109),Z2280,Z2280⟩,⟨Z3500,Z6276,Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R (R Z4763 u12 12) u76 76) u115 115),Z7813,Z758⟩,⟨(R u65 Z1703 65),Z5175,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R (R Z5668 u100 100) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,Z6713,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u109 109),Z6898,Z141⟩,⟨(R u82 Z999 82),(R (R Z4853 u12 12) u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1953,(R Z5396 u109 109),Z1953,Z1953⟩,⟨(R u55 Z2888 55),(R (R Z5791 u109 109) u115 115),(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4356 u117 117),(R Z7263 u95 95),(R u7 Z336 7)⟩,⟨Z1207,(R Z4954 u100 100),Z1207,Z1207⟩,⟨Z2151,(R Z5485 u109 109),Z2151,Z2151⟩,⟨Z3211,Z6004,Z3211,Z3211⟩⟩,⟨⟨Z606,(R Z4646 u109 109),Z7615,Z606⟩,⟨(R u28 Z1407 28),Z5091,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5594 u100 100) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3551,Z6420,Z3551,Z3551⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4786 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1759 u100 100),(R Z5218 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u82 Z2602 82),(R Z5692 u100 100),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3859,(R Z6770 u95 95),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3987 u12 12) u76 76),Z6827,(R u1 Z16 1)⟩,⟨(R u82 Z899 82),(R (R Z4806 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1819,(R Z5290 u109 109),Z1819,Z1819⟩,⟨Z2678,(R Z5726 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4176 u117 117),Z7011,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z4873 u12 12) u76 76),Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z5432,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4424 u100 100),Z7330,(R u1 Z389 1)⟩,⟨Z1233,Z4990,Z1233,Z1233⟩,⟨Z2219,Z5511,Z2219,Z2219⟩,⟨Z3373,Z6104,Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R Z4734 u12 12) u76 76),Z7723,Z663⟩,⟨Z1563,(R (R Z5130 u100 100) u109 109),Z1563,Z1563⟩,⟨Z2435,(R Z5625 u109 109),Z2435,Z2435⟩,⟨Z3647,Z6520,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u12 12) u76 76),Z6859,(R u65 Z32 65)⟩,⟨(R u82 Z916 82),(R (R Z4825 u12 12) u76 76),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1835,(R Z5352 u100 100),Z1835,Z1835⟩,⟨(R (R Z2716 u100 100) u115 115),(R Z5757 u117 117),(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩⟩,⟨⟨Z294,Z4254,Z7078,Z294⟩,⟨(R u82 Z1115 82),(R (R (R Z4889 u12 12) u76 76) u115 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2047,(R (R Z5449 u100 100) u115 115),Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z5847 u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,(R Z4490 u100 100),Z7461,Z473⟩,⟨Z1288,(R Z5030 u109 109),Z1288,Z1288⟩,⟨Z2244,(R Z5538 u117 117),Z2244,Z2244⟩,⟨Z3428,Z6212,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4750 u12 12) u76 76),(R Z7789 u95 95),(R u7 Z719 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5153 u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z5651,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3716,Z6640,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4039 u12 12) u76 76),Z6884,(R u65 Z68 65)⟩,⟨Z970,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z970,Z970⟩,⟨(R Z1919 u109 109),(R Z5378 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2833 55),Z5777,(R u55 Z2833 55),(R u55 Z2833 55)⟩⟩,⟨⟨(R u71 Z324 71),Z4312,Z7220,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z4908,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z5471,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3071,(R Z5871 u117 117),Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4608 u117 117),(R Z7599 u95 95),Z519⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5061 u100 100),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5577 u115 115) u117 117),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3506,Z6304,Z3506,Z3506⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4767 u12 12) u76 76),Z7825,(R Z780 u12 12)⟩,⟨Z1723,Z5181,Z1723,Z1723⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z5673 u100 100),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3818,Z6726,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4108 u117 117),Z6920,(R Z163 u12 12)⟩,⟨Z1006,(R (R Z4857 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1960,Z5400,Z1960,Z1960⟩,⟨Z2917,Z5799,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z340 7),Z4367,Z7270,(R u7 Z340 7)⟩,⟨Z1213,(R Z4962 u117 117),Z1213,Z1213⟩,⟨Z2166,(R Z5489 u115 115),Z2166,Z2166⟩,⟨(R (R Z3260 u95 95) u128 128),Z6020,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z620,(R Z4676 u115 115),Z7624,Z620⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5100,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5598,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3583,Z6436,Z3583,Z3583⟩⟩,⟨⟨Z811,(R (R Z4790 u12 12) u76 76),Z811,Z811⟩,⟨Z1763,(R Z5235 u100 100),Z1763,Z1763⟩,⟨(R u55 Z2620 55),(R Z5696 u100 100),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3866,Z6777,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u12 12) u76 76),Z6835,(R u65 Z20 65)⟩,⟨(R u82 Z904 82),(R (R Z4810 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1823,(R Z5315 u100 100),Z1823,Z1823⟩,⟨Z2682,(R Z5730 u109 109),Z2682,Z2682⟩⟩,⟨⟨Z247,Z4182,Z7031,Z247⟩,⟨(R Z1074 u117 117),(R (R (R Z4877 u12 12) u76 76) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5436,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z2959 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4453 u117 117),(R Z7367 u95 95),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5000 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z5516 u115 115),Z2224,Z2224⟩,⟨Z3380,Z6124,Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4738 u12 12) u76 76),(R Z7769 u95 95),Z689⟩,⟨Z1577,(R Z5136 u100 100),Z1577,Z1577⟩,⟨(R Z2450 u109 109),(R Z5629 u109 109),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3658,(R Z6580 u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4022 u12 12) u76 76),Z6864,(R u1 Z36 1)⟩,⟨Z926,(R (R Z4829 u12 12) u76 76),Z926,Z926⟩,⟨Z1839,(R Z5362 u100 100),Z1839,Z1839⟩,⟨(R u126 Z2809 126),(R (R Z5763 u109 109) u115 115),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z298,(R Z4266 u100 100),Z7148,Z298⟩,⟨Z1129,(R (R Z4893 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2054,Z5454,Z2054,Z2054⟩,⟨(R u57 Z3030 57),(R Z5855 u115 115),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z485,(R Z4504 u100 100),Z7477,Z485⟩,⟨Z1341,(R Z5034 u109 109),Z1341,Z1341⟩,⟨Z2250,Z5545,Z2250,Z2250⟩,⟨Z3447,Z6236,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4755 u12 12) u76 76),Z7799,(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5157 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,(R (R Z5655 u100 100) u109 109),Z2498,Z2498⟩,⟨Z3756,Z6660,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4046 u12 12) u76 76),Z6889,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5382 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u55 Z2839 55),(R Z5781 u115 115),(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,Z7225,(R u71 Z328 71)⟩,⟨Z1187,Z4914,Z1187,Z1187⟩,⟨(R u57 Z2093 57),(R Z5476 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3119 u92 92) u128 128),Z5964,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z538,(R (R Z4630 u109 109) u115 115),Z7605,Z538⟩,⟨(R Z1393 u95 95),(R Z5080 u109 109),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u46 Z2299 46),(R Z5581 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3524,Z6324,Z3524,Z3524⟩⟩,⟨⟨Z787,(R (R Z4774 u12 12) u76 76),Z7835,Z787⟩,⟨Z1734,(R Z5186 u115 115),Z1734,Z1734⟩,⟨(R (R Z2584 u18 18) u58 58),(R (R Z5680 u100 100) u109 109),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3827,Z6751,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z179,Z4124,Z6934,Z179⟩,⟨Z1015,(R (R Z4861 u12 12) u76 76),Z1015,Z1015⟩,⟨Z1969,Z5418,Z1969,Z1969⟩,⟨(R (R Z2926 u119 119) u128 128),Z5815,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4376 u100 100),Z7283,(R u7 Z344 7)⟩,⟨Z1221,Z4968,Z1221,Z1221⟩,⟨(R Z2185 u110 110),(R Z5494 u115 115),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3319,Z6036,Z3319,Z3319⟩⟩,⟨⟨Z628,(R Z4700 u115 115),(R Z7653 u95 95),Z628⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5111 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z5606,Z2407,Z2407⟩,⟨Z3596,(R Z6460 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1779,Z5246,Z1779,Z1779⟩,⟨Z2666,(R (R Z5701 u100 100) u115 115),Z2666,Z2666⟩,⟨Z3881,Z6806,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u12 12) u76 76),Z6812,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4799 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5271,Z1791,Z1791⟩,⟨Z2671,(R Z5709 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4140,(R Z6973 u95 95),(R (R Z192 u76 76) u100 100)⟩,⟨Z1032,(R (R Z4866 u12 12) u76 76),Z1032,Z1032⟩,⟨(R Z1976 u110 110),(R Z5423 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5821 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4402 u115 115),Z7295,(R u71 Z365 71)⟩,⟨Z1226,Z4978,Z1226,Z1226⟩,⟨Z2194,(R Z5500 u115 115),Z2194,Z2194⟩,⟨Z3351,Z6060,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u109 109),(R Z4712 u117 117),Z7680,(R Z650 u109 109)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5120,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2423,(R Z5613 u117 117),Z2423,Z2423⟩,⟨Z3613,Z6480,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z6851 u95 95),(R u65 Z25 65)⟩,⟨(R u82 Z909 82),(R (R Z4816 u12 12) u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1828,(R Z5336 u117 117),Z1828,Z1828⟩,⟨Z2689,Z5735,Z2689,Z2689⟩⟩,⟨⟨Z270,(R Z4208 u100 100),Z7056,Z270⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z4882 u12 12) u76 76) u109 109),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5441,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z5837 u109 109),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4464,Z7392,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5012,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R Z5521 u100 100),Z2237,Z2237⟩,⟨Z3388,Z6176,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z7777 u95 95),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1612 28),Z5142,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u46 Z2456 46),Z5642,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3668,Z6604,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4028 u12 12) u76 76),Z6872,(R u1 Z44 1)⟩,⟨Z945,(R (R (R Z4834 u12 12) u76 76) u117 117),Z945,Z945⟩,⟨Z1888,(R Z5369 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z5768,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4286,Z7168,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5464,Z2070,Z2070⟩,⟨(R u121 Z3045 121),Z5862,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4528,Z7572,(R Z490 u76 76)⟩,⟨(R u28 Z1349 28),Z5041,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,(R Z5560 u109 109),Z2269,Z2269⟩,⟨Z3472,Z6264,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4760 u12 12) u76 76) u109 109),Z7809,(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5171 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5664 u100 100) u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3778,Z6692,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4074 u100 100),Z6895,(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R Z4850 u12 12) u76 76),Z989,Z989⟩,⟨Z1931,(R (R Z5393 u109 109) u117 117),Z1931,Z1931⟩,⟨Z2878,Z5786,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),Z4346,(R Z7259 u95 95),(R u71 Z333 71)⟩,⟨Z1203,Z4945,Z1203,Z1203⟩,⟨(R u121 Z2123 121),(R Z5482 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5988,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z545,(R (R Z4636 u109 109) u117 117),Z7612,Z545⟩,⟨(R u28 Z1401 28),Z5087,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5588 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3546,Z6404,Z3546,Z3546⟩⟩,⟨⟨Z800,(R (R Z4783 u12 12) u76 76),Z7849,Z800⟩,⟨Z1755,(R Z5204 u117 117),Z1755,Z1755⟩,⟨(R u82 Z2596 82),(R (R Z5686 u100 100) u109 109),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3835,Z6759,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3980 u12 12) u76 76),Z6816,(R u1 Z13 1)⟩,⟨(R u82 Z894 82),(R (R Z4803 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5286 u109 109),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2675,Z5715,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4160 u109 109),(R Z7005 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z4870 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5429,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z5825 u109 109),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4412,Z7320,(R u71 Z369 71)⟩,⟨Z1230,Z4984,Z1230,Z1230⟩,⟨Z2210,Z5507,Z2210,Z2210⟩,⟨Z3357,Z6080,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4728,(R Z7701 u95 95),Z654⟩,⟨Z1555,Z5126,Z1555,Z1555⟩,⟨Z2432,(R Z5621 u117 117),Z2432,Z2432⟩,⟨Z3642,Z6508,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u12 12) u76 76),Z6856,(R u65 Z29 65)⟩,⟨(R u82 Z913 82),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1832,Z5345,Z1832,Z1832⟩,⟨Z2710,(R Z5753 u109 109),Z2710,Z2710⟩⟩,⟨⟨Z290,(R Z4240 u117 117),Z7070,Z290⟩,⟨(R u82 Z1108 82),(R (R Z4886 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2041,(R (R Z5446 u100 100) u109 109),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5844 u115 115),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,(R Z4472 u100 100),(R Z7454 u95 95),Z459⟩,⟨(R u121 Z1277 121),(R Z5017 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R (R Z5528 u100 100) u117 117),Z2241,Z2241⟩,⟨Z3422,(R Z6200 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7785 u95 95),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5149 u109 109),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2463,(R Z5647 u117 117),Z2463,Z2463⟩,⟨Z3691,Z6620,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4034 u12 12) u76 76) u117 117),Z6878,(R u65 Z65 65)⟩,⟨(R Z967 u115 115),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1897,(R Z5374 u109 109),Z1897,Z1897⟩,⟨(R u55 Z2828 55),Z5773,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u71 Z320 71),Z4304,Z7200,(R u71 Z320 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z4902 u12 12) u76 76),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2077 u100 100),(R Z5468 u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3057 121),(R Z5867 u115 115),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4580,Z7584,(R Z515 u12 12)⟩,⟨Z1381,(R Z5052 u117 117),Z1381,Z1381⟩,⟨(R Z2289 u100 100),(R Z5565 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3501,Z6284,Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R (R Z4764 u12 12) u76 76) u117 117),Z7815,Z773⟩,⟨(R u65 Z1704 65),Z5176,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z5669 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R Z6722 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z157,Z4096,Z6899,Z157⟩,⟨(R u82 Z1000 82),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1954,Z5397,Z1954,Z1954⟩,⟨Z2897,(R (R Z5792 u109 109) u117 117),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),Z4360,Z7265,(R u7 Z337 7)⟩,⟨Z1209,Z4956,Z1209,Z1209⟩,⟨(R u46 Z2154 46),(R Z5486 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u55 Z3231 55),Z6008,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨Z609,(R Z4648 u109 109),Z7620,Z609⟩,⟨(R u28 Z1409 28),Z5092,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5595 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,Z6424,Z3564,Z3564⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u100 100),Z5221,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u82 Z2605 82),(R (R Z5693 u100 100) u115 115),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3860,Z6771,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u12 12) u76 76),(R Z6830 u95 95),(R u1 Z17 1)⟩,⟨(R u82 Z901 82),(R (R Z4807 u12 12) u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1820,(R Z5291 u109 109),Z1820,Z1820⟩,⟨Z2679,(R (R Z5727 u109 109) u115 115),Z2679,Z2679⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4177,Z7014,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z4874 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5433,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2956 121),(R (R Z5829 u109 109) u115 115),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4436,(R Z7334 u95 95),(R u1 Z392 1)⟩,⟨Z1234,(R Z4992 u100 100),Z1234,Z1234⟩,⟨Z2220,Z5512,Z2220,Z2220⟩,⟨Z3375,Z6108,Z3375,Z3375⟩⟩,⟨⟨Z679,(R (R Z4735 u12 12) u76 76),Z7725,Z679⟩,⟨Z1566,(R Z5132 u100 100),Z1566,Z1566⟩,⟨Z2437,(R Z5626 u109 109),Z2437,Z2437⟩,⟨Z3649,Z6524,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4018 u12 12) u76 76) u109 109),Z6860,(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z4826 u12 12) u76 76) u100 100),Z917,Z917⟩,⟨Z1836,(R (R Z5355 u100 100) u109 109),Z1836,Z1836⟩,⟨(R (R Z2717 u100 100) u115 115),Z5758,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨Z295,Z4256,Z7100,Z295⟩,⟨Z1118,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1118,Z1118⟩,⟨Z2051,(R (R Z5450 u100 100) u117 117),Z2051,Z2051⟩,⟨(R u57 Z3021 57),(R Z5848 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,(R (R Z4494 u100 100) u115 115),Z7466,Z476⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z5031 u109 109) u115 115),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2245,Z5541,Z2245,Z2245⟩,⟨Z3443,Z6216,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4752 u12 12) u76 76),(R Z7791 u95 95),(R u7 Z720 7)⟩,⟨Z1659,Z5154,Z1659,Z1659⟩,⟨Z2485,Z5652,Z2485,Z2485⟩,⟨Z3719,Z6644,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4040 u12 12) u76 76),Z6885,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z975 28),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1920 u117 117),Z5379,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2834 55),Z5778,(R u55 Z2834 55),(R u55 Z2834 55)⟩⟩,⟨⟨(R u71 Z325 71),Z4316,Z7221,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z4910,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),Z5472,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u28 Z3091 28),Z5872,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z531,Z4619,(R Z7601 u95 95),Z531⟩,⟨(R (R Z1390 u92 92) u95 95),Z5073,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5578 u115 115),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3519,Z6308,Z3519,Z3519⟩⟩,⟨⟨Z782,(R (R Z4768 u12 12) u76 76),Z7827,Z782⟩,⟨Z1724,(R (R Z5183 u115 115) u117 117),Z1724,Z1724⟩,⟨Z2560,(R (R Z5676 u100 100) u117 117),Z2560,Z2560⟩,⟨Z3823,Z6740,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,Z4112,(R Z6923 u95 95),Z164⟩,⟨(R u82 Z1008 82),(R (R Z4858 u12 12) u76 76),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1962,Z5401,Z1962,Z1962⟩,⟨Z2920,Z5800,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z341 7),Z4368,Z7273,(R u7 Z341 7)⟩,⟨Z1215,Z4964,Z1215,Z1215⟩,⟨Z2171,(R Z5490 u117 117),Z2171,Z2171⟩,⟨(R (R (R Z3261 u95 95) u119 119) u128 128),Z6024,(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z621,Z4684,Z7625,Z621⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5101,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2401,(R Z5600 u109 109),Z2401,Z2401⟩,⟨Z3585,Z6440,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R Z5239 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2623,(R (R (R Z5698 u100 100) u115 115) u117 117),Z2623,Z2623⟩,⟨Z3868,Z6785,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3996 u12 12) u76 76),Z6837,(R u65 Z21 65)⟩,⟨(R u82 Z905 82),(R (R Z4811 u12 12) u76 76),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1824,Z5317,Z1824,Z1824⟩,⟨Z2683,(R Z5731 u109 109),Z2683,Z2683⟩⟩,⟨⟨Z265,Z4184,Z7032,Z265⟩,⟨(R Z1075 u117 117),(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),Z5437,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4456 u117 117),(R Z7368 u95 95),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z5517 u117 117),Z2225,Z2225⟩,⟨Z3382,Z6128,Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7771 u95 95),(R Z699 u94 94)⟩,⟨Z1578,(R Z5137 u100 100),Z1578,Z1578⟩,⟨(R Z2451 u109 109),(R Z5630 u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3661,(R Z6584 u95 95),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4023 u12 12) u76 76),Z6865,(R u1 Z37 1)⟩,⟨Z938,(R (R (R Z4830 u12 12) u76 76) u109 109),Z938,Z938⟩,⟨Z1871,Z5363,Z1871,Z1871⟩,⟨(R u126 Z2812 126),(R (R Z5764 u109 109) u117 117),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4268 u100 100),Z7153,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5456 u109 109),Z2055,Z2055⟩,⟨(R u57 Z3031 57),(R Z5856 u115 115),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z486,(R Z4508 u100 100),Z7481,Z486⟩,⟨(R u28 Z1343 28),(R Z5035 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2253,Z5549,Z2253,Z2253⟩,⟨Z3449,Z6244,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4756 u12 12) u76 76) u100 100),Z7801,(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5165 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5656 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3762,Z6664,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4048 u12 12) u76 76),Z6890,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1924,Z5387,Z1924,Z1924⟩,⟨(R u55 Z2842 55),(R Z5782 u115 115),(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨(R u71 Z329 71),Z4320,(R Z7229 u95 95),(R u71 Z329 71)⟩,⟨Z1193,Z4919,Z1193,Z1193⟩,⟨(R u57 Z2095 57),(R Z5477 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z5968,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4631 u109 109) u115 115),Z7607,(R Z540 u76 76)⟩,⟨(R u28 Z1395 28),Z5081,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u46 Z2304 46),(R Z5582 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3528,Z6328,Z3528,Z3528⟩⟩,⟨⟨Z788,(R (R Z4775 u12 12) u76 76),Z7838,Z788⟩,⟨Z1735,(R Z5189 u117 117),Z1735,Z1735⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z5681 u100 100) u109 109),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3828,(R Z6755 u95 95),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4130,(R Z6937 u95 95),(R Z188 u76 76)⟩,⟨(R Z1021 u92 92),(R (R Z4862 u12 12) u76 76),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1971 u110 110),(R Z5419 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z5817 u109 109),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4390 u109 109),Z7285,(R u71 Z361 71)⟩,⟨Z1222,(R Z4971 u109 109),Z1222,Z1222⟩,⟨Z2186,(R Z5495 u117 117),Z2186,Z2186⟩,⟨Z3321,Z6040,Z3321,Z3321⟩⟩,⟨⟨Z631,(R Z4704 u115 115),(R Z7654 u95 95),Z631⟩,⟨(R (R Z1471 u30 30) u61 61),Z5114,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2413,Z5608,Z2413,Z2413⟩,⟨Z3606,Z6464,Z3606,Z3606⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1787,(R Z5248 u100 100),Z1787,Z1787⟩,⟨Z2667,(R (R Z5702 u100 100) u117 117),Z2667,Z2667⟩,⟨Z3882,Z6807,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u12 12) u76 76),Z6813,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4800 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z5275,Z1802,Z1802⟩,⟨Z2672,Z5710,Z2672,Z2672⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4142 u100 100),Z6976,(R (R Z193 u76 76) u100 100)⟩,⟨Z1038,(R (R Z4867 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1977,Z5425,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z5822 u109 109),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4404 u115 115),(R Z7298 u95 95),(R u71 Z366 71)⟩,⟨Z1227,Z4980,Z1227,Z1227⟩,⟨Z2196,(R Z5502 u115 115),Z2196,Z2196⟩,⟨Z3352,(R Z6068 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u109 109),(R Z4716 u117 117),Z7682,(R Z651 u109 109)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5123 u117 117),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2425,Z5614,Z2425,Z2425⟩,⟨Z3620,Z6484,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z6852 u95 95),(R u65 Z26 65)⟩,⟨(R u82 Z910 82),(R (R Z4817 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1829,Z5341,Z1829,Z1829⟩,⟨Z2703,Z5736,Z2703,Z2703⟩⟩,⟨⟨Z271,Z4216,(R Z7059 u95 95),Z271⟩,⟨(R u82 Z1103 82),(R (R Z4883 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2021 71),Z5442,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5838 u115 115),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4467,Z7393,(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5013 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R Z5522 u100 100),Z2238,Z2238⟩,⟨Z3390,Z6184,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4744 u12 12) u76 76),(R Z7778 u95 95),Z705⟩,⟨Z1614,Z5145,Z1614,Z1614⟩,⟨(R u46 Z2458 46),(R (R Z5643 u115 115) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3670,Z6608,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4030 u12 12) u76 76) u115 115),Z6874,(R u65 Z62 65)⟩,⟨Z948,(R (R Z4835 u12 12) u76 76),Z948,Z948⟩,⟨Z1893,Z5371,Z1893,Z1893⟩,⟨(R Z2821 u117 117),(R Z5769 u115 115),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4288,Z7173,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R Z5465 u109 109),Z2071,Z2071⟩,⟨(R u121 Z3047 121),(R (R Z5863 u115 115) u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4560 u109 109),Z7575,(R Z492 u76 76)⟩,⟨Z1352,Z5045,Z1352,Z1352⟩,⟨Z2271,(R (R Z5561 u109 109) u115 115),Z2271,Z2271⟩,⟨Z3473,Z6268,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4761 u12 12) u76 76),Z7810,(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5173 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z5665 u100 100),Z2507,Z2507⟩,⟨Z3780,Z6696,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4076 u100 100),Z6896,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1937,(R Z5394 u109 109),Z1937,Z1937⟩,⟨(R u55 Z2884 55),Z5787,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨Z334,(R Z4349 u115 115),(R Z7261 u95 95),Z334⟩,⟨Z1205,Z4952,Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R (R Z5483 u109 109) u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z5996 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,(R Z4640 u109 109),Z7613,Z599⟩,⟨(R u28 Z1403 28),Z5088,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5590 u100 100) u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3547,Z6408,Z3547,Z3547⟩⟩,⟨⟨Z804,(R (R Z4784 u12 12) u76 76),Z804,Z804⟩,⟨Z1756,Z5208,Z1756,Z1756⟩,⟨Z2598,(R (R Z5689 u100 100) u117 117),Z2598,Z2598⟩,⟨Z3854,Z6760,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3984 u12 12) u76 76),(R Z6820 u95 95),(R u1 Z14 1)⟩,⟨(R u82 Z895 82),(R (R Z4804 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5287 u109 109) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2676,Z5716,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4168,(R Z7006 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R (R Z4871 u12 12) u76 76) u115 115),Z1047,Z1047⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5430,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2953 121),(R Z5826 u109 109),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4416,(R Z7323 u95 95),(R u71 Z370 71)⟩,⟨Z1231,(R Z4987 u117 117),Z1231,Z1231⟩,⟨Z2212,Z5508,Z2212,Z2212⟩,⟨Z3359,Z6084,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z656 46),Z4732,Z7710,(R u46 Z656 46)⟩,⟨Z1557,(R Z5127 u100 100),Z1557,Z1557⟩,⟨Z2433,Z5622,Z2433,Z2433⟩,⟨Z3644,Z6512,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u12 12) u76 76),Z6857,(R u65 Z30 65)⟩,⟨(R u82 Z914 82),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1833,Z5350,Z1833,Z1833⟩,⟨(R (R Z2713 u100 100) u115 115),Z5754,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩⟩,⟨⟨Z291,Z4244,(R Z7073 u95 95),Z291⟩,⟨(R u82 Z1109 82),(R (R Z4887 u12 12) u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2042,(R Z5447 u100 100),Z2042,Z2042⟩,⟨Z3018,(R Z5845 u115 115),Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),(R Z4474 u100 100),(R Z7457 u95 95),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),Z5019,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5531 u100 100),Z2242,Z2242⟩,⟨Z3425,Z6204,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4748 u12 12) u76 76),(R Z7787 u95 95),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5151,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u46 Z2469 46),(R Z5648 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3696,Z6632,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4036 u12 12) u76 76) u117 117),Z6879,(R u65 Z66 65)⟩,⟨(R Z968 u115 115),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1898,Z5375,Z1898,Z1898⟩,⟨(R u55 Z2829 55),(R Z5774 u115 115),(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u71 Z321 71),Z4306,Z7215,(R u71 Z321 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z4903 u12 12) u76 76),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R Z2078 u100 100),(R Z5469 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3060 121),(R Z5868 u115 115),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4595,Z7586,(R Z517 u12 12)⟩,⟨Z1387,(R Z5053 u117 117),Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u100 100),Z5571,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3503,Z6288,Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z4765 u12 12) u76 76),Z7821,Z774⟩,⟨Z1706,(R Z5178 u115 115),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z5671 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z6723,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z160,Z4100,Z6901,Z160⟩,⟨Z1002,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1002,Z1002⟩,⟨Z1956,(R Z5398 u115 115),Z1956,Z1956⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5793 u109 109),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,Z7267,(R u7 Z338 7)⟩,⟨Z1210,(R Z4958 u109 109),Z1210,Z1210⟩,⟨(R Z2160 u58 58),(R Z5487 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6012,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4668,Z7621,Z615⟩,⟨(R u28 Z1412 28),(R Z5094 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5596 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3568,Z6428,Z3568,Z3568⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4788 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1761 u100 100),Z5222,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2607,(R (R Z5694 u100 100) u117 117),Z2607,Z2607⟩,⟨Z3861,Z6772,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3990 u12 12) u76 76),Z6832,(R u1 Z18 1)⟩,⟨(R u82 Z902 82),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1821,(R Z5309 u117 117),Z1821,Z1821⟩,⟨Z2680,(R (R Z5728 u109 109) u117 117),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4179,Z7017,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4875 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z5434,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R (R Z5830 u109 109) u115 115),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4440 u109 109),(R Z7363 u95 95),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z4994 u100 100) u109 109),Z1235,Z1235⟩,⟨Z2222,(R Z5513 u109 109),Z2222,Z2222⟩,⟨Z3376,Z6112,Z3376,Z3376⟩⟩,⟨⟨Z680,(R (R Z4736 u12 12) u76 76),Z7727,Z680⟩,⟨Z1569,(R (R Z5133 u100 100) u115 115),Z1569,Z1569⟩,⟨(R Z2448 u109 109),(R (R Z5627 u109 109) u115 115),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3651,(R Z6572 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4020 u12 12) u76 76) u109 109),Z6861,(R u65 Z34 65)⟩,⟨Z919,(R (R Z4827 u12 12) u76 76),Z919,Z919⟩,⟨Z1837,(R Z5356 u100 100),Z1837,Z1837⟩,⟨(R Z2718 u100 100),(R Z5761 u109 109),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z296,Z4260,Z7145,Z296⟩,⟨(R u82 Z1121 82),(R (R Z4891 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2052,(R Z5452 u100 100),Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z5851,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z483,(R (R Z4496 u100 100) u115 115),Z7471,Z483⟩,⟨(R u82 Z1322 82),(R (R Z5032 u109 109) u117 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2247,(R Z5543 u109 109),Z2247,Z2247⟩,⟨Z3445,Z6224,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4753 u12 12) u76 76),(R Z7792 u95 95),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z5653 u100 100),Z2487,Z2487⟩,⟨Z3753,Z6648,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4042 u12 12) u76 76),Z6886,(R u65 Z70 65)⟩,⟨Z976,(R (R (R Z4843 u12 12) u76 76) u100 100),Z976,Z976⟩,⟨(R (R Z1921 u109 109) u117 117),Z5380,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u55 Z2836 55),(R (R Z5779 u115 115) u117 117),(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨(R u71 Z326 71),Z4317,Z7223,(R u71 Z326 71)⟩,⟨(R (R Z1177 u95 95) u119 119),Z4911,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z2083,(R Z5473 u109 109),Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),Z5956,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z532,(R Z4624 u109 109),(R Z7602 u95 95),Z532⟩,⟨(R Z1391 u92 92),Z5075,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5579 u115 115),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3521,(R Z6316 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4769 u12 12) u76 76),Z7828,(R Z783 u12 12)⟩,⟨Z1726,(R Z5184 u115 115),Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5678 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3824,Z6741,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4116,Z6926,(R Z165 u12 12)⟩,⟨(R u82 Z1009 82),(R (R Z4859 u12 12) u76 76),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1963,(R Z5411 u115 115),Z1963,Z1963⟩,⟨Z2923,(R (R Z5807 u115 115) u117 117),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z342 7),Z4371,Z7274,(R u7 Z342 7)⟩,⟨Z1217,Z4965,Z1217,Z1217⟩,⟨Z2177,Z5491,Z2177,Z2177⟩,⟨Z3317,Z6030,Z3317,Z3317⟩⟩,⟨⟨Z625,Z4688,Z7628,Z625⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨Z2402,(R Z5604 u117 117),Z2402,Z2402⟩,⟨Z3589,Z6444,Z3589,Z3589⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4792 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1765,(R Z5242 u115 115),Z1765,Z1765⟩,⟨(R u55 Z2632 55),(R (R Z5699 u100 100) u115 115),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3875,Z6786,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u12 12) u76 76),(R Z6848 u95 95),(R u65 Z22 65)⟩,⟨(R u82 Z906 82),(R (R Z4812 u12 12) u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1825,(R Z5319 u109 109),Z1825,Z1825⟩,⟨Z2684,Z5732,Z2684,Z2684⟩⟩,⟨⟨Z267,Z4188,Z7037,Z267⟩,⟨Z1076,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5438 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R (R Z5834 u109 109) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4457,Z7372,(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5005,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,Z5518,Z2226,Z2226⟩,⟨Z3384,(R Z6136 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4740 u12 12) u76 76),(R Z7772 u95 95),(R (R Z701 u94 94) u110 110)⟩,⟨Z1579,Z5138,Z1579,Z1579⟩,⟨Z2452,(R Z5631 u109 109),Z2452,Z2452⟩,⟨Z3663,(R Z6588 u95 95),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u12 12) u76 76),Z6866,(R u1 Z39 1)⟩,⟨Z940,(R (R Z4831 u12 12) u76 76),Z940,Z940⟩,⟨Z1877,(R Z5365 u109 109),Z1877,Z1877⟩,⟨(R u126 Z2813 126),(R Z5765 u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4272,Z7154,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4895 u12 12) u76 76) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5457,Z2058,Z2058⟩,⟨(R u57 Z3032 57),(R Z5857 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4512 u100 100),Z7484,(R Z487 u76 76)⟩,⟨(R u28 Z1344 28),(R Z5038 u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2254,Z5550,Z2254,Z2254⟩,⟨Z3469,Z6248,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4757 u12 12) u76 76),Z7803,(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R Z5167 u109 109) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z5658 u100 100) u115 115),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3763,Z6668,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R Z6892 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R (R Z4847 u12 12) u76 76) u100 100),Z980,Z980⟩,⟨Z1925,Z5389,Z1925,Z1925⟩,⟨(R u55 Z2849 55),(R Z5783 u117 117),(R u55 Z2849 55),(R u55 Z2849 55)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4322 u100 100),Z7232,(R u71 Z330 71)⟩,⟨Z1195,Z4935,Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z5478,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3121 u92 92),Z5972,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4632 u109 109) u115 115),Z7608,(R Z541 u76 76)⟩,⟨(R u28 Z1396 28),(R Z5083 u115 115),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2310,(R Z5583 u117 117),Z2310,Z2310⟩,⟨Z3530,Z6332,Z3530,Z3530⟩⟩,⟨⟨Z794,(R (R Z4777 u12 12) u76 76),Z7843,Z794⟩,⟨Z1743,Z5190,Z1743,Z1743⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z5682 u100 100) u109 109) u115 115),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3830,Z6756,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4132,Z6939,(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,(R (R (R Z4863 u12 12) u76 76) u115 115),Z1023,Z1023⟩,⟨(R Z1972 u110 110),Z5420,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2929 u119 119) u128 128),(R (R Z5818 u109 109) u115 115),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4392 u109 109),Z7287,(R u71 Z362 71)⟩,⟨Z1223,Z4972,Z1223,Z1223⟩,⟨(R Z2187 u110 110),Z5496,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3322,Z6044,Z3322,Z3322⟩⟩,⟨⟨Z646,(R Z4706 u115 115),(R Z7658 u95 95),Z646⟩,⟨(R (R Z1472 u30 30) u61 61),Z5116,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2417,(R Z5609 u109 109),Z2417,Z2417⟩,⟨Z3609,Z6468,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4796 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5256 u100 100),Z1788,Z1788⟩,⟨Z2668,(R (R Z5703 u100 100) u117 117),Z2668,Z2668⟩,⟨Z3883,(R Z6809 u95 95),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3978 u12 12) u76 76),Z6814,(R u1 Z7 1)⟩,⟨(R u82 Z891 82),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1813 u100 100),Z5284,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2673,Z5711,Z2673,Z2673⟩⟩,⟨⟨Z194,(R Z4144 u100 100),Z6987,Z194⟩,⟨Z1041,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R Z5426 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R (R Z5823 u109 109) u115 115),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4406 u117 117),Z7301,(R u71 Z367 71)⟩,⟨Z1228,Z4981,Z1228,Z1228⟩,⟨Z2198,(R Z5503 u117 117),Z2198,Z2198⟩,⟨Z3353,Z6072,Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z4720 u117 117),Z7683,Z652⟩,⟨(R Z1498 u94 94),Z5124,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2426,Z5615,Z2426,Z2426⟩,⟨Z3632,Z6488,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u12 12) u76 76),(R Z6853 u95 95),(R u65 Z27 65)⟩,⟨(R u82 Z911 82),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1830,Z5342,Z1830,Z1830⟩,⟨Z2705,Z5737,Z2705,Z2705⟩⟩,⟨⟨Z288,(R Z4224 u109 109),Z7062,Z288⟩,⟨Z1105,(R (R (R Z4884 u12 12) u76 76) u115 115),Z1105,Z1105⟩,⟨(R Z2024 u119 119),(R Z5443 u100 100),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5840,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4468,Z7419,Z436⟩,⟨(R u121 Z1274 121),Z5014,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R (R Z5524 u100 100) u109 109),Z2239,Z2239⟩,⟨Z3413,Z6188,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4745 u12 12) u76 76),(R Z7779 u95 95),(R u7 Z707 7)⟩,⟨(R u28 Z1623 28),Z5146,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2459,(R Z5644 u115 115),Z2459,Z2459⟩,⟨Z3689,Z6612,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4031 u12 12) u76 76) u115 115),Z6875,(R u65 Z63 65)⟩,⟨Z964,(R (R Z4836 u12 12) u76 76),Z964,Z964⟩,⟨Z1894,Z5372,Z1894,Z1894⟩,⟨(R u55 Z2826 55),(R Z5770 u117 117),(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4296 u115 115),(R Z7179 u95 95),(R u71 Z318 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2072,Z5466,Z2072,Z2072⟩,⟨(R u121 Z3048 121),(R (R Z5864 u115 115) u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4564,Z7576,Z493⟩,⟨Z1358,(R (R Z5047 u115 115) u117 117),Z1358,Z1358⟩,⟨Z2274,(R (R Z5562 u109 109) u117 117),Z2274,Z2274⟩,⟨Z3498,Z6272,Z3498,Z3498⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4762 u12 12) u76 76),Z7812,(R Z754 u95 95)⟩,⟨(R u65 Z1701 65),(R Z5174 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z5666 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,Z6704,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,Z6897,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z997 82),(R (R Z4852 u12 12) u76 76),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1951,(R Z5395 u109 109),Z1951,Z1951⟩,⟨(R u55 Z2885 55),Z5788,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4352 u115 115),(R Z7262 u95 95),(R u7 Z335 7)⟩,⟨Z1206,Z4953,Z1206,Z1206⟩,⟨Z2136,(R (R Z5484 u109 109) u117 117),Z2136,Z2136⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6000,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z602,(R Z4644 u109 109),Z7614,Z602⟩,⟨(R u28 Z1405 28),Z5089,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5591 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3550,(R Z6416 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4785 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1758,Z5209,Z1758,Z1758⟩,⟨(R u82 Z2599 82),(R Z5691 u100 100),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3858,Z6762,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u12 12) u76 76),Z6822,(R u1 Z15 1)⟩,⟨(R u82 Z897 82),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1817 u115 115),(R (R Z5288 u109 109) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2677,(R Z5725 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4172 u115 115),(R Z7007 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R (R Z4872 u12 12) u76 76) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5431 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z5827 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4420,Z7329,Z387⟩,⟨Z1232,Z4989,Z1232,Z1232⟩,⟨Z2217,(R Z5509 u100 100),Z2217,Z2217⟩,⟨Z3372,Z6092,Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z4733 u12 12) u76 76),Z7716,Z657⟩,⟨Z1560,(R Z5128 u100 100),Z1560,Z1560⟩,⟨Z2434,Z5624,Z2434,Z2434⟩,⟨Z3645,Z6516,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u12 12) u76 76),Z6858,(R u65 Z31 65)⟩,⟨(R u82 Z915 82),(R (R Z4824 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1834,Z5351,Z1834,Z1834⟩,⟨(R (R Z2715 u100 100) u115 115),(R Z5756 u115 115),(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩⟩,⟨⟨Z293,Z4252,Z7076,Z293⟩,⟨(R u82 Z1114 82),(R (R Z4888 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2044,(R Z5448 u100 100),Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R Z5846 u115 115),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z472,(R (R Z4484 u100 100) u109 109),(R Z7459 u95 95),Z472⟩,⟨(R u121 Z1280 121),(R Z5029 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5537 u115 115),Z2243,Z2243⟩,⟨Z3427,Z6208,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4749 u12 12) u76 76),(R Z7788 u95 95),(R u7 Z716 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5152 u115 115),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2472,(R Z5649 u117 117),Z2472,Z2472⟩,⟨Z3713,Z6636,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4038 u12 12) u76 76),Z6881,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u115 115),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5377 u115 115),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u55 Z2830 55),Z5776,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R u71 Z322 71),Z4308,(R Z7218 u95 95),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z4906,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u100 100),Z5470,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3069 u115 115),(R Z5869 u117 117),(R Z3069 u115 115),(R Z3069 u115 115)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4603 u115 115),(R Z7598 u95 95),(R Z518 u12 12)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5054,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2291 u76 76),Z5576,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3505,Z6300,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4766 u12 12) u76 76),Z7823,(R Z779 u12 12)⟩,⟨Z1712,Z5180,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R (R Z5672 u100 100) u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3795,Z6725,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4104 u115 115),Z6919,(R Z162 u12 12)⟩,⟨Z1003,(R (R Z4856 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1957,(R Z5399 u117 117),Z1957,Z1957⟩,⟨Z2916,(R Z5795 u109 109),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z339 7),Z4364,Z7268,(R u7 Z339 7)⟩,⟨Z1212,Z4960,Z1212,Z1212⟩,⟨Z2164,Z5488,Z2164,Z2164⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),Z6016,(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z618,Z4672,Z7623,Z618⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5097 u115 115),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5597 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3570,Z6432,Z3570,Z3570⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4789 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1762 u100 100),(R Z5231 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u55 Z2619 55),(R Z5695 u100 100),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3862,Z6774,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3991 u12 12) u76 76),Z6834,(R u65 Z19 65)⟩,⟨(R u82 Z903 82),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1822,Z5314,Z1822,Z1822⟩,⟨Z2681,(R Z5729 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4180,Z7029,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5435 u109 109),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2958 121),(R (R Z5831 u109 109) u115 115),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4452 u115 115),(R Z7366 u95 95),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z4995 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5515,Z2223,Z2223⟩,⟨Z3378,Z6120,Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z4737 u12 12) u76 76),Z7728,Z683⟩,⟨Z1574,(R Z5135 u100 100),Z1574,Z1574⟩,⟨(R Z2449 u109 109),(R (R Z5628 u109 109) u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3653,(R Z6576 u95 95),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4021 u12 12) u76 76),Z6863,Z35⟩,⟨Z922,(R (R Z4828 u12 12) u76 76),Z922,Z922⟩,⟨Z1838,(R Z5360 u100 100),Z1838,Z1838⟩,⟨(R u55 Z2735 55),(R Z5762 u109 109),(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨Z297,Z4262,Z7147,Z297⟩,⟨(R Z1126 u94 94),(R (R Z4892 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,(R Z5453 u100 100),Z2053,Z2053⟩,⟨(R u57 Z3029 57),(R Z5854 u115 115),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z484,(R (R Z4500 u100 100) u117 117),Z7472,Z484⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5033 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,Z5544,Z2248,Z2248⟩,⟨Z3446,Z6228,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4754 u12 12) u76 76),Z7798,(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5156,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z5654 u100 100),Z2489,Z2489⟩,⟨Z3754,Z6656,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4044 u12 12) u76 76),Z6888,(R u82 (R u65 Z71 65) 82)⟩,⟨Z977,(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),Z977,Z977⟩,⟨(R (R Z1922 u109 109) u117 117),Z5381,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2837 55),(R Z5780 u115 115),(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u71 Z327 71),Z4318,Z7224,(R u71 Z327 71)⟩,⟨Z1182,(R Z4913 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5475,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3105,Z5960,Z3105,Z3105⟩⟩,⟨⟨Z535,(R Z4628 u109 109),(R Z7603 u95 95),Z535⟩,⟨(R (R Z1392 u92 92) u95 95),Z5078,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u46 Z2297 46),(R Z5580 u115 115),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3522,Z6320,Z3522,Z3522⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),Z7830,(R Z784 u12 12)⟩,⟨Z1729,(R Z5185 u115 115),Z1729,Z1729⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),(R Z5679 u100 100),(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3825,Z6743,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4120,Z6928,(R Z166 u12 12)⟩,⟨(R u82 Z1012 82),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1966,Z5417,Z1966,Z1966⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z5810 u115 115),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4372,Z7275,(R u7 Z343 7)⟩,⟨Z1219,Z4966,Z1219,Z1219⟩,⟨(R Z2183 u110 110),Z5493,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3318,Z6032,Z3318,Z3318⟩⟩,⟨⟨Z626,(R (R Z4696 u115 115) u117 117),(R Z7634 u95 95),Z626⟩,⟨Z1461,(R Z5103 u100 100),Z1461,Z1461⟩,⟨Z2404,Z5605,Z2404,Z2404⟩,⟨Z3591,Z6452,Z3591,Z3591⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4793 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1773,(R Z5243 u117 117),Z1773,Z1773⟩,⟨Z2637,(R (R Z5700 u100 100) u115 115),Z2637,Z2637⟩,⟨Z3880,Z6791,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3999 u12 12) u76 76),(R Z6849 u95 95),(R u65 Z23 65)⟩,⟨(R u82 Z907 82),(R (R Z4813 u12 12) u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1826,Z5320,Z1826,Z1826⟩,⟨Z2685,(R Z5733 u115 115),Z2685,Z2685⟩⟩,⟨⟨Z268,Z4192,Z7046,Z268⟩,⟨Z1079,(R (R (R Z4880 u12 12) u76 76) u109 109),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5439 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z5835 u109 109),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4460,Z7375,(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5008 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z5519,Z2233,Z2233⟩,⟨Z3385,Z6148,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4741 u12 12) u76 76),(R Z7773 u95 95),(R (R Z702 u94 94) u110 110)⟩,⟨Z1606,(R Z5140 u109 109),Z1606,Z1606⟩,⟨(R Z2453 u109 109),Z5636,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3665,(R Z6592 u95 95),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4026 u12 12) u76 76),Z6867,(R u1 Z40 1)⟩,⟨Z942,(R (R Z4832 u12 12) u76 76),Z942,Z942⟩,⟨Z1879,Z5366,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z5766 u109 109),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4280,Z7156,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,Z5458,Z2059,Z2059⟩,⟨(R u57 Z3033 57),(R Z5858 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4516,(R Z7569 u95 95),(R Z488 u76 76)⟩,⟨(R u28 Z1346 28),Z5039,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2256,Z5558,Z2256,Z2256⟩,⟨Z3470,Z6252,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4758 u12 12) u76 76),Z7806,(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R (R Z5168 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5661 u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3775,Z6680,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,Z6893,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u46 Z1926 46),(R Z5390 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u55 Z2850 55),(R Z5784 u117 117),(R u55 Z2850 55),(R u55 Z2850 55)⟩⟩,⟨⟨(R u71 Z331 71),Z4334,Z7244,(R u71 Z331 71)⟩,⟨Z1197,Z4937,Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3123 u92 92) u128 128),Z5980,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4633 u109 109) u117 117),Z7609,(R Z543 u76 76)⟩,⟨(R u28 Z1398 28),(R Z5084 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5585,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,Z6340,Z3534,Z3534⟩⟩,⟨⟨Z798,(R (R (R Z4780 u12 12) u76 76) u117 117),Z7844,Z798⟩,⟨Z1744,Z5191,Z1744,Z1744⟩,⟨(R u82 Z2590 82),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3831,Z6757,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4136,Z6940,(R Z190 u100 100)⟩,⟨Z1025,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1025,Z1025⟩,⟨(R Z1974 u110 110),Z5421,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2930 u128 128),(R (R Z5819 u109 109) u117 117),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4396,Z7288,(R u71 Z363 71)⟩,⟨Z1224,(R Z4975 u117 117),Z1224,Z1224⟩,⟨(R Z2188 u110 110),Z5498,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3326,Z6052,Z3326,Z3326⟩⟩,⟨⟨(R Z647 u109 109),(R Z4707 u115 115),Z7665,(R Z647 u109 109)⟩,⟨Z1490,Z5117,Z1490,Z1490⟩,⟨Z2418,Z5610,Z2418,Z2418⟩,⟨Z3610,Z6472,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4797 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5269 u109 109),Z1789,Z1789⟩,⟨Z2669,(R (R Z5704 u100 100) u117 117),Z2669,Z2669⟩,⟨Z3886,Z6810,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39792 ok39792)
