import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 12214845494) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 1130496975293464602) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726061) (lf 909811794104107034) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 1008923973604081750) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1130507971886301232) (lf 13758931085) (lf 13758931085)) (node (lf 8121147479) (lf 7453340386469849055280) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 1035951069798908000) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959840787) (lf 1053954471447314508) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 855758701897170952) (lf 53332287348809) (lf 53332287348809)) (lf 3195149)) (node (node (lf 88521223397517) (lf 9150548925446248644652) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1130525561388253192) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 738671708655091732) (lf 6913024067) (lf 6913024067)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 112162668904506) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 1130504672277626912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 855771896036704288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046280383705464964) (lf 954857689203769388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 128657893703776) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101141137) (lf 134702523285560) (lf 15101141137) (lf 15101141137)) (node (lf 8121032761) (lf 101162049798200) (lf 8121032761) (lf 8121032761))) (node (node (lf 6641530511650192507012) (lf 810733703289798684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112869908) (lf 9150566962934502342742) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 4228128799) (lf 8264961099116549947444) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150620029098) (lf 1130504670935449612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1603336999258325028) (lf 8781559987581718446100) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 9150593969139103825978) (lf 12416589989) (lf 12416589989)) (node (lf 12101532535098123517960) (lf 1130504672546062372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175194349) (lf 7453367401470543560740) (lf 16175194349) (lf 16175194349))) (node (node (lf 11678122122) (lf 13691453516) (lf 11678122122) (lf 11678122122)) (node (lf 7449468967) (lf 16107159664) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 134703328591940) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 1071978764487606360) (lf 2007261) (lf 2007261))) (node (node (lf 87971199090824) (lf 9150593952646429409308) (lf 87971199090824) (lf 87971199090824)) (node (lf 65424767508519) (lf 8634112179761805312100) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803997) (lf 720652912099065868) (lf 14832803997) (lf 14832803997)) (lf 3293473)) (node (node (lf 123705863938193) (lf 12080627764) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732412989545260630046) (lf 1130504671472320532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911015) (lf 909823886718533654) (lf 16040911015) (lf 16040911015)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 14362435670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 116561923440716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314784459) (lf 134701315194918) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 91266445148198) (lf 2023651) (lf 2023651))) (node (node (lf 1319057) (lf 1117004867975446604) (lf 1319057) (lf 1319057)) (node (lf 1369155862660497452) (lf 1008916276150272072) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510330671253) (lf 74772696449032) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 120409073885339) (lf 116559775957036) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986675685277862) (lf 1117024657439916144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123160269373654) (lf 882782498684698636) (lf 123160269373654) (lf 123160269373654)) (lf 3440941)) (node (node (lf 12013838499) (lf 102266795671606) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 137999849668630) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 7453223280784909303834) (lf 1925227) (lf 1925227)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 9150548930943806783542) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1130511268944838682) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 999883786651680794) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 119856096591962) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 125358687682646) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 134701986283568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 909823888732012592) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 1080989265095950436) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 963886876946251860) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 909801897425715208) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 103914654638221) (lf 9150593961442522431532) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 765693306419363860) (lf 15369789603) (lf 15369789603)) (lf 3359035))) (node (node (node (lf 873787397950750852) (lf 102264783069242) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282355879) (lf 123157785346106) (lf 12282355879) (lf 12282355879)) (node (lf 15503909059) (lf 1103492970118201376) (lf 15503909059) (lf 15503909059)) (node (lf 132507192090855) (lf 909815091565248544) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253969) (lf 94568201568300) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 128658162139236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123158994157712) (lf 1103492972131467326) (lf 123158994157712) (lf 123158994157712)) (node (lf 16712122612) (lf 882809987549134910) (lf 16712122612) (lf 16712122612))) (node (node (lf 7822230220957683957892) (lf 109961632350236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 8855473103149164445786) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 7453151215494289850380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 6375596059) (lf 9150422829054728552500) (lf 6375596059) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 134699570364428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820260004) (lf 855768595756695574) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490121))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1053944575842664506) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 134701180977188) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 7453250308979743342630) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 15033630816) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 138002266128458) (lf 14430134467) (lf 14430134467)) (lf 1810621)) (node (node (lf 828750302635262088) (lf 9150638988642703196188) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 65424633159703) (lf 1053967665586847844) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034767) (lf 747674509863337996) (lf 53332690034767) (lf 53332690034767)) (lf 3162407)) (node (node (lf 123156108116120) (lf 9150566944242804670516) (lf 123156108116120) (lf 123156108116120)) (node (lf 105015844192430) (lf 1103492969312894996) (lf 105015844192430) (lf 105015844192430)) (node (lf 66527500755045) (lf 909831583300042774) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 10268778629) (lf 15704612970) (lf 10268778629) (lf 10268778629)) (node (lf 102815948431523) (lf 125358016593996) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173263995018) (lf 1103478677137915946) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2056403) (lf 7231979454286396899370) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1035944472729141332) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8855473093253559795784) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 720650713075810312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 981886983818403978) (lf 125355869110316) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 66524279136309) (lf 137997836271624) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967062742) (lf 76972793987084) (lf 14967062742) (lf 14967062742)) (lf 3178801)) (node (node (lf 15235080355) (lf 837769594705231926) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 138001460477974) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 7453250302382673575962) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 8634112154473037873206) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 134700510019610) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 747685504979615776) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 1117021359777448042) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 14362329174) (lf 103915460059301) (lf 103915460059301)) (node (lf 1504262754990153802) (lf 138000521297968) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 16712130775) (lf 999895881279586352) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525703317) (lf 1080992563630833770) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 1008922873220038740) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 74773770731528) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 9150620983040286703660) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814629402) (lf 1130491476795719692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442819) (lf 7453340371076686266388) (lf 15772442819) (lf 15772442819)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (node (lf 15436792008) (lf 1130525562998865952) (lf 15436792008) (lf 15436792008)) (node (lf 131957436268774) (lf 999887085186564128) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 253959) (lf 98966248079412) (lf 253959) (lf 253959)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1130525565012131902) (lf 5839167571) (lf 5839167571)) (node (lf 16712106168) (lf 104460584681534) (lf 16712106168) (lf 16712106168))) (node (node (lf 10256777044238822162438) (lf 125354795368476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 9150666044325327929434) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305051) (lf 8781316788803793485836) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 137998641578004) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 909815090625380374) (lf 1892455) (lf 1892455)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 12483387450) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 116561655005256) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829174300739) (lf 1130534359360454692) (lf 58829174300739) (lf 58829174300739)) (node (lf 679987) (lf 7453340380972290916390) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 16644243576) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9150539933640156676168) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 138003608305758) (lf 1744981) (lf 1744981)) (lf 8523604031)) (node (node (lf 50031738740763) (lf 9150395803058917769260) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 8855491124144743727206) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 792710506137124876) (lf 52232909938767) (lf 52232909938767)) (lf 3309863)) (node (node (lf 2617548835) (lf 9150593965840568942644) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 1130525562193559572) (lf 105015844192430) (lf 105015844192430)) (node (lf 66527500755017) (lf 107758045659158) (lf 66527500755017) (lf 66527500755017)) (lf 3490139))) (node (node (node (lf 900803498022609028) (lf 16643981323) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 129205167055019) (lf 13691240524) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098199620) (lf 1103492970789290026) (lf 182524098199620) (lf 182524098199620)) (node (lf 1728691) (lf 882798991359115306) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1008923974476496982) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 1080973870188331080) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 7453250292487068925960) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 18143888236565) (lf 11543756844) (lf 18143888236565) (lf 18143888236565)) (node (lf 171531867463732) (lf 1130496974085505032) (lf 171531867463732) (lf 171531867463732)) (node (lf 15101321377) (lf 81369766215700) (lf 15101321377) (lf 15101321377)) (lf 3309873)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 16442392598) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224444023324234498250) (lf 7453313352777456877594) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 1053942376819408950) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1130493677161185312) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 792721501253402656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 1116978479696379932) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 136354072559706) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079629) (lf 1103492971728814136) (lf 16175079629) (lf 16175079629)) (node (lf 16577650871) (lf 909828285704781880) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 131951596912752) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579237) (lf 9150639019429028773972) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558297154224209946) (lf 5903624713299868942348) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326229)) (node (node (lf 8117414155484147122316) (lf 9150666019036560490540) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 1103475376589717516) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139264581) (lf 882786897804951572) (lf 57731139264581) (lf 57731139264581)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 8412670162993851039802) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 1103475378200330276) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344877742) (lf 792723700276658212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81605370723245044590002182) (lf 954865385785163834) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1103492972534120516) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 1071964470836396100) (lf 2056429) (lf 2056429))) (node (node (lf 101715631349909) (lf 10470015004) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 1026943868799320160) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 7453178237092054122508) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 126455917625396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 909818389160312854) (lf 16040911075) (lf 16040911075)) (lf 3375445))) (node (node (node (lf 188423) (lf 1116994971498381370) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1130507971215212582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 8191264187117543702566) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 1026930676404617288) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 9150548940839411433544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 630578720528236552) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1040481)) (node (node (lf 85232590957988797898440714) (lf 8043618180232095678508) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135802505322663) (lf 1117019159881777254) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 7231979437793722482700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244331)) (node (node (lf 3422904355) (lf 9150639001836842729524) (lf 3422904355) (lf 3422904355)) (node (lf 1614019) (lf 1130534358286712852) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 122052099637270) (lf 66528037642313) (lf 66528037642313)) (lf 3277151))) (node (node (node (lf 614411) (lf 963886877818667092) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 125358553464916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980237) (lf 134701583761450) (lf 13758980237) (lf 13758980237)) (node (lf 2007253) (lf 8781559999676346351658) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 1053962169773539418) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 981896877409255500) (lf 1466419) (lf 1466419)) (node (lf 135254830145746) (lf 7453313342881852227592) (lf 135254830145746) (lf 135254830145746)) (lf 3227913)) (node (node (lf 1279039888305635348) (lf 8634031084182186917932) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639129) (lf 1103489669972656136) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 6272613642368306118676) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 10773348923200854310916) (lf 126456051843126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 138004682096662) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444022773874507946) (lf 8191210137324945391642) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 7896107283534492270646) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1130500273828397082) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 8781559990880253329434) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 1117010364661170262) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 14228111444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1130511270421233712) (lf 14832738445) (lf 14832738445)) (node (lf 8121147447) (lf 7453367408067613327408) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 1117015863091724384) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 8265105231896812109908) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 855758702970912776) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 103914654638235) (lf 8412697176895033917484) (lf 103914654638235) (lf 103914654638235)) (node (lf 136901614280857) (lf 134699302060040) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504023779) (lf 7453232284685629177876) (lf 15504023779) (lf 15504023779)) (lf 3227961))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 116560715481146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 1130507970812559392) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110621361578709332567834670) (lf 7453367399271520305184) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7527046286980976582794) (lf 963864888458526764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 131956428636256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174882961) (lf 138001058168888) (lf 16174882961) (lf 16174882961)) (node (lf 8120901689) (lf 1071957873766629432) (lf 8120901689) (lf 8120901689))) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 9150593984532266614870) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 6789068428839538032652) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 6375612447) (lf 9150404814656219037748) (lf 6375612447) (lf 6375612447)) (node (lf 9224227824150620029082) (lf 1130507969470382092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1603338648727093284) (lf 999880487445659668) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 981883684142137396) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 1008908579568877626) (lf 11879620745) (lf 11879620745)) (node (lf 1646789) (lf 1130507971080994852) (lf 1646789) (lf 1646789)) (node (lf 16175194289) (lf 909817290588504100) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 14228324436) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 16644030584) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1130534361507938372) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 101165808427156) (lf 1008892086894460956) (lf 101165808427156) (lf 101165808427156)) (node (lf 65424767508503) (lf 8855473108646722584676) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832738461) (lf 7453223273088327909388) (lf 14832738461) (lf 14832738461)) (lf 3195173)) (node (node (lf 123705863905425) (lf 9150485879449511854132) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732696719070832476190) (lf 1103486372243030036) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16577781927) (lf 96762929217558) (lf 16577781927) (lf 16577781927)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 14630871130) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 117661435084876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 1130525563401519142) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 7453277332776530870314) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 963886878691082324) (lf 1450129) (lf 1450129)) (node (lf 11216124826914795126800) (lf 8486529204579442917448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098999269653364932) (lf 7453178234893030866952) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3187075)) (node (node (lf 120409073868947) (lf 117659287601196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287311014) (lf 1130480481410842632) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123160269373654) (lf 909804096448970764) (lf 123160269373654) (lf 123160269373654)) (lf 3457325)) (node (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 138000118136854) (lf 1728707) (lf 1728707)) (node (lf 61030076604459) (lf 738675007189975066) (lf 61030076604459) (lf 61030076604459)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 8634058111277509328950) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 1103492969715548186) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 7453223284083444187168) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 128657222615126) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 138000521166896) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8781560002974881234992) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 1117018062114979940) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 981901275455766612) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 8191264170624869285896) (lf 66526426865737) (lf 66526426865737)) (lf 3211535)) (node (node (lf 121506840682637) (lf 9150611975841031946284) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576050203) (lf 1130484879725854732) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 7453277320681902964756) (lf 15772475619) (lf 15772475619)) (lf 3391803))) (node (node (node (lf 1089541) (lf 1245323) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 14362935490) (lf 1130514567882424352) (lf 14362935490) (lf 14362935490)) (node (lf 132507192090799) (lf 909815092638990368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 837768496938434612) (lf 385041) (lf 385041)) (node (lf 8707709974640019669132) (lf 131956697071716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955087179920) (lf 1130514569895690302) (lf 131955087179920) (lf 131955087179920)) (node (lf 136905708437688) (lf 909831584239665214) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7822230220957885309060) (lf 117658213859356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 1035947769519194202) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 666609716570521612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 4228112407) (lf 109963242962996) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 137998105247756) (lf 12685107381) (lf 12685107381)) (node (lf 1099004218327990436) (lf 909811792090447894) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 1080966173606936634) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1130525563267301412) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 765703202024013862) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 15436284006) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 8412670170690432434248) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1130534361910591562) (lf 14430134419) (lf 14430134419)) (lf 1126034063100707004)) (node (node (lf 1269787) (lf 9150666010240467468316) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 9150666049822886068324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 7453250294686092181516) (lf 69825498701915) (lf 69825498701915)) (lf 3211559)) (node (node (lf 123156108116112) (lf 981883683269722164) (lf 123156108116112) (lf 123156108116112)) (node (lf 12819316918) (lf 1130514567077117972) (lf 12819316918) (lf 12819316918)) (node (lf 57731273498697) (lf 104459510726678) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 13490004101) (lf 16107044871) (lf 13490004101) (lf 13490004101)) (node (lf 129204227498147) (lf 128656551526476) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 1130500274902138922) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056371) (lf 7453340383171314171946) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1117009266021957716) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 9150620998433449492552) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653250196) (lf 7453223270889304653832) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675)) (node (node (lf 8043618171440365453450) (lf 128654404042796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 171527639580724) (lf 1130488177992351752) (lf 171527639580724) (lf 171527639580724)) (node (lf 1843297) (lf 1071933684510818316) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 134703328296982) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 765696604954247194) (lf 131407411962027) (lf 131407411962027)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 8855473083357955145782) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 137999044902938) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929895) (lf 7453250305681208459296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 837755302798901276) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101173961) (lf 1130534360165761072) (lf 15101173961) (lf 15101173961)) (node (lf 16712130743) (lf 7453340390867895566392) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 1117021360649863274) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 999873891047030792) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 1035922480751755308) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814563866) (lf 1103472078054785036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442787) (lf 855765298966937620) (lf 15772442787) (lf 15772442787)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 1053928084040663068) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 136351925076026) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15436792002) (lf 137999447556128) (lf 15436792002) (lf 15436792002)) (node (lf 1080995317913796782) (lf 7453232293481722200100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 385055) (lf 837769596450062390) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 134702925938750) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 999903577860980798) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 128653330300956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 1080983765792981082) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853205) (lf 909804095509020684) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 1297054836638056464) (lf 119858847760436) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12685058205) (lf 1130491477332590612) (lf 12685058205) (lf 12685058205)) (node (lf 57731273482279) (lf 87966836064278) (lf 57731273482279) (lf 57731273482279)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 101166882259080) (lf 117661166649416) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979639883) (lf 1130496976098770982) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 8191210143922015158310) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 1245310) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 954873080621727816) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 1130534363252768862) (lf 48933972369429) (lf 48933972369429)) (lf 69826438225983)) (node (node (lf 85231410240267290920763402) (lf 100067101294636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 9150639029324633423974) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 7453313345080875483148) (lf 69825364451415) (lf 69825364451415)) (lf 3326247)) (node (node (lf 2885984291) (lf 1008905281033994292) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 134700107366420) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 111056580591638) (lf 66528037642341) (lf 66528037642341)) (lf 3539291))) (node (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 117661971955796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1130514568553513002) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056518695862450) (lf 909820589123387434) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1117010365533585494) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1117002667207360584) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315822162) (lf 765686709349597192) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3383707)) (node (node (lf 18143888236557) (lf 9150485875051465343020) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 1130500272620437512) (lf 12416639157) (lf 12416639157)) (node (lf 15101304993) (lf 6272586620770541846548) (lf 15101304993) (lf 15101304993)) (lf 3375413)) (node (node (lf 55528894275619) (lf 119858981978166) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 16845045782) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234498218) (lf 828746999737548826) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1080963974583681078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1130494776672829472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856897103) (lf 7453313356075991760928) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552966797) (lf 85772108546076) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 14630764634) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101173905) (lf 1130514569493037112) (lf 15101173905) (lf 15101173905)) (node (lf 1117028512710705334) (lf 909828286778523704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525670533) (lf 136349643423864) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579221) (lf 9150666041026793046100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558295504352788506) (lf 6051198665889813790732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 1080958477025542188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399648923) (lf 1130496974353940492) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 909808494495481876) (lf 57731139018789) (lf 57731139018789)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 11543085063) (lf 2483200005) (lf 2483200005)) (node (lf 12416589991) (lf 9150539925943575281722) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1130496975964553252) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 7453313358275015016484) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1053944577587494970) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 1130514570298343492) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 1071964470836527172) (lf 2056413) (lf 2056413))) (node (node (lf 101715094446217) (lf 9150503880653881835548) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 9150639026026098540640) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305037) (lf 693631314334793740) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 1297089471455674384) (lf 128654940913716) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 34638576148511) (lf 1130496974890811412) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143526567) (lf 91265370996758) (lf 131407143526567) (lf 131407143526567)) (lf 3391829))) (node (node (node (lf 319495) (lf 102263910547514) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 131954818023496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1103489671985922086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 909818391173873702) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 1080973871933161544) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 963880279876485192) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 7453151213295266594824) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991345)) (node (node (lf 85232590957989897410068490) (lf 8633913990591875072044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855785096552530086) (lf 9150666053121420951658) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 105785658228184424395685918) (lf 7453340366678639755276) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260715)) (node (node (lf 6644129827) (lf 9150666023434607001652) (lf 6644129827) (lf 6644129827)) (node (lf 13624713411) (lf 137999044263958) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960349040712) (lf 6272613645666841002010) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3318163))) (node (node (node (lf 1155211) (lf 981901276328181844) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 126458065109076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 138000118644778) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 999892582073565226) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 1117012564556841050) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 9150611993433217990732) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 828737104132898824) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 1279038238836817932) (lf 9150539918246993887276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622839) (lf 1103492968507588616) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 7453205263087864905748) (lf 7181475939) (lf 7181475939)) (lf 3506485)) (node (node (lf 10773348927598900822020) (lf 128655075131446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 1130491477735243802) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177963) (lf 7453367395972985421850) (lf 16175177963) (lf 16175177963)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8265042165009354391606) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1130504671874973722) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 999883785980543002) (lf 16175177933) (lf 16175177933))) (node (node (lf 24740152582149) (lf 1053962168901124186) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 119861129461846) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1103492971191943216) (lf 15906480269) (lf 15906480269)) (node (lf 8523800663) (lf 882802289893998640) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 123155503890528) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 8634040113371674230868) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 7453367386077380771848) (lf 66526426882121) (lf 66526426882121)) (lf 3260685)) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 137997836943368) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 747678907909849108) (lf 15772459235) (lf 15772459235)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 117660227125306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052547) (lf 1103489671583268896) (lf 14430052547) (lf 14430052547)) (node (lf 110620845065368920025317422) (lf 882793493800976416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 1053936881006100524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079569) (lf 1103489673596534846) (lf 16175079569) (lf 16175079569)) (node (lf 66527500640313) (lf 7453367415764194721854) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7822230220957885309074) (lf 102265050841116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387139475112755220) (lf 1035945570495938646) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120410684874907) (lf 7010429357724455305228) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (node (lf 9224227824150619963546) (lf 1103489670241091596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 125909316706469) (lf 81370840498196) (lf 125909316706469) (lf 125909316706469)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 1116991672963498036) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 9150611983537613340730) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1103492970386636836) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 909817291662245924) (lf 16175177905) (lf 16175177905))) (node (node (lf 1140957193) (lf 14362542166) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 9150503904843137646664) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 138002265997386) (lf 14295916691) (lf 14295916691)) (lf 1941725)) (node (node (lf 101165338624136) (lf 9150611967044938924060) (lf 101165338624136) (lf 101165338624136)) (node (lf 30239992635415) (lf 9150621013826612281444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 738667310608580620) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 88521156264080) (lf 9150503893848021368884) (lf 88521156264080) (lf 88521156264080)) (node (lf 96114251522628260181950494) (lf 1130507970007253012) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108016365720846502) (lf 909828284765110294) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424599))) (node (node (node (lf 1188989884648439812) (lf 15301959780) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 137999850209318) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 792726998811541546) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1008922874964869204) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8855464086054305038408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098999269653364884) (lf 693629115311538184) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 837755303000948874) (lf 119858310889516) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1107989974220161190) (lf 1103463281693196296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212570) (lf 909804097522712588) (lf 15034212570) (lf 15034212570)) (lf 3506477)) (node (node (lf 11476983971) (lf 8633913996089433210934) (lf 11476983971) (lf 11476983971)) (node (lf 1859779) (lf 138000520839190) (lf 1859779) (lf 1859779)) (node (lf 1630363545429098570) (lf 7453232287984164061210) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 9150566945342316298294) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 1130514567479771162) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906480301) (lf 738678305724858400) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136196747268) (lf 123154631475296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511147) (lf 131955757547606) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1130525564072607792) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 999895880608448560) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 1080990364607578214) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388643) (lf 8634085149367948017748) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 8781559980984648679432) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 103914386137229) (lf 8634112148975479734316) (lf 103914386137229) (lf 103914386137229)) (node (lf 32439015923739) (lf 137998104707084) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 792714904183635988) (lf 15504007363) (lf 15504007363)) (lf 3440955))) (node (node (node (lf 872488965) (lf 126454038880358) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 126456320278586) (lf 15503646887) (lf 15503646887)) (node (lf 15436677314) (lf 134700912541728) (lf 15436677314) (lf 15436677314)) (node (lf 132507192058031) (lf 8781559994178788212768) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 12080840756) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 136354743648356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429357200) (lf 134702925807678) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905708437688) (lf 909831585313407038) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256632915856606773254) (lf 119857237147676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 8855491117547673960538) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224362949183415074970) (lf 8191020978444014092300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 6375596055) (lf 112162266251316) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 1130525561656688652) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 84668301131798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 12214951990) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 1116994970625966138) (lf 96768164659336) (lf 96768164659336)) (node (lf 50032947060803) (lf 134701181108260) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 7453277330577507614758) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 15704719466) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 8634031099575349706824) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 16442523736) (lf 14698569923) (lf 14698569923)) (lf 8523735135)) (node (node (lf 50029725442067) (lf 1080949680932519964) (lf 50029725442067) (lf 50029725442067)) (node (lf 93696104730989123407855638) (lf 1080989263351119972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690001999) (lf 765688908372852748) (lf 53332690001999) (lf 53332690001999)) (lf 3227943)) (node (node (lf 123156108083344) (lf 8412724202890844700724) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819316910) (lf 134700107235348) (lf 12819316910) (lf 12819316910)) (node (lf 66528037642343) (lf 999903577189629974) (lf 66528037642343) (lf 66528037642343)) (lf 3440987))) (node (node (node (lf 10268844169) (lf 16107266160) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 131955086458956) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173196812426) (lf 1130504672948715562) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859795) (lf 855777393594843178) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 116558434123860) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 9150639012831959007304) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 738665111585325064) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 981886983751221386) (lf 131952938975276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1405189058262908980) (lf 1130491476527284232) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332690018337) (lf 999876090070286348) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 15235113123) (lf 112162400469046) (lf 15235113123) (lf 15235113123)) (node (lf 42336097181763) (lf 134703730999318) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407411765419) (lf 7453277323980437848090) (lf 131407411765419) (lf 131407411765419)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 1035927978309894198) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1130534358689366042) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574827) (lf 765699903489130528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049477) (lf 10470227996) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 128657491050586) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174915785) (lf 1130507972423172152) (lf 16174915785) (lf 16174915785)) (node (lf 16577781975) (lf 8191210153817619808312) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 128653062029418) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 9150621005030519259220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275530) (lf 666609712141336588) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157)) (node (node (lf 8117414157133615939732) (lf 8855491092258906521644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414162721943142426) (lf 1130493675819008012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8634112179769926238370) (lf 7453367392674450538516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162431))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 12483280954) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1130534359092019232) (lf 1646665) (lf 1646665)) (node (lf 131957436268718) (lf 7453250307880231714852) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 647199) (lf 12215058486) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 138001460822078) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 999906875724726340) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 131951865233436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 1117012562812010586) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 76971719704588) (lf 14832853197) (lf 14832853197)) (lf 3473693)) (node (node (lf 10625756950164884652048) (lf 123157382692916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12684992669) (lf 1103472078591655956) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 909817289648668694) (lf 61029942616103) (lf 61029942616103)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 981886982677020730) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1130500274633703462) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 7453367402570055188518) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 954873082366558280) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8265105225299742343240) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (lf 1040505)) (node (node (lf 85232590831888008332066826) (lf 819749698637578284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 9150666050922397696102) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 828739303156154380) (lf 69825364451407) (lf 69825364451407)) (lf 3162411)) (node (node (lf 2886000675) (lf 9150611980239078457396) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 137998642249748) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 111057654333462) (lf 62129454227529) (lf 62129454227529)) (lf 3211615))) (node (node (node (lf 221195) (lf 1138814) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 119860995244116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098150412) (lf 138000118513706) (lf 182524098150412) (lf 182524098150412)) (node (lf 2040053) (lf 8191264189316566958122) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 117657945751638) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 9150539935839179931724) (lf 16174686353) (lf 16174686353)) (node (lf 14967038163) (lf 7453277314084833198088) (lf 14967038163) (lf 14967038163)) (lf 3178761)) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107974297) (lf 1130504670667014152) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095008) (lf 7453178241490100633620) (lf 123709958095008) (lf 123709958095008)) (lf 3391797)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 138003608223766) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224444023324234301610) (lf 7453340374375221149722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441003)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1116992771602710582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 1130496975696117792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574799) (lf 828750298272432160) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 11543969836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174915729) (lf 134702523154488) (lf 16174915729) (lf 16174915729)) (node (lf 2039929) (lf 8781560007372927746104) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 9150359765465805717532) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 1080980467258097748) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 6124985642184786214924) (lf 121510733439179) (lf 121510733439179)) (lf 3211543)) (node (node (lf 2214846491) (lf 1116987274044571692) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 1103478675124649996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339076) (lf 8191264177221939052564) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 8634058113476532584506) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745161) (lf 1103478676735262756) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 828752497295687716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 1116994972370796602) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 15704506474) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 134703328460868) (lf 6107586579) (lf 6107586579)) (node (lf 2056381) (lf 999910174259609674) (lf 2056381) (lf 2056381))) (node (node (lf 101715631349897) (lf 9150539909450900865052) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638441930775) (lf 9150666047623862812768) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101304989) (lf 6272613637970259607564) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 88521223381137) (lf 131953475846196) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823216705591) (lf 1103478675661520916) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 909820588183601174) (lf 15504007335) (lf 15504007335)) (lf 3424597))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1103492970520854566) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 8781559997477323096102) (lf 2007219) (lf 2007219))) (node (node (lf 1187977) (lf 1117002668952191048) (lf 1187977) (lf 1187977)) (node (lf 62125695672337) (lf 8634085142770878251080) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522401300) (lf 666607517547266056) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991329)) (node (node (lf 102814874558611) (lf 837764097147093036) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 1080992561886003306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 855760900920426508) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309867)) (node (node (lf 11208532131) (lf 1080962875072053300) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 137999446966294) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757368004680) (lf 7453205266386399789082) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342687))) (node (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 128657088397396) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1130534359763107882) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 93465468403754) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836931262867980292) (lf 119856969007194) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 9150621000632472748108) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 7231979435594699227144) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 1279039888305586188) (lf 954857687458938924) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136901614297241) (lf 1130514566271811592) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806339) (lf 720657310145576980) (lf 6778806339) (lf 6778806339)) (lf 3522869)) (node (node (lf 11611185315) (lf 131953610063926) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115943860034904068) (lf 1130493676758532122) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906726117) (lf 882790196339834906) (lf 15906726117) (lf 15906726117)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 8265105215404137693238) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1130507970409906202) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 1071941381092212762) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 1117012563684425818) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 123159664394326) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 1130514568956166192) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 909823887658270768) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 1035953268822163556) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 9150548947436481200212) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 882780299661443080) (lf 53332287332425) (lf 53332287332425)) (lf 3293453)) (node (node (lf 88521223348365) (lf 981879285223211052) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116994424628740248) (lf 1130534357481406472) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3309881))) (node (node (node (lf 1597603) (lf 85772108652572) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 119859250413626) (lf 12282290339) (lf 12282290339)) (node (lf 15503909065) (lf 1130511269347491872) (lf 15503909065) (lf 15503909065)) (node (lf 110621361578709332299202606) (lf 882793494874718240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 139275) (lf 1116987275789402156) (lf 139275) (lf 139275)) (node (lf 8707655931444491223180) (lf 15033417824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131956429390024) (lf 1130511271360757822) (lf 131956429390024) (lf 131956429390024)) (node (lf 13872496543862660726840) (lf 882809986475393086) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7822230218758660702340) (lf 8043618171436002656284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 1117010363788755030) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 7231790286609372577804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 4228112411) (lf 8264979113515059462196) (lf 4228112411) (lf 4228112411)) (node (lf 9224218816401005428890) (lf 1130514566540247052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099008066820260036) (lf 1071938082557329428) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 837769590141796359) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 8855473085556978401338) (lf 12416589961) (lf 12416589961)) (node (lf 1646729) (lf 1130514568150859812) (lf 1646729) (lf 1646729)) (node (lf 132507124990128) (lf 999889283538681892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731789) (lf 14630977626) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 7896161336625625464904) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1130525565817438282) (lf 14698602707) (lf 14698602707)) (lf 1941693)) (node (node (lf 101165808427144) (lf 9150620974244193681436) (lf 101165808427144) (lf 101165808427144)) (node (lf 34638307581975) (lf 9150639028225121796196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 7453232280287582666764) (lf 53332690034775) (lf 53332690034775)) (lf 3309861)) (node (node (lf 1008894837687255184) (lf 954862085505450036) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015911309487) (lf 1103489670777962516) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454243941) (lf 101160975794198) (lf 62129454243941) (lf 62129454243941)) (lf 3211609))) (node (node (node (lf 1188989885118226438) (lf 15704342535) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129204361732267) (lf 123158993305676) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053954476615417994) (lf 1130534359494672422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2056419) (lf 7453313361573549899818) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 1026937273474383956) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497424) (lf 9150611991234194735176) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098995421161226388) (lf 7453205256490795139080) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 981870491076804746) (lf 123156845821996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515577) (lf 1130484879457419272) (lf 1515577) (lf 1515577)) (node (lf 15034212566) (lf 999876089399148556) (lf 15034212566) (lf 15034212566)) (lf 3522861)) (node (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 138001057775638) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 747682206444732442) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 981884782781349942) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 1130525562596212762) (lf 117111478853765) (lf 117111478853765)) (node (lf 8855504637150434525356) (lf 7453232291282698944544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95117487743109) (lf 1117018061242564708) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 134701986414640) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 96764003287088) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 1117019161626607718) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498068) (lf 999873890375893000) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3260687)) (node (node (lf 121506572181645) (lf 8855473077860397006892) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814629418) (lf 1130488178260787212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 7453313349478921994260) (lf 15504007331) (lf 15504007331)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 136349643530360) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 128655343566906) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200129730) (lf 137999447425056) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407411994799) (lf 1071944679627096096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253963) (lf 1116991673835913268) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 15301853284) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 138001460691006) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 999903577189843006) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256777031044682629126) (lf 123155772080156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 1053962168028708954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 666609717644263436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 1130534357749841932) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820014244) (lf 999883785980035094) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 112163608428616) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979623499) (lf 137999715991588) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 7453313359374526644262) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 16107372656) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8855392028460266979400) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 138004682096728) (lf 14698569875) (lf 14698569875)) (lf 8523735103)) (node (node (lf 50031738724379) (lf 1116978477951549468) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 1117018060370149476) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701911) (lf 7453277316283856453644) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 1335331) (lf 8634085131775761973300) (lf 1335331) (lf 1335331)) (node (lf 12819284142) (lf 1103503964429336596) (lf 12819284142) (lf 12819284142)) (node (lf 62129454243913) (lf 909834881834975254) (lf 62129454243913) (lf 62129454243913)) (lf 3473755))) (node (node (node (lf 13490135177) (lf 16643981319) (lf 13490135177) (lf 13490135177)) (node (lf 129204361715875) (lf 136353133035596) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 1130507971483648042) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7453367404769078444074) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 981902376712224854) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 9150666034429723279432) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587159) (lf 7453232278088559411208) (lf 48934106587159) (lf 48934106587159)) (lf 3293443)) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 171531867463734) (lf 1130494775062216712) (lf 171531867463734) (lf 171531867463734)) (node (lf 15101321437) (lf 909808493555531796) (lf 15101321437) (lf 15101321437)) (lf 3260721)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 138002265882646) (lf 55530505150531) (lf 55530505150531)) (node (lf 129207851638955) (lf 792718202718519322) (lf 129207851638955) (lf 129207851638955)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8855491097756464660534) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1103472079396962336) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929871) (lf 7453277327278972731424) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112710479093893) (lf 1080949682677350428) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 131956025983066) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758963857) (lf 1103489673193881656) (lf 13758963857) (lf 13758963857)) (node (lf 16577781943) (lf 7453367412465659838520) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 1117024659184746608) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8855491114249139077204) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227925)) (node (node (lf 8117414157133615939724) (lf 9150638997438796218412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559979) (lf 1130494775330652172) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 882786896731209748) (lf 1876069) (lf 1876069)) (lf 3211583))) (node (node (node (lf 2483134469) (lf 837764092583575559) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 8043735281518988918842) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436235950) (lf 7453277329477995986980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647215) (lf 12483493946) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 15436071014) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1130534361105285182) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 107759119564868) (lf 2056379) (lf 2056379))) (node (node (lf 88520954912905) (lf 136349911810076) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424645268) (lf 9150612004428334268512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 1297089471455674396) (lf 125356405981236) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 851282596235411612) (lf 1103473178103300116) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 65427989127207) (lf 90165859352598) (lf 65427989127207) (lf 65427989127207)) (lf 3440975))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 123158724870216) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 1130504672680280102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 909818390100131878) (lf 2056437) (lf 2056437))) (node (node (lf 1187981) (lf 1008916277895102536) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 8634040106774604464200) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 7453115184498247565320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1040497)) (node (node (lf 85232590957989897477251082) (lf 102266124582956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 1080990362862747750) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 828739304229896204) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)) (node (node (lf 6644097059) (lf 9150620987438333214772) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 1103512760522489876) (lf 5570601027) (lf 5570601027)) (node (lf 66527500738633) (lf 1071967769371164694) (lf 66527500738633) (lf 66527500738633)) (lf 3244383))) (node (node (node (lf 352267) (lf 1117004867103031372) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 123159530176596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758980293) (lf 1130525563669954602) (lf 13758980293) (lf 13758980293)) (node (lf 2007269) (lf 909820590197129258) (lf 2007269) (lf 2007269))) (node (node (lf 945853788618653843) (lf 1008926173499752538) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1080961229026328720) (lf 954875279644983372) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577716439) (lf 792708307113869320) (lf 16577716439) (lf 16577716439)) (lf 3211529)) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 1130507969201946632) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 693635712381304852) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 10773132750418740527108) (lf 125356540198966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 16845176854) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224435015574619766954) (lf 855768597501820954) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457387)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 109963645616186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 1130500274231050272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 7453340377673756033056) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 900814493675225132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 126458870415456) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079625) (lf 1130525564609478712) (lf 16175079625) (lf 16175079625)) (node (lf 8121032793) (lf 999900278654959672) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283269) (lf 9150395794262824747036) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 1117009264277127252) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510733373595) (lf 6272559594774731063308) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1130500272888872972) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727339044) (lf 909808495569223700) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 1053936880133685292) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 981886981804605498) (lf 12416508041) (lf 12416508041)) (node (lf 1477237858288345156) (lf 1130500274499485732) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7584210993) (lf 7453340379872779288612) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 13423018056) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1130525565414785092) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 1071967769371279434) (lf 2007277) (lf 2007277))) (node (node (lf 828750302635262088) (lf 9150566931048665137180) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772698647) (lf 1117015861346893920) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 7453205258689818394636) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 123705863938201) (lf 136351522422836) (lf 123705863938201) (lf 123705863938201)) (node (lf 69823216705567) (lf 1130500273425743892) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577847527) (lf 93464394285078) (lf 16577847527) (lf 16577847527)) (lf 3473749))) (node (node (node (lf 1188959098322862084) (lf 13691347020) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 13422805064) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 1130514568285077542) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056439) (lf 999890383050309670) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 109961364357192) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 9150593976835685220424) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 909801896485765128) (lf 117112149942421) (lf 117112149942421)) (lf 925793)) (node (node (lf 120407060603027) (lf 112161729380396) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287311026) (lf 1117021358905032810) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123710025195735) (lf 7453367388276404027404) (lf 123710025195735) (lf 123710025195735)) (lf 3375405)) (node (node (lf 11476967587) (lf 1116991672091082804) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 137999715434518) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860044872) (lf 720660608680460314) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3514795))) (node (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 1130504673351368752) (lf 15906480325) (lf 15906480325)) (node (lf 8121147495) (lf 7453313364872084783152) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1026943870544150624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 9150639015030982262860) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 7453340364479616499720) (lf 66526426882133) (lf 66526426882133)) (lf 3178765)) (node (node (lf 88521223397525) (lf 8486466138791496826924) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 134699301928968) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 7453223277486374420500) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 12148056227) (lf 136351656640566) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853827) (lf 1130494776270176282) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906726093) (lf 909811793030365210) (lf 15906726093) (lf 15906726093)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p34182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc359821d1ed2073c63582cf04f53fbe35b8fb29f933fbc7e48ff19f72307a376c6b70dda0f2a7f7c19f17c93fb610f899b8b6a32424bfc6670cbe1712376cfcb0162199c32f85c518aa3ea47b68c6b03aa0b0402d8339043a1d3c37687210e9a1ba43868b9f00e63fac35a866b0cd2197c4cd80b9018e031460f8b731dda32341b08be5048a30fc64882830b6a322c27c84f112fd3fae35a86b3091a3fa678b8c869f4f3bb460f499b8672315402d8be51f9206b47a98c8d01ca3e9c2768130931f1acc4c789950c3e266a7f3cf1718191b8e02c80cd01721c2438686e30dd21bd438f8fe580be000c0964fe381120b7c7f0c7011fbf20843b54fdd810203027edcfd301713f66408871e9faf1acc5608ab90c3e2aca7eac0cf1ecd3f4e38f8fd190221c323b8cf0902591bc637887709f9f06940d48bf49f9b01d403b8c009f970b4c7b54fc9980606945f24fc7980206945f14f5f80f6061c7af4fc580b20c741b5812d0f023f0e40f871a9f83016401880cb1ec3017c05c8f610de93efe35b86b303ca09ea7dbc443083d3e6e35b835307953d5616783cc9e273c4c16f40b19f363d5405886bd0d720b6c1528fb5859e3daa7d9c33907953eb635b8fb507953dfe7bf87489f3b05bc0e24f559f5a3ecc61a8fb9182a3e2c19c8fb7170e015c7ce86e30e362fe47aa8fbd834a04b27cecf9d1f163eb4058829919263edc5c380cd00ae3ecc61a86b70cd6197c37a805f005e2f641e681391f770b4c1b04f9d9f160ce47d680b10532324c7db8b87019a015c7d98c35052631f41588f9d0d6e0f340e282d3030e319c5ec8f69005e3e143a44fb983023e3a7dbc6b70796091411c8fb58cd6197c1b04fb39ed60b4c6338fad01620a4c63e81d500b60a6464980cf056209f47c5833905be3c4c10e4fb1903e1d227d7c8210e513eb60588fa31f531af435c86b70d660aa4156807f059e3ea27d5c2ad1f53077c13d4fa78d6a15a27d2c8210e153e8e35b8fa185920f327cfc07705623e5e0678f969f3b1adc7ab4f9b9ed60b246494f9980b608740d98749103e1ce27cbc1b301723d8439c40b181623e567c586b70cd6197c7c9c3611f230b4c1e64f8f8d6e1ad47c6c07d02d13e2e35b83ca9f0b1b8c37a805e816302c47b5c6b7079902c635b83cb017a02fc7b68c7d01620b24649827f18a20a045d7804b013a0b4c63381d5055e0ce45fc8245170e3dac61a8181030e3e127b5c05b043a1d2437186f5019a3dac7c5800300bd3e2e02d812d1f1308747c3c7210ffe1d3a7c2cc1501d6069402d8bd9048a2e1c01780cd1f0704b402f8f818e363dfe40f86f49efb208438a40b18d6a259405889709eef20944034f6d8d6e1acc03f8f6c9edf11e423440b181621adc35a8bf91ede334c1e682cf0ad231f42768f771eab03940758f549ef702042364f6f97f202c435b86b50aa63d6c2898c1500fa05b47b780e51eee31f27bcc1d3063a00ec0fb4f7780b21adc1e583cd06720abc169813518ce3dd639181d5043a3dce37887509eb71ad43598f5a8fe7208c3f94f718ea202e437887109edf1adc3598f6d859e09da058c6b701620f327b5c19f17f13da60ea821c816302cc05886b70d6a02fc16982cf1ed2319c63e8cd303aa15a427683cb067208743a786ed0e423dac60a816d01ca04c45fc4f6b834a2fe27b4c1ad17f13d9e16f8f6581723d8e3b48f61903e1c227afc04901393d7635a86b309163d6e78b8cca9eb302f41e84f57817a0f327aacc151ea71adc35a8f5180fa05b27a7c6b705ae0f327a6c679081214fc2714f419e821e220f4c6790d59079e0f381e90ce53d2e0a781788eeb208c3ba4f478cf63d1a7a4c0e103953d1e18183309e8b07840144383875e043c33a830507060cc27a1c679097e150408884e49e8320943b94f3f8cf20c1408b83309017202c3294f3d8e661ef640b87bc8f9319d435546f38de61f2428a4f3b8a2e0e4479cc7d10fbe1e4279bc7b91e6b20943e44f338cea1aa2798c6b707460e9418882748eef205c3bb4f2f804600942ca41c18a86024c0e081969e5b07b416882749e570b3c1394f29859a09d2793c6610cb21aa2792c4fd1e4712c426b4f21802e009420e4f1f87463c3c03f81df059e09d278ec1df052209ca78dc32701de048278cc3e108c93c5e04083e108d93c561718f138e923c4640f8768874f1adc1d683a69e1f1adc1d34795903e1e52786c42d0d2a10aa785c0d9026e01c2784c7ff0e41214e1d58305065d078e03f83a710a507860f081e30ce53c1e34a842c9e0b198433684f88d5f1a3c3574f038a223bb477b4f0192e20eb451a4eff92de0eb451946b18cea1ac277ec5710959119604084649df715cc3654ef98ade1b2a77bcb7d0a262e0277ac67b042216ba779c4f90d2a3bc2772c08107b63b92778c4431ddf0f642164eed8ae21592775c44708593ba606e8ee7889201c2772c47708c93b8e223842a9dc3111c25642078432081c0144edf8c1a19a432d8543076a1b2a76ec5430d953b6e16882769db307941394ed7902a1f8e41187e29dab14ec3654ed38ce2198c1bc8ed1845a0d82767c44f0a353b362e08a069d9712840604ec98cc6196c1be86ac9d8f03d40b34ec5898613140144a0783ca0b341194a058a8e12dc28a4a03940a280c2868a06940b140c2828a049d872a3c552850114b9) (ReplayFast.packedGroup 6 0x1aac6098aa9207a2ac2820cc0720771acc35b89fb145d20fe35e86b90d6601fc03d82a9107d40e67b58bff180e19ac32f86b30d6e2f6c1b2834713f6279281bc74d043940d60c08f6b0f1219ac32f903704760d9481a89fb8d6640e435989faa06b40dc65a86b30cce195c12086b90b5208ec32f896b15520bc41748ab90b8e40d455850378d6640dc178896aa06f19ac32f835f0f12195c33386b90d6627ec55c8abd077a2fa464a833f18b208d435585a9196a2aec2e98aa8a06b18d42e24b5d90221d347b4418183021e2635986b7145d1c5613187590eae2044410874d0ed62d041c9c5b106970b9c31d863086031b6c5ae41819ed6060212bc2fd063d06061a583930302320412b82412076310a12bc34b206d06061a58393180e2fa413e902b18de095c1808789104a1dcc13f8281174606145e280e703020bf418f8367206d0d2e1c983010f1a205c3bf8789104a1dcc13e833905fe410c7c58be9205631bc12b871518b240d464a8343069540d611b823b188609fc640471586723e2c13e902b18de01dc5f4833f192a1c5413f828319022e8c1238b7701aa2fa403e86b50d661adc0b68fb9004a308c0cf8fc1018211b416590339956123465b502b80fa1acc35b90408e2b325403e827d0d661adc621831f048a09045bb8c810e2a2e8c1408c6f03be09e238ac0cd20662fa40c28bc501ce3194815903486970ce47c58be900b201f413e86570cbe1acc35b8c5906960d9c8228c430472077411a8b7704f21aac640903318de0334140805f17461bdc0c28821178a1c540739035208f0da455d50459ea619ac35e865706ce07c419783391f161acc0768bc5063a26ea821c33907261adc603903107a1410613c80231ea50c061c98300a07f10ec0198062a07b172455d503b8cae199c35c86b30b5227ec1b989bb03ea2aa21c9c6b3072640e61de8abc87270ee41c950378cd6197c3599036872719ac32f86b3072640de1af89fa87270e4c35989fb0d660dec36a8aba87271acc55e430187220e4c18082ff05fa095c0c0d0371ed609f46038b7720722e8c5f480d11fe60604611819f030a2f1402c812d0e361c8440f87ff0e261d3c81a8f690076316411c8c42a0730a0c1408c430486320281bcf6b180e40e46118fb91746031481b5039819640de819805700be1bd437b881f10421d2438a8f6918b240d45d182830502310c11a8c80a06b01f435a86b7030a2f1407e816f02d1061603e86b50d6e0612819c07d0d6a1adc016802f17462f140c2c0ed030a05aa7b5cf6b20630b5c16486e8a05f0bfc1de8390a05b034c7af502b8e2a208437b50299802178c6064ef79dee2daa813c6b51dd9409615882b318a5408e18e81f6a0433d3c37449938916264a80fc0d11fe540760768f52a03704f406c81c4989f0bf4627500fa01e2f6c0ce8bdc9f4b02e47d28756a027207c3aa4b95a0262e545cd50198d6a1acc78b8c72a02f20443a65015819a03245b14f6d9eda311a809c285050230ea7dac73d1dcf204437c4c6580b640325a8c5e318bd291e35a86b3091a264a50bc05901723f4c09a46e99f961ad43598b510dd2264e78b8c5e8dd33f2c3748fac931b1ae4333865f0c8e171450b8cc88dd3016c5a880b10dd20adc7e586b90cce197c4c682450c8e17148088cc90c7a16d47b582cf18e6291c4c94c4f863e3d041c8498f904a1e224c6cb510dd23f2c05886bd0d72199c32f86470b8a263c6278fb50c7a16d41528c3b148e26324c7c6670cae1ae42d4824d18ca1ad43598f1719923db431e85b5131e2d0c7d4859b01a201047738cba9edb09f413f8f6d18e5404635a86b31e2d3f5e06780cd16d93f1e55d8f958daa2af25a8c0b116a2178c7e586b90cce197c32385c50d662ac47eb86191579319635b837907952d4605886e918ca3e545a88f6d1f961ae435b86670cbe0f2c1bc86470b8a31ec31e85b512192d465a88f9518ca016c058848d00f21ba415b86bd0d7209f47d48fb5054a091463d8b710c7a03347b2819f1f8e3ee460e500f833e06945fd4b5198ca02c43748fcb16a23ed45f14b518bc62d42785c75717ef3f7c1714b518d721acc333865f0c8e17145fb863d0b6a2d425cac27f172928660218f0a942f18f42da8a1294231acc50c8a170c322842806c02f00bd31960588fcb0dd21ae4333865f0c8e1714632900b8c7a3f5a804c8210e013d967b282e2a00f167c7bbc6531eee1f82366c6cd165d401606b900380960272800c07700b607545a08fff84ba3ff63a58ffb90421d5a7e8cfd10e993fe602d8b40948f1adc3598a4716a1264e62f8b7d1682033478a498d8d6626344c98615131d3fde384881f0dfd3fd6064828505c53fce03d804101393fbe38680b89f9331ec63a86a518d93dbe3a48b4183aa087a376c07b0d6a1acc7b746e98dd202a437680b11f963154160805b17ca3ed463581d516822dcc0658c1f1f723fbc601821d01d61dc63b8874e96833f2c05886ed1f6a1ba40618fad00823154635807b0d7a1ae4333865f0cae09142e28c91187e16a415285b516820282523c259148d2d06359848108f2320c643859b0bc62d02374c6ed00f63f2c62a80b11fe63f243744ff38d6e1acc03a8077180631ac7a982cf1fdb008c13d46e99fd60b0402d86b701721c34374874d1fe60ce41e882cf18d607547f64ff380b6)) (q (ReplayFast.packedGroup 6 0x6a462f81d50e22015c1e290370f311c461a390c08c4f05447ae807503521c5415780570a260b1464380cd01721c2440f86f519960b3c65586d30c4e16c47788cbb0066018c21c8cc48c4f02e438887db100218fc313471582a2144c6658f5d035201d402b883918e60af442d8cab1f9e02e4386870f10221ffc3a6879b1f961c527e7c0cd21ad216e63986b707161b4c42d80c101c6434241cc1510a26332c7ae81a900ea20e406680c5190e0a3c5d34cbfa06232aa38ac2bd0d6e317c65f8cab07a20ce438a4cbf857a06a484d483980ae1acc35b807f208209ec62f8027039e077c1608c47017200c43848f71103e16c4848471580ae3da20a8c6b50d663c5c41c815100ea015c3598cc71f9e0abc16582d505ae0b446468c63196231dc06681d5034e32fc2298714997f015c05c8f710e1216c440f8ef10dea32fc81f8cd09f9f20e4663815100ea1acc31a8643191a42a463b8fcf0562033435986390b62015c8578c6303aa2d047b8874d08a620443ac8262907320e416b90b71072144c0d4815100ea1ad43598f172199436e06680c5173d433616882d505960abc02b8c73190e317c06690cd0c7618b46648ef1197600cc21d806321b31be440890d58eda0b9a866c1d50d6618c42d8821f1ee21d342aa88110f320f0a41cc5130d661adc41c8635219a435286bcfa3190d20e628981510d6618d432190a921ae433435986350c8642a486880c1190e1af435c86b71071435e2899018907301ec5d382a9050220e2868cc8718e61af435c86b701ae2e9c15490cf8502429a866c6b50d664362854c6bd0d721acc35b807f04ee09ec06081df219905460a890a905ae433c65850a98d6e433c1e68cb082a3053c0a8807500ae434486b82af05960b5c16890a918de428464080c5005a0a047fb8088a1af1ad4359863521ae436604090d308d1435e86885130d6e43561e68caaa19f1af435c86b30d6e0e2c8678c76a1a7127406050d18d7a1ae435986b7071642d4867c07f05a209dc13d81df0c6a030432190cd81ae0ab2865c5b11ee142a66588ba30a2642a283fcc771736144c83f50c98d9a32aa863cbf9196e03ac1c5815aa18b2fa45f790c3a15a116a5dcc6d3177129261c586b30d6e2922860cbf50a262fba85fcbf9091a2fba85ed05f215e42e285dd0bb05760af48578cb6a177417c63790af20ed42e680c848d18f942de35a86b319623c5c2898caaa16b40642898c76a167015c09750b182d240a460a445b8bc6116a83bc2bb20ed29262f186cf149142be359907aa15b0aec1c5800f0022056c22a82628c3b09fc16f46178d66185c30e8abca1571c2405c50a98dda32aa853c38b12ad429683e82b518dd428e7e68c0103aa3dc27f3c6b50d66122c7f34f6381723d8c17350a18d6a1acc2458f171955427e84f82c10586316284fcc67057e32da84ecf17198d424637a9090a1371b4c1c583c2a133178c51e509789f210ca7b8cf71043d1b362f186cca12b178c63750938c221ba2848c42d086a018a404c8231012194a822c089208a1d4281bc811206d423e35a86b713e62a6c1de8a26a107015c841508d87160f02845c3d90855422602b8066a10f13b42b58562a10b13ec0da50838062017a840c0cb05663e0a82ecc7d20ba314283fc6ed18e53e1602b8f84a0fb0aec1588c80a0f7170431c4bb98bc6331a0c2c02d005e2e5c0c28bb8a0f3015c81f49938d6a1acc4c95077858631f283acc6f067a31b2839ccab067a326a7c1c0571fca1f6c3a8821d001a00147c14fe580ae1bf43918fe49ebb123c7ae4fd19fa2088a838c7ff0f353e167c28708a0df32041a38be4a0db1c4412d906b8fb61d7282ec1df20b9419e0d3807520cd41a61628c52851f01ec35986b7051e09da833c3c102a61e74832c7db0e5d3fde7fb80b8a0c71c2c05c506198d60e2c640505f80fe4102103c401040d417635986b700fe0a2c13c4fb59f6a06ca82dcee70e054166075812ca0af0e2c12d505580ee096a788cf110171414e7a980ed03354146162827aa0831acc35b90408f17208c3c5504f80ae032c0cf81b3025a41367ec873ca0971ffc3ad50498eba41163ed8706a08701ec06a8299200541060f282cd04f540f63ed86eea077005c020819b02d53c463ff870e97ef190c31a4aa98dae2ae23e5c8230f9525ae38880b88f77208c3dd483f85fa0c820c0c2fd072105a60c090351ed62aa47888be912d6308c0cf8059190220fc35e86bb0d6a1adc0b6816900460094076819b20762fdc7df446d88da32aa7dfc0d701812fde6408c6f056201dc067883f0d6a1acc2368cab1f7e0b5462c900103aa16c412e86310eae18ec5fb4fbf990231bc1588077019e3efc65b503b97d2067c06780590d6a1acc35b902b04f6026c15782d108d232dc65580791f7f12347b2863d196925ae41f8f1117d2016464086b50d661adc0b681691f72008c01280ed02de2e8c5e28073019200d4044870110421c2c4b5827b055e0b442368cb71956123405c8eed035a32c24b5c6bd0d721acc154896a9e2340ec41f86bd0cd6197c35c836506be08a47df8237054a40e2554cf6b180e2aa481d47558eaa3c4416f4aa995523dac335865f04520d9281cc6b312d53ffe0ea8ab19ffe3da2554cf6b206a060481c883f0d663efc820822d12d61af432b865f0d721acc1528237041a) (ReplayFast.packedGroup 6 0x30284cc6b50d6e0e2c3698a3ea12b1b4c54d5093966a32aa834c2c720be053435a86b7206615a4826905d8716215438a504d89da015c8728be2a0671ad435986b718ee334c78b838b2132331a812d04d03753f460d381a91961156635b8fa10ab12ee67e880b88d9b0ae47b445598d6a1acc2ac86cd078a43da366c55900ea015c35a86cd196243bc0ce83c50ad2427c27680b90e1a20445f4871f21f51b362ac80e3029a1ad435983c501623c5c6558b3501820b143664b358d6a1acc03f9095110915660a686b50cd6197c35981a70ab22cd42b283c50ad63c5c1b290bf1772291c1a38a0f0c42282a5dcc6b521cd2cd635a86b3078a3d74669848d213915660d3807500ae15641e2909f01721c34408871f21c615640d3807500ae0f1484f80b90e12207c39c86b50aca15ac2b484ed02a23bb40dd8bdc8ab3053435a86b7078a15646318c670da6038c51f888901820e2c8344559834e01d402b83c5213e02e438787ff0fb2053435a86b30d6e3c5c8128559071628f45dc8a3e8ab315642aed0d118ed15660d3814d0d6a1b4c2ae88890ab2038c06082c5029a1ad432f8c751e66140c59a5025834e01d402b80b90e1620843d587570e52053435a86b720ba3d6c071838b03aa42b422b885502ae096c237808702de09f40518bae9f970e2c368c6d1147d3e6e41087aa997701fc16280c088d30204234482981be03023c4c05701721c2440f86f500c600147b842f385e60302366c6cd18dd1576369855c851f2e8c1478c6e829b1adc0a687891052032c06690ef1f423e9a414d0251f9620a4812905f0f121ad43598c811e2e426c852903321e120a6812814d0296017435e86bb0d6e409c65d8f9b01c6051c31f807b1052065c0a788269977409416390af19761e2481990f4a04b409487990f9212543ee07590b2a1f33e8c879d0250c221e2435a86b321e643de78b9032a04b1e2405890251e9e02c2812c14d0f121ad42b48565078a15ac27680750d66316464090ef1e2e1134812819d19562fa463790f108a603ac0ea90b30e361c8440f87ff0e721d6c0da814f04c543d685d90f0a1e7427c878c14d0d6a15a4276878900ea015c5f480eb034a3f4e05c8fd3025d43be35a8eed1845403e0a5900ea1d71ad43598f7a8f13053435a866b0cbe1acc35b83b90f12030c06580cd018a3e9c866838b21d601ec31f90111dda30ac60d90e106ca2f7461a90ed868e178c4f250eb8d6a3bb45c84fa78d6a3e9a866c6b51dda30741478b90996f31f41478bae8f131ad43598f17034e053402b86b50ad21594276856b0f122fbc075812f0e36207c39c8eed037630aa3c4ccb7219a0e2c2298788a1cf439c38d8eed103e30d4874c739037543861658714a19b32dc15d81a7029a01d402b86b501721c34408871f219a29248708beea19b32dc15d8075034e015c05c870d10221c7c0a686b50ad213b4873909b21c643340a88beea1cf1ad42b484ed00ae2fe4872c0eb025d433635a814d0aca15a42768cb7057601d40d3805701721c34408871f0e1620843ab838b0d661adc87181d504c6113c0a88bf9209e18c424c8a20a09f015c8654151834e01d40a84cb78d6a1acc78b81a7029a1ad4848904f196e123485c807f208242fc7768a47068e30ac84090cd190d32de82782c3034e053403a80570d6a02e438688110e3e32dc82f90e117c532de827814d215243440a681a7058601d402b80b90e1a204438f8cb721c7015c35a8be121c315a407584ed025d32de03f82c300ae02e438688110e3e1c2440f876907721ad435986b70ad213b486e8cb721bf09e413e82de996f1c34408874d0e12207c37a8057004e073c0ef821f043a16c41a3842d17be10d465b50dd80ae41bc0998be4a1af073c7b850d180fe43361628714a1530b0c03a81a70d6a314c8548be2a09f053484883b90d6a19ac32f86b30d6e31f4665807f2082319c866845306ca2fe477680eb068e30d44f2814f209d433663e807f2082319c1dc909f034e01d435a8bf9215315a4075834709da285a82ec70d10221d3463e807f2082319c1dc909f00ae41740e8821d068e2fe2848d09121370b548575091834e0f1465f844d18a640de5f18fcf868e3e0a65fc2b5057e31525fbc6b50ad213b40d38075089a314c0a88be2889b0b4485443c58d660b2c5fb415181d60d1c50b414d8d661ad478b8151078a334c03a8cc7029a030c06680c5191a2eb47d1807b19620a3c63b85e30716113431fc2c7018111360668c8d018a2eb41478c770156334c63181d504c61d64408874d089a16d4668444d8156015c5a0428f858a0a3a0a6c3c5198e053465881511f461ba20a6c151078a334c0a6905f149231da0a6c151078a334c2468075034e015c16180b90e1620843ab8c63029a31dc2f1838b03aa098a0a6c3c502a2334c2468075034e015c16180b9029a323431f82c31ec5053603f870b10421b94384881f0dfe0f1403a80570d661adc162828f04ee09ec5d6827d039e00b43138089089a05340094cbb858e20e265bc03100c5216e19c83d09073020438ac0e3018102c60588cb68e23030c0604627805a022a1e2c6b30d6a3c5c2898715197e144c3138c730e2a0abc0a88ccb1eba06a403a805707161b4c1e282c7190e033405c870f0ffe1e6c1e143c582a2144c66586d30c4e31cc1c58715055e))) (q (q (ReplayFast.packedGroup 6 0x2fba41cc0cb019a3fc486d4459868e3da2147d07d214a31aa0a6c00702d21ad435986b7078a0a3c60380b100fa05b4012814d0bc611b20a6c28f029a0b14637428f878a116482f82c7051e20e222cc6b50d663c5c1e2909f000e05a402b86b50cd6197c35b8cb700fa05b4147836501ca0b1422c856909da1eac4aa85e318be2fbc0ea834702621c843ff874f044a16d4664495598e62f8c0d58cc28f57015c5fc8c7d18ce06ac1a38f751669116616286b50d6e01f40b680e5000e05a402b800f0f56330c80c845918be2fbc0ea86d3068e27a409682590e4225543ff82eb0e9e286c309822499871ad435b807d02da0394003816900ae01e424685e318a62f8c1a3812d0e421ffc38780b90196031460e8fb917351eae00786b50d6e01f40b680e500ae31f46698b3500ee3d7439087ff0e1e1eac05c4cb78d661adc5a8807f058a09dc61bc2ef01811eae06580c50f550a3e35e86bb0d6a1adc1474b51800e42c241cc00702d2305441c9028966b015c5fc888518cd25fe0d58bf917de22262f18be2910b0d1c09647ab986a3ee45d7455d857e314a147c07d1f1e05b407680c101aa037c0cd414d800e1ad435986b7180e31bc03e8fed02d9003e0d581af17e9001e00390211f46001e00380cd01960534007828f0aba3e9c4428c8c8abb0534007855d058e424c0a680070aba0a3c06186b50d6e0e2c42a863e8abb0a3c0a68007018a003c06586b50d661eac8778ba3016232c437690c88ab30d74847428f829a001c066800f01961ad414790db1f4e32046498c6b00f6323482086d318aa15644cd8b2a8ab3001c066828f001e436c03d8c6b208225fa147c14d000e031400780cb219a0a3c2ac905f058e42b463b4559800e031406590cd001e32dc0a680c30d6a199c32f86b30aba1b4c597888901820bb4834400f800e03340a683c51902423c1e280070186436c03d80c105aa2cd2003c559000e1ba47a78007829a1ad435b800f000e28fe1c58a26800f001c51f86b50d6643da51fd09b001e001c05a80b700ae1ad43d590a118b232c42b484ed17d203ac859871b0e42207c3ff86f50e9e017c5a080330b6228fa59ac66b0cbe0d92599c28112b11eae0a686d18cd6197c22dc365211d003e003814d0d6a19ac32f86b3001e0d2c24690b900fe410478b8365211e32aa22cc6b50d6642721a5c6b50cd6197c0588c7d00fe410484788c706f20d720abcfeb1925003e2ac844d212231ba003c559000e1ba47a780078da215640a6807500ae1ad43598fd1000e417c85280b90e16208439487570f560d2c599815701623c5c6558b350bc6116c22c800f002211bc0aa825d02de09f41408ba301ae028a0abd0a51fa201d435a86b7071621540ad8157001a03a4075816f04b609f4140827f202243145ec8baf18a2013c8074b3386963f4403a80570da21564003905f214a02e438688110e3e053435a86b918fa31bc826856920661b4c3238c7b147b18f4599434ba136001e7e886d1029a01d402b86b50d660d2c84f80b90e121c2c386881f104220443b487290f561d340038a3d18b202c478b8cab1682116c2d883d5147f3bc46534a3d829a427c35a86b30d6e0e2c51e9011147e2d446334a3f9fa201d40a6838b0d6e1ad451f80571682330c86340079fa201d402b834b213e02e4384881f0dea001c4bf8c36800f3f4403a80570696427c05c870d10221c7c2ac814d0d72001c63390e32132318a003cfd100ea015c1a5909f01721c2440f87690da215640a686b50d721acc854807f207e16c40038cc3165e184c3238b329987186417340078da201d402b80b90e12207c37a8f5b000e3bc40318cc30872333a854c34b029a1ad463e90a9212a40ca81fc07f01721c2440f87690d661adc7b881cf21bd403e06b809c872709e413e8f6486973f442ac807500ae0e4c83e80b90e12207c37a834b18b207548278c379de2329c81f8cb4869701d402b80b90e1620843ab87290da2053435a86b7071621540ad8157001a05bc12d827d050209fc61b805701721c2440f87690d66413c1a543938ab20e4c7f4c44d18dd0e4e7e886d10ab20ad4226839318f610f463a4fd1834e06748778fd0986f2e5c8028c368da3156436886e91e9e1b462ac814d00ea015c64081a70da2324c16180b90e161c3441088110e521d5c3d5871f1fd2403c82f90c318d5403e6408c93034e053435c8c55201e323484cc6d30c8e1ad43598b2f0cce197c834cb330c262cb62e28b2a8da3156464081a70da2417c59646d18ab232040d3814d00ea015c35a86b7197e315405c870d10221c7c226900f20c21b446464b2d965a31aa7f4c6b50d663fa2003c07500ae02e438588210f561ca40a6802b000e000c016845702aa41a45d7846f02de09f4052506980ea417602b8f66a01f1ad42b484ed21b92cb603a80570ab241f405c870b10421ca412a814d20c2056c0758be4872701d402b80b90e12207c3b486b318a60e4c3c44b298d6a1acc5998b2d0c3e2ca2442cc812132324a2acc14d0d6a1acc2ac82c7201e42f4857905d0162038c06088890c42221282ec14d20b9403e834900f1f46409c7e850698ab20b1c35b83cd0ab20b1c82f814d00ea015c85790bb01721c34408871f212641a482e90aca12702c407188392126030282ec6b50d6e4172856c6b518fa31bc36980e31112) (ReplayFast.packedGroup 6 0xe2c07086b51dda001c35e86b90d6e19a45b98c8d0a26156442a813d048a0a9461f895905062e7c02080a1205a01c47748f4d177e320c64584d5146d071e07086b51dda32fc0d3800716e231ac6298c7700b6122c2898559027a071c02089e3888e01c20e3c00716e204f435a8eed18ee038403a8b9b019202e4384870b0e1e207c41087ff0dfe1ca43ec89e3038e15ac2ab8c7509e22f8a4f1c0c900ea05bc0aa824500062e54044484f810a32fc0d380750d6a1acc35b89e318a6315460d838b019e213c5178a2708a6144c05c8c6313d31c242b2881f0ad643a24f1c085197e069c03a86b500b61e6c2b285690ad624cc4f1838b03aa27a436889fb185e1acc35b8a2f089e28842408493184e287c21b8c3293f7016c35986b7019e28bc227845314421264865863093d3021402d879b197e1ad42b485650ad624cc4f1838b19161b4435986b7145e113c51084810926320c50f8437192105460a88be493c71ad42b2856b197e1acc35b8c6b183a033c36889e3145e114c5fb49e3834e01d4335865f029e06e439f87ff0e1e02e4229836513f524ce276805b034e01d435e86bb0d721acc35b82a9032e24b41c581d51266282c4f18b91050203244ad825b08a63e924f1c38b14161acc35b80cf214e28bc140845302a22e32499c38b0d6e307c5cf8173124924b60d380750d6a1acc6358b9b183a05cc06481b9126624b439f84531e21249e38780b88f37016c0428cbf034e01d435986b713c6249c4f4838b147e1b442898c31019e28bc22980b90e161c3c41087ff0e521d5c3cd8185211a09fc19d8c4b048a327a51fc66b0cbe3234507c51308b527a6041866b0cbe41fc22d49278d7a1aec35c86b70552065c4f4838b124e282c28990cf1759282e35a86b7144d249e35a86b7183e2e7c64681730a26249a4f4c6b51736307463b89e582e6144c49649e3800e1ad435b8b711dee28fa4aac27d1fe640b40b78bd1109303a40a948398d7a1ae415486b50d6e2e7c5d6851312b22e5412285598cd6197c2ac4085a1a202121c9cff7011502160428fd11772301a042c3931f9a001c335865f06ca0f148588955010a2ddc6558c5901622fa42f1883901d6016c35a86b3141642dc2b484ed1eea04d2042c66b0cbe0d941c986b50d661adc1c5808518be2fbc665805b03aa03ac1a389e913ca1b4c30f8cc7044a15a43a884ed0fb61c8c09a40858cd6197c1b283930716283c06d8085166a0d1c5248bf8908f144c860834718c502161c586b50d661adc423884913c6279422985131112178c22a80eb18ce334c0ea856909da054409a87210e3e1ffc40886eb0eb61cac009825b02a600ac042827d02de02745d74b359492319a507c0070d661adc5b78b6921da2e1a4aac3c5216219ac32f83650726001c35a8b7118de314c5f18c7d00b603ac1a389550ad213b409a87210ffe1d3c1218c3b12ff074410e49558d6a31dc85a86d3141d22161c5885090730cfc1238c948f572f8419d8be68f330bb4060455d96ba1e62236c513000e1ad435b8fcb16ed0e4e1c982bb057231621c9c55d18dd061612d800d03aa056c62f851318c5053615783cc800f001c81886b7079a001e00386b50d661adc0c28c0700fa05b4012846d000e06140b4814d0697316482f8c6f0bc6426c058414d830a2fa40a681ad033e43bc658414d829a0614640800717d2301c35a86b700fa05b40768bc51072319437a881f0e361c24159807901ca015c05c812f091613b42b48cb0830b1ad43598f17000e05a40c2834b20be25fc0c2834b20be2d4435a86b700fa05b4076814d1072001c0b4907700ae01741c98f5b179631cc01780771f0a02e47ae8621198e3bb40a088d2872706141a5905f16a21ad435b807d02da03b40a68839000e05a483b805700ba01e41c980b9091612342298cd31dda05044634393800e05a482f80570e12207c37a83930bc640345dd43938e12207c37a8057201a2f621a5c6b512aa05340c2909f072620e459a8185213e05341c9800702d21eac12a8885091a114c1a54885a05601e435a86b700fa05b4072883900ae02e438688110e3e221403c8bf4910b015c5f2888518a91eae35a86b700fa05b40728cc30f550e4e0038c1516a2300c6068bff00f212341c98bb983562f6a1c9c0cd00fe001c0b480570d661adc05c870d10221d345ed83471772087430981cf072522264448bf8996f321c63585e319252fd613e905c830b426c35a818512ab06ac0d0800f1dda2f720c2c14d1f4e01f47c788390d6a1adc0b680ed196e0b440728cbf00ae06142b484ed17ea314c5f08c5f00ee04bc39087ff0e1e255405c4bf58d6a06142b2814d1f4e01f435b816d004a1acc5fa8631093e10b25fac6b5030a15a4276814d1f4e01f47c788390d6e05b40768cb705a2039465f80570b6240dc5a0807703aa1d4482787db0e4625545f78993868e04d24aac66b0cbe0d94003816908a6423a0c2c14d1f4e01f47c788390d6a1adc0b680ed196e0b4465f805712aa314c0c28c6300ee264c7b04955829a3e9c03e8f8f10721ad435b816d01da32dc1688025197e40dc7f58bf512a93fae32f8669212d2fd60ea807700ae16c48278b4109161d445fa87db068e3f9265bc0c10d7a1aec65b4fa7997e001c6018bff019a2f6c667c1ab1f9d32de07080d703352cd662f89559f9e)) (q (ReplayFast.packedGroup 6 0x259441d84531ecd055e042905f038e055c6558c6f213602c42f180b120be31bc640800716ee1af435c86b30472191c65a8c43054a18f413f899482af071c042905f0d721acc35b815718e60e2c51a8a2f2136332c30a86471461096e11c82a482af1af40e3808520be1ae435b825b0ab21c2411c82a502ae2924628827f214d1c260d3905f051e3f3435c8c6b18fa307424680cf0c8e31ec31e886b1ec5156684d808488b701ec060425ba0be426c42341c7810a001c0c28151810a001c0a883c5010a08f482f8846830b08f45bb4151847a2df2042c6b504b63bb412d815117fe303403c8085180e19ac32f8c0f030a3054369845b06ba071c602445b982a300c0038b6b0cae199c35c813d048a185c5fe8647182616a4604863d0b362d320c2cc0f17fe301c335865f0cd206141ae8c050ab20cec500855309f227c20c2cbff1806303c7f3800f000e2dac65f86570cce1ae409e82450c2e2ff460985a91812166c0c2845b01922e3c020872888b7074402d86b31ee23d942d8827f08b618e20c2cc030d7a1ae4359863b030a18d416e82d1054a25a222dc2d11801096e0a88bff00b6303403c8085180e32fc60181690d661adc5fd81a1019e096c8588c1500fe123405c8709103e1da47b382e704fa184c86b827884b7301c5ff81690cd6197c12d845308b5096e06781a100f2096c31d818484b7033c0d0805b1ec5061602d86b30c6a18c416885b12145054604286b502a232ac0c28eed04b61ad47768cb10a261e6c64a866b0cbe0d742898c590cae1ad465786ad196a1a94506833f17d11e6e0038b7701b2195c33386b90d661adc09e82450c2e329c2d6879b00fe0b4413d8447106f0064038479b9886320435e86b50d7231bc152827f1306166c65a4617808e3ba20c2c151010a32ac0c280b11902199c32f86b90c8e17148058cb484b732c428980b11902199c32f86b90c8e171465a863d165106166408c23019e067462c82b300b6096c658818503aa3fa20c2c00716ee0374159805b0309096e03a86b50d661adc24585131ece218c5138a9504fa096476d8c6e830b061431d825a85b30b4431c425b819e06740038b770d6a15942b4856b09da2fa4075812f0e36207c39c8769036a0b8c0b7817304fa3fcc5d14185833a016c35a86b30c6216c42b4821f09da2fa43a880eb0fb61c8c09741518d6a05447768184838f0cec50041b99426187c5084185830a02140dc8ccb198e1b4c6658c8718be199c32f86b904b506e60c2808505b206e40e386670cbe1ae432385c5201633420e3c6670cbe1ae40e342d98cd6197c5078cd284b7191c2e28cc90c7a16d45ab41c78c8e171435a86b30a261b4c5948b2f0c262caa0dccc93191a144c3698c9318aa1ad4333865f13362cb20abc6b30d6e32dc8308a2e82a302140c28cbf034e01d435a815118be321c6658c2b00b6033c0ab8cc70aca071c39f87ff0e1e1dbc05c861705cd055e6158ccb034e01d435a86b71eba1b4c05c8a9b146a1c240a7881f0e7206e42b68cc482a302140c282d902a2055c12d8c35183619ac32f836517ba0d1c3678a0084b732fc0d380750d6a033c12d8c67148e15940e3873f0ffe1c3c05c805917c1096e06781a700ea1ad402d825b091a27a405c425b80b6033c0d386b50aca15a427681c70e7a204438f8bf901d6264a0e3c56b0375055e042818502ae071c41b879b04b520de35a86b9186a30c428986d30c8e28f4619479b81a21e6c0d38075019e016c65f848d01721c2440f87690e7206ec173856b0c763b823cdc0cf00b632fc0d3807519a63d7428980b90ab2423c386833910221d34122821d03a231420e3c0070d6a2e1c77b90951701055e35e86bb032e055c335865f141e30c20abc157038e2eb40b986cf1271055e35a8cd313ca2eba0a8ccbf034e1ad462a8c1f02ae016c0e38c8d02a215a4276879b17ca41bc0758f8902691e6e03f86b30d6e073c0e88279052630fa368c05b043d054635a8b9f018e15a4276815088db01fc35e86b90d661adc7d5827685b302140c282d9108e11b403d86d088db02140c286bd106e1aec35c86b70552065c427846d0f36021465f86b50aca15a42b58932909f32fc6298c1d1736016c0b9892d10931b6449c4847800e1acc35b8b8716e2178c1c58a2e8f371e6c12d483798d62924649479781a603020c2c085089a0612368c0d1018111b68678b9684b7318c0e3c5130da106160428cbf034e01d435a81c718be31cc02d81d5071611b412d8eed000e2df4020838b18be016c65f81a7030a208438e8729027a2fbc83990588e5303644f14185800e2df406c80750e521d5c0c2827d1fe640b40b788491795096e6398c870d7a1ad435c86b705522e9c14080c912b2096c4ae875710421c2c05c85551dda331a236cc730716321c65f81a70d6a1adc61580cf146a11b42b2856b03761cfc3ff876f0dae0b9a236c6b50d6e289c51a86bb198e152c2ba8a28838f021435a884f1dda03840e38855106e11b402087970ab220e609e89e28f2f0e2c07086b51dda32fc0d38513107220843cb86b51dda069c423908c907301d4394875712aa0612236c6b51dda001c2368b80906f0e2c0428cbf034e01d435e86b50d721acc35b82a913f620e414080c912b220dc4ad851308a6318c05c81d520d927ee00386b50d6e3bdc5998b6290ab) (q (ReplayFast.packedGroup 6 0x3a920b4c3bf02d20d2e6f28ded1a7237a402d82bf00e60a047ff4169877e01d40d3834b034e01d415f81691cc637041c581d501d611460ad83c5851e098a0b4c2bf034e0f140758169037306e4678444d8aca159c263852c82d30afc02d81a700ea0e2c0b443c5857e016c03a8dbd1a660e2c7b482811ffa097a1dfc3bf1bca0d1c6d543bf80ea069c12d834b9c9a39246dc8d47056a0e2c075828102b6097c147d04b0e59096e03a805b057e0d1c6e08cdf1b7a34cc066838b03aa00b4131875910221be402f41c78fb61e720dcc0cd1f0505b615f805b034e157484641699ed2056c832875082af069419f8f8282a305446dc833d1c9d05461a3833b1b8902c67d1800e810b207c393400f800e1af4335865f0d721adc042814b078a11441af8169001e2df45f7907313c202c482f8c7304b2096c4a940b18cd6197c042845106be0f1435b800f17de41cc6438cab13c2016415a814b02d2317c0a88c2b1f722e9c06480b118e611b4168898d1995054600783c5190e114462f866b0cbe02141af8bef20e632ac50086b713c2212c0d58059056a052c0b480cf016231cc815827d1faa18842268cca81633da412c8f12801f02140a5816900fa001c0ab800f16ee03640a8905f18de178c0c280b082a302140ab8fb9001e2e8c7c7817f178a00d45f48059078a32042288c950d6a1adc03e816d004605bc03c866b0cbe0d7c33386b90d66316419f815118de09ec16880b10c8e171465a863d0372286a0a8c2b301923da41409044801f055c0428f8f02fe3ee403c814b0cd6197c228835f02d20f1435e86b90e02423c229844f001e417c14782a902a201640d581c704722e544a9833d18822f045d0803b01920e4a0e3c085078a055c0a58169001e417c38080d900fa32dc0c2c2d50181054635e86b920be0aa403c86b717ca2ec45c68be3006a0324140884f12e2255c1df8392801f02140a5866b0cbe11441af8169078a423c22981570e021ad435b807d02da03947c78fb900f21aec32b86b90cd205440c28cbf038e122477686170892003c35684f9037e115409687210ffe1c3c05c855901920d2c5d54559991a322c2788a031411115632f86570d5a2fcc1a5ca031d85055e042814b0cd6197c228835f02d20f140ab8c23192a32041a5814b17d2067c02c807902d21ad435b833f056627cc4f084531faa09f412c902b18dd055e04283c508a220ec03c814b0cd6197c1af8169211e114c0ab905f04720a3c22a8f5303560a3c0a5866b0cbe0d7c0b480e501da1d242ac8c2118321c345d945598356016406785591ece0cf442390748e9306ac63f8c3f177e1c3619e8fc488ab01e4427885482af0214335865f08a20d7c1e2883b02ae11522acc6b7019e3d9c05c89e10e1a09644088bbb0e3e1e6a0abc14b02d2055c2ac807d0d7a1aec32b86b50cd6199c35c86b71f1e05b401180ed03360cc404d821b0902169a228c3c5010a001c2288b7d1956321c5f7823f048a32fc02c8c5f188e0d1c0e8821d0ea21f6c38387491f723e3c5d3816f0ed301cc0648285006e02223a4c085078a11440038b7d047e317c1228c4703a232ac65f8bef00b20d1c10e8749103e1da4335865f06ca321c0a581690d6e30ac06789e105be096413e902b18e5114635e86570cd6197c41d823f048a0d94228813d1f1e05fc19a86570cbe1aa41c3492d902220843a2874d0ed607e410f88898b8e0b8a228c151107611545f48c5918463204621819f019e3d4c0e882b300f2052c0b4802501ca03b45e2803b10ce3dc410f845110d5219e2d88eea88ab19ac32f836500f2052c0b4908f08a611540a88cbf10aa01f435a86b702da03940768867183630645d9834703a200ec10e886b802640f43a848678d6a1adc03e816d01da3e3c0b781ab197e05447cb815118aa2efc61f906f03a23e243cd485597ba2f945ef81a1019e3d9c13e827f20562f8a41dc00716ee2dcc38082b510751c0603c8f8f02fe05bc7dc80070d6a2dcc5b4901516c62d9c15a8059035600d442a80890e02208438580b909163bb45c04855800e09f4140902b16e1213e82f86b310ce426c444483b800e2dcc7eb8b6916da06ac80e8b6701ce001c5b4805900f21ad47c7816f03661cf439f88110ffe1c7c387812f017213b4245856917011e6e073812c878b02140a583c5206a08f41e2905f0f350f16042807d0d6a1adc0b680230f5600940a581690cce197c3cd83c50b8a3baa3d5c6b30d6e41420e3c1c7211d06160c287aa8f37001c5be8b710bc60f145c3415782ae423a384c0e71f891aae07680288ab3010c03e86bd0d761ad435b903a82af113c0ab818513d9071e22789ec830b0cf41a38c5682af2f845f3833b13d9054602c805b17c10216042905f02a2426c8584151810a417c00386bd0d6a1ae40ab815116ee32ac6378185190208e462182a504fe2594289902719610616003818482a3055c042905f0d7a1ad435c8151038e0e2c2ac8239054a1c2477686aa8e131adc643879b188d1aae1c587090d5620ea423c27f188120ee35b8c4b0f3709fc4ab4709991a1aae2898a0a8ab3071c1c581570d6a1adc51380071e05071e042905f02a20a3c0d381571f9a001c35e86570cd6197c35c8b7118d631cc11f82390d5631b41528c3b065e071c8168bbb063a3f244df41c78d6a2e6c5ca80c92072) (ReplayFast.packedGroup 6 0xe921d0c6b7074124ce03e8ec682cf01f40b3416580fa05920b5c07d02d514be35a852e8f5701fc3d5492d8d1e3cca429c67b10a521561f0842a909f001c5be484b800e2dd2423c007170920ee0c381370e1d20e60c581890f3b1214365476385ce1d8c72d47819c661dc614f86ca8ec718f472e875d85ae03023aac75504b91cbe0ce872e80bf3ed402f475799b605d466b475180ea03a40b881528e9b16440144749890212aa397c0cd02e23ed4632472d8bfe1b2a393c8050ec51c860668c648e3f073438dc4851df51c3e06981c48327183414f8ed48323064c36481908e1b0104068807b1fe6027c09083b10c1a0a92354c6910d511c2e02d8759125a1d5a380c70102e605c469447019a7e05d46bd46f9848a350a30ec2b50ac3033c16f455184ba1d743ed87071f3a022222cc28104fe350a1e2c077034e0e2c1e28152826b3f7c3ab406380c604d47288e811bea39ac6e482b300ea06940ea84591c3e033c2a88d5b050205cc12e875d0fb61c1c04480371c7e0914749833f1f3115466fa84591c3e033c0ea80eb034a01d415980d10c3a3a4c19f8f990aa2158230ecdf501d6069403a856104fe091471f456183aa0acc02d825d20021d642d888110e3e04bc2acc4ed088e10c222cc1d501d6069403a82b300b611646ad828104ba1d64408874d0ab238fc1228e93067e3da22acc2b300ea0754140825d0eae20843b5875910221d14064803720020b8c0fc85c71d59116622c84551d251166159805b067e1dc47b444558082036441c4135826a37b47268e631b8201d41c582bf03aa098c228c75910221c7c1724135826a115422c82b500ee07542ac8dab1a660e2c13187590eae204441087450e9a1dac22882810192075402d82451b6a00dc5a082e303f2171c6ea4559868e075403b805b056a156469c8281156115661a381d500ee016c15a838b0ab1115615a8e491bca36e46a38077034e0e2c075828104be1d743ed872f02a605bc0b981751c1e360c06c8137038904d609a845508b337a422c8dbc84b701ec12d809e88b30d1c172871b0e42207c3ff87810e9e0ad422c8e6706de39cc3528e7688b3016c122897f1c69115615a84551b5606ac1a384590ac2033c6ee4561868e06ac0ea805b056a11646ee8b5d0abb01dc068873d0eb206cc12e855182de09f47f9445983aa01dc02d80d11ed21d443a687db10221c8c3ac812d04ba039c13e8f5f1ae911560ea807700b60ad41c582630eb21d5c40888210e9a1dac22a80cf08b201040688451107236c222ac05b056a3da40a88347048a18746da445180b60ad40a88f6885cb069c02d834720b104d67248de51b7201dc1c581a7026a033c7078e5705ca36e4075838b00ee034415a8263043e074c0b78e3320ce09140a842e581d601643ac875d10221f6c38f872f025e056c27684f10a220d2c72c425b8926072209acdb900b2069c724838b01a20ad409a816f1fe6087c13e87590eae2044410871f0e761dac82c815104b6383c17286df0375096e09e81c4826b36e40758059034e0e2c03b82b502a61cac39688110ffe1c7c3ad905904c605440e98067848a38ca031c13500c639447408df51cd633fc6e480cd03aa01d4159805b00ce096a0dcc1390389019e0dc8d91009206940ea80750566016c0b781871c3e0fb406b806687db06940668fb480cf0334033843507da09743ab88210e761dac0da82e30ad618ec25643ed819a017c0198ea5077f01ec13e8481014106e607581a5019a075403a82b300b600bc63286f5103e1b8438d8013025e0f4c27681b884b7096c800825d0b621d6440886f900be00cc1df425b80f609f413f90051c7d06e602d81b908661bd42d8881f1edd06e602f8067006610d48458ea4817301d42284063826a018c7268e4919de37946dc82b500ee0e2c02b80cd034e03ac0dc815b02a614440b7825b1c1e02e472c83ed0eb21d5c40888210e3e1cec859908703750fb615a83ec817303ac03b80b907db035c10f425b82de144402b8077056a034c10f875910221c7c12d8e59025e13b41a5c5710ac1096e3ab88210e161d64408871f0695087e03b807b04c6097c0e9827d200638ca05cc7590eae2044410871f0e1602e20dcc0cd00ae0e2c03b82b50e561cb440887ff0df21d6c131800500bd05a602b805e80c7016c15f8169068e36ac6e08cdf1b7a01d41c581d504c61d6440886f90e9a087c2d880cd1de2373c01980630872374a0b4c2bf02d2338c6f68dab019a06ac7c14169857e016c03a855d034e0afc0dc8e62826b0fb40b4813502a2096c7268e4919de37946dc8d47056a01dc1c580cd034e03ac016828104be1d643ab875d102220843ed871f0e161c1c044816f02e605d47078d8302720d2c72c857103910d2e0668057056a02e605c8551025d096e1a3825b1b5504d61f6834b07da01d40d381351c9a39246778db91a8e0ad41c580570502097c3ac88110e3e416209ac1a700ea016c15f845519ea398c6e08d4f07160754075802d04c61d6440886e70e3e1d340098135044a1ab61e9865f89da16c42194455857e016c03a84550abb0e2c0ea855984c62d743ac4455857e069c0dcc1b91b790fb67288e811bea39ac67f8dc91ab6016c159807503aa0334075802d0502097480087590eba16c440887db0dce1be4383801300c6022c1f683bf9de2))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c1e7471f81a6018c03d806700822dd413e901f014206240c5871f171e2df45c88dd31baa1a945ca8b869737075402d80770902373c01e84d501fe2e5e3898fb10dc23fe41e98866972b17fc30286b116b52e466ea863d0eba375a5c7c27d203e010406980a10312062c5c6cc9919361e725b8cb711d352e1e5f78bed0d952e165f78bed0f392e066c78d6f16fb0cfc5bbc6cd1f0e263238fc04101a609f4050901f031209fc122813d0ffe311438f4b7580ce2dce0ea80770ea92dc631e875d1d392dae0c6818f0d952ca609681530e930ce40c9c3890791019e0c98e0f019e019c67787491a8e0a040b9802d16511d26067819d156238cc0258b6b04fa2db40198e550ec6033c15881b30e7a1d0437882e70c761d245b7cee721111d2621a874896db1d8c02f4b6b856201dc16f87550eda0014510476382de1d8a5b4c3d9083d2d9e06b84810141207e1ec84208ec7035c04e474981ae1d221b8c1d3006228ba033c1931c1e033c03180671a8e05cc14082b100ee207c00287548687180415441db806e074c0ecc08920920972033ce0f019e0674158807b01a22d8c0338e4f16ce03e472b8db903b209f480f816f0ec5076607580cf15620674158807705be1d543b6876f03b2076c7ec87830e7e04b409781bb068613bc28186ef06e21dcc1914b679c1e034403d80cf033a0ac46c181710ec5019e0ce813b1b72360c72b80eb02e2019c06782b104fe074c01d825d0eb21d6c38b8fd90e7e03fc842812e96c7010406889e296bb09f40b7901e956301dc13f8ab08ec706cc3a086f10ec5064e0c98d4701920a041588b5d1b0605d401a881e96bb351c064828105622cb46778b57805a2d460b48b4d8dfa2d0637882de966b36e40168b338f022cbe19c83ce965b111c50c4b2b9f0205a2594c08914421c0a558c1d30ea9280e0c4818b0d95064e0c983391406393c72b8e5b1b72263439187871045292624386ca948f0f7c1ee8672890f012c150848701411dc61508770947f012c15080a10bfe2332488c6cb00960a8405086050bfe2442501c3390e1e36e46c18a0319de0334017878182d23e044c641938f0233bc51b8e33147e360c0c38192947f38cc02580cd01a6317c62e80e9005e05a437b86fd1efa1bc40c9816f0312062c07f8e5709aa395451e827d0142121c3654a3d85620b7a0c9c04b01a6317c62e81928e1f04e43874193813a027c0c981ca946f0334158803104fe074c517c25d0eb2288677381688f03018c41d8d8301d21e040b7818b1b72069472b8a21025e13b42788e5906963b8c513c4cd0a59288638e8faf1427054c508c3890795283e158827f007628323c0cc5f18ba20ec6c18a031c9e010406982b1203e027c13e860d0906120472a803d0f0228360e9831d04ba07dc505c7450eb1280e158813d048a38cc72d827f03a600ec12e87590e8a07e42cd86171ca90d8e0ba836293f7038425449e989da10c24f2c25d13371d64412d0170d991c3e0c3870e86c703a41e2435b86b619941b148238d4a0dba410c0cf1f311d561588754903f01cc7f1439380e60e4a40bc05b1ee120460cf8fc0901f3c1c27c43c585760f12406c07720ad202e15a82e683c701f40f148078d6e3c7a3cdc19f0f3520160cf90b29007067c840462780e6189a400c2b920011ffe7b6800e80cb015c032406180ae01820a9c07502a5087602d821c811701cc045408d80e60232130c07704c1097603b825c82ab01d40aa415b80ea056a044c0730111088602d8220844b016c112422380b6088a097c059025d04c602c813082670164099412d80b204b222bc07908ad098e03b826284bf01dc12f415980ea0562354c6750d511ff640b880a8f8b205c3e2477f902e1dfa3f2c8170fc91ebe41187ae8dcf2044373478390221e0a3a2c8110e891c5e40887168fbf207c85546e1903e1b823d0c81f0ff91e4e3d087928efb1e843be47678f421d9a3e8c7df0fa11f063ef87c08f6b1f7c3da47a98fbe1ea239bc7df0e6d1fde40287f68f6720143d947a7900a1e9a3f3c8050fcd1bbe41286ee8fe320943f8479f8f3e200a3f7c79f0fdd1f763cf87dc8f4b1e7c3d247db8fb620023c3c7db0f0d1d1e3ed87468fb31ffc3ec47858ffe1e1239fc7ff0e7d1b9641086e48f4720843d1474390421d0a329c80f0ca51ede40686528ddf201c32944918f6e1242009c6ef00251bae37580128dcf1b9c00946e58dca004a370c6e10025017e065805700bd26561c581a705760f024c9c057033a0334017817100bd1b3602d86cc931b03ac02c8fbc8ea306743a841e98d2207a24c1c3ab1e7d25fe03f8f2c92d301fc794495d80fe3caa357c6750d5d256e0278f1a92b301fc78e495781c23bf2052c07b0149028603d80a08b5319dc2d443338cf60cca19ac67b0669119e040846688d7020423545f38d6617ca13dc07f04f509ce03f827284eb01fc13a427780fe09da4aac07f1db109e603f827887471adc1d144e58cf21392294c6b50a5117de35985f68a571ad4295452d8d6a14b2293c6b50a4d027e03d809e813b01ec04e40a380f6028a2d3c6770b4d16be33b85ae8b5719dc2d545ad8cee16b2275c67909d5139e33c84e689c719e427144e98cf213a22fac6b30be917e635985f88be31acc2f843318cf60cc219bc67b066d0cbe33d832e87531adc1d443a58d6e) (ReplayFast.packedGroup 6 0x208258bc6b101820b5c3238b171043208482389ba962f13ac6c78e9716e22c5a5b9c0cf033a07541588d7f1c8203a401e855d0e2e390c26a80fe8fff0ce4508470d819e2dca2acc06700c6156405e80d10aa20f3a2acc06300ce00e42ac8049019e06740ea805b056201dc386884f16f61ffc5bd884f00921c7c0ea880117422ec62d8863b0c363434517c2d70c6d1ffe4b5906b04ba1c7e13e809d014206340c7879c8e1b012409d82450e1a06340c78245056207540b7819d019e28bc14783891762097413e827f0ffe1c7c0504bb183aa0ac43ac901717473ecc10e4a2f83aa0ac400180eb1b6a375413f870b04b91c36386901e8ab306740ea82b1145e15642a882b103aa336c074819d02e228fe508828e8ab301ec0ea82b10ab20974131827f071209146da8fb316ed15660ce82b10eb23f6480b8ff90b6228fc07485b101820b5c2ac8dd70b6a375251fcd6f01d615662ac812e945f034466d817101d20a3c1c480bd07a2154619c8b7719bd0a9e2fb85850b26086a12dc187037100e603381d500ee00e4066825b054e03842a84a1383aa28fa2a8c25b0072033403381d50562018c5d1855102721cb4140802d145d15460ea8551019a284a5d7cd63087a3592509c1c51a6605bc0d280eb16ee0ce46b28baf21121bd40428a12975f10f46b14bad819a0754158880104ba2e843ac85cf16dd2e8e12d803900ce075402d82b100ee1dac1408d291a6603a40178721034a1ab637a8fc31f621b8409786ad1ff11dae0ea82b1100209742d887591dce2e8a2a8c0cd056201dc140802d0aa10b76288816f02a9096e12d803900ce1dac16e4bab8dea28fe7d89013043a1d24131476b946e382c02580cd056236c40d280eb0ed609f406b809d014206340c78c29000e1e723b5c1d5100209742d887591dce3f64844812f086a27a2147c153051e098a1c6c53f0d950b7612d8039146e382c025805d00ce075402d82b100ee018c6bd80e90e4200bc37a86f71f62404c3708f7d043a3fe412e82630b020ce4345827d071a1dac16e836704a11dae1c4816f1eb2027212dc03900ce096c031445983c2086a12dc76b04b628fa16ec0fd08b203fa12dc25b0096034c0ea82b106ce04e416e874b1ee63fec37e825d077e2e3a16eca3701a603340ea805b056201dc10e8ff906721a2c2d88ba30dea1bdc8098f7d04ba098c13e8389071a02741e4816f05ae2eac074802f01fa1b8407f82570b020b725d5c0851f8635bc6d081a501d61f7c0978155091e13b4288834b1b392e8e7788b8e84b728dc12d8b9b9c762df46da425b946e034c1588367027212d412d8d7f1b6a05bc13e80e90e42069404e86f500362e567e18fb1025e197c7fc476b8ed628fa5c8c8390d952e3e066872102d200cc6ca4a3f80ba09423b5c0d3000e07541588367039a071429e816f030e062425a8a3f0ed61bd47d8821d06721b2c44ec67b0cea0e1a3b5c0d3147e07140c48187039a14f4003872117921b2a25ac1d500b60ac403b825b04fe35fc0748721005e1bd437b8fb120261b847be821d1ff2098c2c080fd01fe1a2c1c6845984ae0b7625a82a18dde1dca12dc0cd03aa0ac41b8825d1afe1d6477387208073019c01c80c904b634fc66b82a1048a1cb2150c0c905461164396813d1139096e01c80ad0186019c158806300f6096c15088011ff20b743a9879f0c4a1daa150ce2b0b6a1daa12dc0c304b6213c5bd824d009620e41508a2784fa02745c880a08543019c12d80a901860754158880104ba16c43ac8fd905420942488c09f0e36072a150c70f19b603a466f8d09025e13b42788d0b0ae20d2c0e584330a6e289a12dc0c300820a840c38a19026e096a150c0410186019c15882a104fa09fc80f80a102de24441228b8101d22e3c5be8b9b1ba5244613e901f031606243ff871f988a1e72150c0410186019c38f8245107224440c58b8705422e3624280a0970f2e345be8b86971b326c64c86ca9223010404f8483170a2df45c6471f83aa0ac412e87591fb220042d880a900b601dc38f813d1222363c6e28e3b01d200ec09786e709da0f4c219491196fa36d45078d6e8e3f092c80d88cd113a062430082a48073019c38f8038854f34fc14087548073075402d82b100ee0a9c66b8281100209742d8875920d63f6466f81a501d604bc276843307a60f6400980391a0922963c2836a854f0a9c122872d05022dca396cd5316fa34ca153c1d500ee2ac43aa82811a850a8e15386c705451c7e033806300f61c7c0248ba3185630a467380d117562eb480f80a1031a063c3968e0b1c562e54488472d84fe1cb44524bad83aa01dc13e87548e1b0344024809f0c1a0a941d8870c975704ec5d3ce1b16fa36c2386c0d10092027c038870d025603c47a64ba381a6061c0e2813702722e7e67c8b7d19bd1c7e03381d500c61c7c67380d100822e7c5d0827d04fe407c0508e0b0a862e8c1228e291c3635ec0378e2b0d621a942408e2309d6135421b8ad0974701040688071092a233a5d0c2b11e1609725cfc0d100f638ac5cac63d0ed71d74716471f80ce018c38f876a962f135458b48398096034c14f818901391dae5bd884f01a61dac13e827f19d6012c04e883901412e460c5879c8ed7075402d82b100ee200412e87591ff641ac80b876b043a0b8c19c8cdf034a25ac30d8d0d16eb)) (q (ReplayFast.packedGroup 6 0xe4009801100c63eb4033818916ba1c32033c04101a206740678b7d03b609f480f80a1031a063c03341db83aa01dc159805b04ba2e844008ffb0c7616c4831861b145e3a720c4c04101a2067406781d50566016c466870d04fa09fc6da901f01423e7c087855d0366405c3a08ff90de216c4173863b0c36375c16b82a70c65019e64c879c807b03444108011802200f47268ded1cc6353c03a80671c2e0674063818919ea00b41958dc08313353c72682b91bda385c0b980c7011a091471b408d8506076a033ce631bda353c0338cf5018a00b46e081a507f5019e73181d50572016c6a780d9048a406c09e81cd1c6e0a8c0b7853d006e0a0c12e875920d61c1c0468617165a3a1c7418ded00ea362c0cc84eb01d2135436386e712f217dc1f7858512ed00f6008806300260acc01e80cf00ce37a469c81d5050209743ac8ee7096a033c6f481d5056634e4140825d048a378401b870b1c01019e0c480671a9613be0168173033a017a248c2fd071d019e15981d5092200b403344919ac60acc067819d1a6603ac4018345069212446b24189819e06246a58cf102e6091427780371c6913be15982451cee38d40e8828501121c0c3838745202e1bc40fc88890da1076629f84e48313033c0d8818903b200ac2778cde8313075406781b105660764015818909df0374277813b13c513be159870109de1be401a82451afd0626075819d19ae0a040b9825d051e0e240c444ef84fe076c01d8d2883b3075406782b300ce335c37c81d5056609fc12e870b1ac9019e06781730502076201ec0130566004401e8de91a7237740ea8281019209743ac8ee700ce12d667183ed805a05a2033c245203637840b781da807b004c00880391a96384c01e8cf101920acc6de802d02d21bdc7be86f51f8601d41b381a501d61e040978349068a038427781d703a2019c6c38139039a15c473984f11ce9019e0ba80fd01fe0c7c25882a0807b03241598245203638d40b781d1050a00dc04487030e0e1d1480b86f103f21b4417185c71ced004e6f280671c9100460318013002239346f68e6319ea00f470b80cb033a0fb46e083fb80ea0cae075832a87db035c01580331d061204050827d100216c4778432b8572075402d86ad02d100f6731870f1b1600bc01e42dd9e121baa01ece8901a60ae403d803d00ca1bd47d88b731ff100f621e8e868023004c4278063007a39246f48cf1056601d406682dd1b0e36f40d280eb07da38d473b832b00920d346de80cd056631c425a86f50dee3f0c3d1812f09de073c00880050ee2035c050821b08de12042cb8e6f08760fea277c4ed1f62016c36885b108663bc41e98e6f00661b8225ad089087a39ca1f6c05b03a2420c01886f50dee1b947e18fb107a604bc32f86d0869702f41e742dd819a37a403a82b300b60ee4074802f05ba384c0ce81710e421bd437b86fb010a1f7c7be873f0ea2055407e80ff036a0bf41c784b30a921e443e8851485bb035c0178de901d2033403a82b300b636f40d287810e420ce437a8fc3010a1f7c09784ed16ea39e42478e750ae20d2c16e81ca869b035c0c78483013d06263ac83cb1fb20ce44c6403d81ae2ee4009884f06ce018c1dc803d0312302c671834d1aea012438f84b48313035c01e8bb90026213c03185590312012406b84b504fa0274050816f031a063c2408485170a033c1f683fc896b033c06b81d5056209744008ba10eb216c431d8ee71fb205a48448003006610d425584811b9e27a440243fd99721b2a0c4c367096a012c0d880d703aa0ac41fe8bad04fa02740508483090206545c783af0dea3ec45d1403d807a06221f6c03307da05a2248c05b00ee10f484486f51f863ec43ef88051ff213c427785b50b661ff4248471b87b2107238cc027083d1a2e21e9088807b2ee40ea82b100260d9c03183b90072338c6ee8a37027237846ba8dab0ed6012c017872101ce09f437a86f7013a404c7be816f00790d360ea82b1005e1c8451b86f50dee37847d890131efa012c10e8ff904ba098c345827d189e0bfc04e839102de1e3407e877f01ce0d32153c5ff054d12d651b84b502e235fa22ac6750d950ff63978d9e83132ee40ea82b100260d9c03183b90072338c6ee81c50e1e05bc6ba802f1b56039c51b87210dea1bdc8098f7d007b098c62780fc8027018c0098e4d1cc63a246f68b630276362c07481891c2e05c4743804101a201ec5d9827d014211bc2408e83086e00f426a824501fe38dc38c859b0f4a0ff20c4cc85190e0104068807b203604f40e681891d121c6c5b980a104fa2002009c04101a201ec03180131c9237a422a8e13019e278c09d8d871ce605c407482451c6a074401d8e7701820b5c73c85b505662c5c368827d0e9602847be848101fe13547374b17856616d431e8f150da1004e02080d100ee0ac45dc805b03aa2c5c22a8ddd13c604ec6ba8b711b56039c12e819f0eb241ac7ec812f09da3b8c12283d31bc200ec0094bb980ce37925d9c80116e716d43ae8e8a8ca71e4c3294b7184fe09146f04b1780ba1562466c04100f6092c386827d013a028424288cd054e17dc2c8810703fe00a2410c041007206c403380630e1a09f413f809d014205bc2a18481090a06541d98b73054e1c34020827d013a05bc0508481090a150c03d819d03aa0ac458b8e990d62) (q (ReplayFast.packedGroup 6 0x1c2e15c81d50e1a1c5c15c81d50716098c3ac9017048e1c2a38bcdc9048e2df4749470f83aa0ae412e8759202e091c366833b1c763a6c74b859b007e197a386ccff0716098c3ac8fd905ca337a385c1510d991c1e6e482a71d251c160d381a51b9115661c582630eb23f641728d32877f05bc80f809d19ce01240b88cda82db0cec0b642618c860bda10fc011077e087c6a3855904c1191632286ca8ab337942ac8cee8e0715e42d043ed818a0fb22acc2c9018a2cd2130c3bf19de087c6a380c51c92379472883711bca39241df8cef043e351c062802d002205a40b98e0f01be05bc72881a707160aec062805700ea1bd404290130fbe098c12f800d04fa056c288826105ee190c72e848f1cb20f162b881ca84c30b2c72e848f1dda396210fc01101aa0efc6778de518be392462e821f1c1e032c13083711ca20b241e28031006600bc7198e551b06410c243c48716d50f16065819d02d21bd47e180851b7203ac594437186e21bd40b48003000a0f121b8c38b05760214809870b001a098a130c0cb01aa05bc0b890431b0638cc02481d3006202740b4827d0dea0dc480982af057609840318e50843f00441df8c5f1c92379462e87070e06087c728824f03170b2406a90431072012c14c818b0142156417b421f81aa33bc10f81871b0603a401783c50e16074c3958e331dce012c14c80650142120472a843b1cb51c0e383807b1c9237940088703030e360c074870d078a1c12386c1d3048238ca385c38b034e054a383c01100f60efc7248de502de087c382c6ff1ca11c0e0088de51c920efc10f8e510b670b2403d8714843f33bc8218e330062035415d838b043e1d6477380651cb610f472b454986163c3a1f8c3b50c0e0aaa1dfc0111c9237941f88e0f077e351c2d980c702e6067401b828301121c1439f81b2877f00446f28e49077e152422d8e508dff0b2438a46f981b6030232fc1d304ba282c0fc4633871a048c09580ef065d186e31b86350b1617da2dbc4bf1e9915261c582bb048638cc0e982630eb641c40a8899487e30efc72780111c9237941f8845b1a8e16dc09b8db91b06152405585b3007b00d401e454982ea03ac72785b3006a0a0c2a445b78592036c12181c51c6605bc0e98037050616dc055825d0eb2185c3a28e5503f2166c72d45b7850600dc0e980890dfe404c031826088b70b2422d45598c0a1b2a22dc0db08b50fc67248de5002239441f88d470ab216ce1218e328ab30e2c15d81d3006e0a0c1b182631b061d6450c874503f2396c2cd84491ca90fc66f28e51034e39241c583bf1c9e00442ac81371b7205446c180eb025a0fc438e8e331f5e410c0b781528ab339246f28e5107160efc7278011048638cc1f88d83205a0a6c1d2835b02a222ca1f8c1d3057603a401d83c516ba28321dfc2470021018e1c483cc8027402439d40118026398c72680111cfe37b45be8dc0807b0a0c506403980760c7407e40138026004401c8e671bd200f4709819d00c633c41df8d4b005a05cc02f43bf8566033c0ce8101019e035c1f8816f0366017c3a080330de239bc1df82de87e3035c04e809f04fa120416f8e6f0eda00cc51040639c2637a473382b300c60fbe6de82a7867e2632031c19d019e1c8c7e186f10e720b7c0d9827d02de05cc80f8d4a807b004c00880391cce37a41598063007a030c0648d4b00f636f415384b4807b004401e825083f70acc2da863d0c4906262c285f6820301d402d802b0092012c02681691b0e38d473786f701d2074418e8f7d0e861b9408083f103f500f600880391cce37a401e8d4b0ab20fbc0c445598056010c0228d871c6a03a40ba82850a930c7404480fd0e2e1c0a0c4c039007a352c00980111cce37a403183b90e5204dc6de81891b0d12d619f898d07fb3e1c11143fb8d4a20ba0ebc5fb0bed062601a817501d20acc19f898d0e3a1c8c7be8faf1ee603f407f815502a608741118e77063612cc1c781d70b6e194a01ec0630026004401c8de9056600f40c483ef834a36f20c4c83b1b0e03a403d80d90312088c153c0c105ae39e42da8e7683131d3c784812d1b7900f6733833f1b7900e600981d5056600f4140825d0eb2405c0088039031237c201cc01303aa0acc01e828104ba1d6c39f80c9007206740b981b2807b004c01e8d3900c60a9c1f7819f1b550fbe0678ab11bc2012c0ea80770eaa09f460683fb19c60ff41f78d7487fb00bc5b643fb83aa033c03b875504fa01ec159805b01a2407c2ae816f202e3e7c0d98ff90e821bc417380c10c360b5c70142a78026004401e8df11a7207541598ddd054e40b413e825d1b561d6419f8824854f00f469c8ddd002600441538ce3146e378402580d303aa0acc6ba87210dea404c12e827d013a02840c58c0b181a12145c842a79be220ec6ba8dab141e378441c804101a6302c60681d505660cfc366874b1ff6289c12e41898d9a0cfc6d5403d8026004439680390026018c01e884f0312067406781d500ee0a9c3aa827d07df035c024809d014205bc0c6818f00be00cc240848507f90cae2408e96854f28dc0ce80cf03aa01dc4c987551afe09f402580d7013a02840b7805f0066076e2408d948313033c5588ceb0096075403b875504fa06743b180cf0566016c7cf81b30e7a1d0480b86f11ff22ec417340679d7e123c75e403d807a) (ReplayFast.packedGroup 6 0x1b3419c80df02a21c1a06fc1390392227477d409d802216cc04e40b9948e107204ec063007a032c10f81d5014e02ac02d809d1c3e35ec1c580e9005e037a04ec063007a087c00880c30156001c05380b901d200bc0c58ca91b92027471f818fa086012c07e8a02813b02a40558ead013a006c0268ea5087601945ca86f4813b32a400380c301fa280c05580c3013a027c13e84810cbe166c752418b83aa016c1c580df84c61d6477390170dce01947fc83d3086a16c421640b99b22037c6b7403d80c602ac061821f002202e4671818b1bea0b240c78d39018e37741238df1007a35d409b8a19039a37fc76586b107f638020c7c18b1bea030c03d82c90181062e1b6818b1a72031c6ee81370486185c6f082830e1d062e1b680c30e3e063c0ac8c0b181a010c07e86ca807b00f43aa4101868e1ca205cc063043e004438580b9031604040618cd7018e339c5cf879b19bd040612381db020107e60938541032d076e16480c3026e121a0c6c4bf09c5062e05c845b173e012407c80c319be096c075824119d60d9c0ea80a7015202ac061805b0aa22ddc1a48345147e05bc1df809f04fa120412e8d050eb200fc3a286e707ae07e20acc29b031a407a07ec29d171902e616481d5015202ac05c80fd19b61d5c074879c81fb0b24055824701fa1c040ac82430316031c6a9873b1a85062e69f8e1b007a382a080c72d018e2e9a07ec2470156030c396876b0e5e37146b7803d0e2d02e605380a9015603f466d80b9020202ac05480a70172339c07481d5051e0e2466f8fb30e5102e65bd884f031633ac01d80e919be34240ea805b16ee15741a483450712098c05c87591fb2405c373812f1ff2160425d84f10ffa06e63e6851481fb030c0dc824703aa029c05480ab00b6090c5cd80fd03b637146b7803901d200ec5cb41db83aa03ac5bb87ff051d03f65d380fd02e21d8a0dcc1b9059215220dcc2470082072c80f809f0a760a7414d8b8682b335ec0638d288203336c0b88ce681fb36c40b88d6e81bf0d1c5bb4063843e00440318de903b6088406f8e6701fa352c016810102d103f607e8d8701be399c6f48c7318e203540ac818d031e040484181691c6a00cc5248e6e82b3037c7338de9208638d484181018dea03fe7e183ee81fb037c73383b91bd20b6c074802f02d21bd437b808520123df4080803901fa03fc18d81b91a960224143875f131e3cd41c7815302b206a42598514837337a406f8e67005e05a437b8f7d020200e471a82c90a92410a080c02f02d21bdc3a1816f02ea352c06a81012086027471a827d03a2408a06fc2c91bd20cac6c38dbd034a03ac25c8d4b005a05a43c086f5067202142be816f02e6384c06f81b88973361c6de80eb034a0d9c164807500b6035412080491c6a074401890830f021bd437b833906920d147e180850dc21d0c09784b903f215f60c9815283f305bc04e827d03ee07e4190857d05410cae6f4802f05922ccc6de422180c6087c0ed8e6b1bd20afc0d38fcf1b79076e031821f0022076c6788de9048e0cac6a58e671b7a090c71a803703a201d402d80eb067e0a9c38e87230dca3dcc1e988670441121e2a481c487770c0c197432b88b633c20edc0631cd600446788de9043e091c0ed8e6682af39ac10f8011048e399c19d8de902ae02320edc08d0676055e15f81d1043a1d3c78482e51b7900e60748038811b090c71a4063843e0044031808d02ae0cac69c802d05920ae40ea81da865703540ab8c0b000e0cac37a908302d23784019802f208637ec2438d7486570b2415c8a1283b72eac0b4415782ae076c16482b914261bd40b4802d0e59076e16482b914261bd484183bb2111055e0ab86f51f621b3419c82b903aa404c508826282af420c0b49089005600cc01783bb01aa2e6c82182990142150c0ed818d05722e140ab832a87770904722843d1c850236031808d0022087c1dd8df51a7200b415c81d50d5a05a412e86f505063ec46f086cd067609046f843bb9bea1c140d08ddd07761bd484181691bc200bc82181871ae90eee15c81d51f62404c36683bb04c51c166fa82b91f9e36aa1b1cd3306c635ba046c063043e023400846ad85721d64773901702d242247fc8033005a10d42d88eef1abd0dc62ff85f6811b0ae40ea86ad1b920e2c1b8826302de1d64773908302d236d4016808c8d5b0ae40ab87051f060d1c74980eb0d5a090471f46ad8572075403b805b00621ab4841408da08634ca031c21f0022023416482b903aa018c59786cc80c70b243a58ffb00c6098a3cec063051d1576164855c8f371cbc0b781b90ead0d361a686ca8eff16142d3476b82de05d40e2813717011d8e5be8d8e8a930f341e783af0a911cee074803914261c4a397c2c9057207540d280eb051e0e242aec3c906722dda046c21f00221c2c6fa8ce31b560d1c0468d390eaa0ae40ea828313c902360468ddd03420ae40ea82471be20cec412855c8e53016c394879a811b0ae4397816f0e7634e404687558486378239dc18706db091c6ba8df10676090c6f086cd1c020c743a7878506da1a946ff472f8e3e34e46d582b903aa0d1c12186cd1bc21d2c1418ffb04b91cae073812d0e531c8c7b986cc8e3f0ae40ea901f048e09f46f8825d0676266a385c21f0e16004238bc2431b691c3670f838b04c61d647ec82e51b61)))) (q (q (ReplayFast.packedGroup 6 0xd82131c1a104c52f9e34c803c97cb0acc40b4be386162f861d683a297bf074416086d097bb0104068807097b7006c010802717b33b142734bd188f62f2e1ed8464979303a40ba81548a4314847a84bc5875e3b720adc51302b52f0602c81ad12d52efe1f486729777148c78c4bb9857208925d9c3b5032e087c5d8c0ed1ea12ebe3fb87ce8b331dcc3be86ef103a1664353417d810e05f25d6c4bf17571a643394ba78986107a5d1c69306f61f22578c3f70c9715ec2ce46498c92192c5784b9f86ea1d525cdc4c70e1e149a5cbc3f50bae16725cac3f70cbd2e4636386c5032e065402480a0971f160c2d34b8d8f6a1fa2383c5a90b4e014c3834411876a183404d82a888031004208802882fb05f479e84da970f15ec2cf87018e021faa1c9c0c5005a0e4a5c2c3eb09cd02360468060970302fc040807f0cc21a3c2fc4b7d908a03ec41a4b7b9d2a373419f8e528a5f020403e86630ace14ba446c6d511192dde1fc8b738f6e2dc63e084d696db180c36545f98bee17e42fd863696d718a43234b638fce1de25aec2fb06412cd629c85b2966715ec2cf4a3780fe28dc599817302ea35e2599ca3700f601fc68f81711a792b96040807d0a662b92596c57b04b22ca622785e695e31364574c3210efa1f0a0fcc07b003a005403e81f903212b96260852c95630e145054a498c0e0aa251fc7e70b3928de03d807f00fa34dc6ed81771ae5289e00e80150cf619e40944a219bee38840b98d5c9433020403e84c70a59284e03d807d0a7a28460df8196941f1b5443a4a0d82ea3502505c6910f91280e7c0812c83d707ac0f6867293d319cc0f68f0e93cb1c2c1da809e8dc3016c0e886e093c703ac3b5499b80f2122c3ef499582260cda4c9c39f02c925e6162828b1223077c13948cd808a01c2459c3f71d6d222636a8ab690cf175c2e98ae8909f17342e885c915c920ee36d86d515e120e64128ac30dae2afa412c6db0daa2b021fdc4c707f50cae29e84bf065520862bd85a090031e74060807d1e1d1ffe3de87f48f5b17e42ff84648f4b013c09347a38b8208ca3cec07f0f370b3c0604797819a05a23c0c0e701d6345a37bc3d50dca1bda3b5c0591fa51d8e02980288ebf163434b8672826b0ac416f813520a91d5e0cf8fdb02651d5618183b306611d461cf895c88eb1a4c1bb87c885cb021c23a82e502f51d362a1809b03351d262bc859e8e8f12c427d84d88e8b15e4803473b8a7a15d239ac10f06611cc629c86ca8e5f14e4271472d8d261f22395c4c70a5104ae0768164824b04ac00b81248e5319b42d3471f859e0f3a38bc4c109c51c4e2fd86ca8e1f0f84216470d87021ac2243c589040a16a2211c48708e5106e20d801b08451c2e06b80a08e0f0f6c20e47059e6619842d447018efa0c7a373c53309821392356c3051e1d197e3dd87e30b3a193426b465384220cca319c4bf09cd16fe3fb85e687bb19b42d485a700a60f7420e45b3897e13922c0c303066515f67a0883e8abb1a641af455984da0e9a2a8c5850be112e629b83fa890f1fc43d6445b8d3213e21fdc1610a510fbe08d84e887c716242c3802887af130429342f385d60bca1e9c3ad0d950f1608e83348783044427243bf84220cba1dcc98f0e610db613685f286c709b41d0434d85fa0e521a4c1df04e90d1625280c0868315ec2f3432b823a139218ec4b30a350c6e167839f07a10b963d98734854f01ec3cb429d8a6a14b2147c04d013d06be0d781a5051d06be0d78da9035a37e20d7c1ab034e06bc6d7429981c20f12147c1a9034e3732143c0e10181098e15a83c084bb00cc066843b00c1096e2c585f084430ad44b581c70781087e29e819a83b7010404f418f8c1a12220c5c0bd145e162c31a4089867a04b2009c089002606d20c4c1a100bd05660d583470259055e26385310abe149a0a9c0ed02fe05920a8c5fd031103fe0b28f8d01ea149a07ec27f03a62e82053c5930e9902762dc85bf0ce502162ca867280c71504365403d87ca0f8c339403987660cba008c011043e018c06180ab007a00e467880cb018a384c6a58de918e631c4042818f1c69021603d86ff010902367bf86d0810b07447358dbd068e0b947c3821c807300f403180a7015202ac10f8011011a384c01c80c71a96056463880c3008203f4639834c8073384c6f4805b1b0e090c07481711c6a074401d82471cce00e438980851f621b843a881550976074410e86d10b020bfc19d83410ca60e3a046cb2d043e018c01e809d1a9637a405480ab0022361c0ba80ff0592091c733808d01d2074401c8713010a3ec40a98749043903fe01e8156813b00f46398c7100c6030c0088041048e02740ac902d030e04dc14e82990c66027a04ec011043e00f41238e671bd2361c1218e3500760c7404e816f007203fc389409d83a2407c6de827d054e07dc3a38722807b018c05480c3043e004401e80070196031404e8c0b1bba34e40a88d75009240b40c3829b1221054603d86ff1bea36ac06fc3470e550276031803d018a032c05580c3043e004404e8d3f01be05446ad872d027234cc0e2816f0e5d05460ea855881bf34a406f8d5b059200bc50986f5175e019206fc1d50716098c3ac8fd905ca0d8a04ec0110b660274031803d0196001c10f81d50156004438681d5205a061c13e829d053609743ac8fd9202e) (ReplayFast.packedGroup 6 0x32de64585e98bd20eb435b840b0a76115465545e9875a1adc2f488390cea1b2c29d8ac08dbf1b7c551c6dd0db62a8a36fcabf0dbe2a922f4c3ad04aa32dc24c879b0bd2330e6418cbf8dba1b545534c8395861b6455245e988961aa455484b119062a9c54985530a2a1f3c3fb892d0bd22a7a641c6d912722a6c07d8c82996f1adc520853b08aa31fa4e9c9bf0dba274a3d2c7a5024e0ab400c82c504f532d60128f7a995f009400d8126892f125c0604ca9899200a264cc1bd024d0c760a7831d1e720d32645cc990c8e0b146454c9b8f821fa264cc2d1191532461f483db0b4d32361628c98991709ec0138f7a95bb14242858adc990f0fac2d34c85902a1dd43dd83210ca21362641ca051e6e1d1a640c20d0b5d2f8633a86b70ce62f8434983ce97af1ddc192489b81f6226a563c5030a1a2b1a5e7c02906262f0e265867296f712cc18e8f3709ad2ce636a8938963b03ec44a43018aa62dea0afc6b50a6a0c041da815f0d96292e33a883882bf057c29a8a4a82bf020422e8b1d01360ed40af8b3904f600a41628c8497372abc36c8a9c9673077c17982ac963b14d40b08a4b9dbe14a24e8ca830dae29fa4a6c499081732bc53b43018602253464a85350a52133c33686630cb612bc395845d0d6a020422589d114962c746408b390a4a00a40ef85ad081610aa2f4c57f0c3e17a259cc25504fa1b2c59c86d714622a3455582fd0d0a15ec2f3c7fd0fea179a59ccaaf1e022a442bd82fd0bce17143fa8ab70d121ff2560cac10db21b5c5514ac195821b7c5534b1d88ba12542154aa995221b645434a4b934e290e24c8a41993626d250dc7bd09b527761fb8f2493a31e6c24c85be8f371e6c55049cf86ce1f224a6c5350ff714a432d86b507a51e6e36c8abc8f1f1df45ae4525882e085c2d643018a4a052c29a86b504aa020422589cf0ff632346488c9509321e6c6458c8106021b2c14885bf129a1b5c518834d0f1e11dc3fb85e70aee15ec2d68aaa929b052c2258a35069a11dc3c787f70bce15dc2bd85ad155d16fe5548abc860319d432e86550cee0d9418085bf0dae1b544e8894b01f62c6a2dfc94d0db62d3c526857b0b7d25365258a1b163a2d844a682fd069a0da407d878d0eee0c82180c3010dae1b545ad430186022d7a4e8cbcf17861b4c5eb47fb81021fea4e7c499134f26f436b89c093431b5436d89dc8ff7126c6414525973614d435a8c870a4a19dc36582910ff516fe1a685bf0f1d1fee23b85ae8a4b0204646879b0896149412a814b192a268455087fb16721b5459b47fb8af6179c3fd8793069a290c36a8a408a4b1ad429a8525134e19d4365828d19521a3c4e6c2d90c8d269e55186d7154d26864d389cd139e15ec2f387fb0f260e5417c82ff13420d9434989d08eaf01643ab4cb187ee208260fcc1f09b932be36c8a8299572a0c649c6d515012e6e64384790a6a11746498f0d1735327e36a8aae99371b644e04b9b991a12b429286b517361b0c64f4b9b88561ad43658659192a2e6c64d86430b89326e15681df193532a633a86cb193f07ac1468c9b84f632661688646992712546494c9583ca0b3413d4c938dbe1b645604c91802e0592646c0bd04f6008c0b24c8b81da04a256cc5070a1213ec56c48e38a06238a643c47908ba02041d6816304d2320c01480e3190b082c15649438daa250a4e8c9d113a71b544e94c8384ca0302640c2d10c6931fe4df8c7d8daa27025d9c53d1765004e063801281bf06ac06f4c5380f6314a620c6011881022e01b808a82b706a40ad4bad8cf22eb263dc1bf0e75219e2e4886698ef0b24414408983560222406c2bb1019202e067880a8e6b0ecc39a452f8d2214ba3d1c2d50f45279606b89e487f714dc1fd4627818a189a62fc30518bd15462fe8550872f0b3c1cb4b9f821e2e7a4bfc5eb12fd2556166895498e731bc6394c7588d2119c26083db09d131ce050801b08cd31c60b085290ce23c3a637c0bd04ea009c2334c6d85a20302635c1f50511319e185835c98cb0fac3974c638cc63cca62fc3ab074131762c285fd0b511eb63d685f298b319c41b04c5781ae028a62ac27f0c392ee60ea8bb89863013c094488f87f22082422c845111e20d443b80fb07f22f1a506cc31141a377a5a2c53909c92bae34486810d0a2d622e7c5d50b9e17645a24ae38b8e17542e98aea909f2b9c4278ae28a4303d42904c5381a21d72628cf870265313e0e882bf0439076e06881da989713042944c478ce6291c622c58f005125a60f28968981f17fc2c8845f0be11e5e29e83b5181d00be0178796988707741194c4184da0a9261fc53f09d130ee25984d6932705bc4c949598a46059a1cbc39712b130d60cf80cf0ed530ce19c831a986305dc0b88d3a985f0acc6674c2b83563022614c0cb02d1302e34c836488831a9c6058440984f0d1c401408b850a022a611c5570fba1c92610c3af02cd307e3e1877d0649307606682b30fbe1dac37a800302d1306e0ea8816983307d41928c1596c6168a609c2b91ff1303e30386ca981b160c2d44c0b8f52206a604c2bf1f9d301e3ba8324980b14fc2d94c0383a22f92600c3af0799278e0d289e297ff07d42d14bfd8c06169a5fdc5790b392fe630586ca97ef1a4c1be87c897eb1c043a44bf38d22159a5f7c3850d611d361da874c97db14dc3654be98606)) (q (ReplayFast.packedGroup 6 0x37041d04ac995922b5456f4ac996062c3c2828ac895ab13fc2858ad49bab01f400f8d82964736bc4684adf95be13f45914501960e14045684a158cfa1a0c33f8a149b630ebc6d84dcf80fa01fc1d24dcd817607340fc4dc9875e37040148dc582ba360a6e0c311062600a26dec07d00f606626dcc6830d0227c26dac1cd032d36c60ca819901a607326d7c36911692db633b8b6c9b5719dc35b83110b1219ca6d4c541075e19dc35b86cb0c062b026c7c5411b1d368634b822d0b0617126cfc60308a932662d38c990b5d36761b489f49b2b19dc3048920991712dc6454b498d260c2c1d783a112d20d92580cb4907f22c026c8c3db08d5363e08884ea9af3181c1e943e78d6e35e2049c0931b1e11a429f8f7b07ce0fba6c7c093098214cc6c783ef08cd363e04984770e2f14cc38b4a9f99ce2a7a6c5c41309c5361e4b483a09b073c3c1d182cf04e935fe2a08cb49af73cd45024d7986162eb26bac66f074134fe3bb87e5064634fc2d04d739dae1a9a6b7c5330982138c3738d5b87b6014420f4d538b1208042d44b8f8c062e3a6a7ca71010e25c26a3c3eb09c5350e34a867284cb09944104d3f87d603e42744d3d8a66130469cc053009e13a20afc6031921024e0af809312ce102a699c6750d6e0c2c34986729a1b0f3c1d04cf186160ea2663c2f1055932de17d8b76978b2c843254b7189620fdc5788b2196e21fa254ec4b309622c824a1c6031285212636e8a9c82bf024c0af860508d1057e0498967198e19d40af8cb71092248635b8bc4923f247c4904cc78126259c6614a4380a6108232fc3f90cbd057e0af80930f36259e24c846882eb05d4239415f8126057c4a1cc911ef5057e65b815f148603ec4a186d909322e6c661896703ea34e41918d3d05f61a4c4fa4943996e057c5218499092a2e6c4b881f512860fdc52f415f8126057c2344a43948632de049846898e3258453c8a7b13de07d42e482fb06d22fd2574c2550681253657484dc928703ec328882085170a2c3f44093812618143fd492f8b96275a049c093129a1fea3a3c2fb063d09965b1832481271fec13289430e8e24bc1d78535198e058463885290cda19c440383a30b5a105c049879c993319bc40347478ff612643a34bd784520d6a4c4c30b0f6f1a5c1b0474781021adc3fd8535198e250c24a867708ba112c5208cc30f361b2c07d87470db21edc26386910e561f241cd83670ce616242c18029153e105c67385af0fea07c45eb47b78db2295c6618aa9174612c434284fd13ea136417d87b90f861bbc3be89888e8f330c52080fb0d522a9c6618aa9174612c43a38a010f861f0417d868d0efa1edc4c4c3230aee07c42d449438ff614d44c48c99125f1264424c849125d25064a18940986b039c61a4c998d6e0ebc0b08cb68127024c0cb8c99033126263fd898909321e6a4c4c2650ff6290c29a8d0b1a1a34cc4c481f5093203ec4d38d3906460bec50086d913e9262624c86b70712262422a8cf11e0134e63bc87e710420fdc69c86d9092a295a69ec9cf064934e6553877b0f821d1c3548aa89a672e8c4d34d0d89322e6a685c69d134d34164ef861f13ad1e6617a879899ff175c5784b8d88e62e342d04cf988e62e34325404b8096029267ac69d19551c061b48701111d247e36a891e98e314dc1d78c70977f0f9c5df4989933a1b644c44cf18db2259a677c6d512e133ae648846699cf15fc30f85e49993021c2394cb78a52196c3654c8d83ea021c1444b4f8efa0c8a59bcb4f0db22cda5f0c1bf024d147e646827488fb012c04f4265875a1adc65b847d04ca332422a851f074a3c3c1858be1079d33266558cb704ca3f1c23e8cc892871b744a14cdf96c60c8a664c3ad198631fc664867719be03ec671cb39126d337e6718a6f19be2ab2671c6d514e22abc66fc3f919be223c328c7e90fd61df43e086510645337e0f882f105492f8605e82eb08ce0aa400d809e939b0a94154804b0a39253e178820d0549194632884da8a3b035c04f428b8f821372134c681152109961328cab0cea33242054265996e11f41d686b7129e19d422a8cc90a3a147c145879b04aa112c5208b9b06821fe43da89cd125e24b407d844b04aa2e6c1a087f50fca1ddc1348ccf04ca281c4fa8a6716ba223c1b381f105e2092a132c26506162f82667c3e90b29273636c8a7107f211c24a7c94f0cee3324661494f9f8e095465b847d0896253c5378aad06820fe43fc87b508e1253e36a8c7f14e224e455783f901f615ec1a087f50fca1ef42ce869f09b925064a786d912810a2e66789cd0516335e2d48cd387d2119a668c25303b60ab2667c5830b4e332e1ed8466999314c41e94cc7899e058c294478f81f61e3a662c3f91e451fee1f0846688fb14dc0b087fa82bf057c1d6847d075a331223ec47d198d32de1d686b70a6a32da502ca9b140a2a42663c2f105510f4e35b83d2996b020476284e309ca0f6c08480289917154c28a47a58fca2082355c08109c613941ed86aa87df0f6c271431d8a7e10541f7415382a615d20afc15f063a150c1da809b198e32d47a88199032e1e940df8c8b1581331e1da85430d6e1b2c33a88390a860ed4662c6b7196f1b2c33a89a78932330a2f4ca9b0daa2a6218eccb713a232dc2f482550896269c66286d7153624e418e8a34998b28c454b831d1269) (q (ReplayFast.packedGroup 6 0x14f432e83af0d9612e4182870d150231fc55d85e912de07d43fb83f914dd261e0f6894310711c361858305062619c404b853d075e058429680811bf2119c05e801b17222f846f043fb802a049c6de41ed83da1aa47e389c703da261c354809707f60ebc38649cb8c1e1b2a386c70d0bd1271e0f686a919550fee2af83fa930f07b43548a5a922b2bcc36b8aee8fef281461d45bf86f6282a0f6c5bf03da0ebc65583770bd23f1c386c7f714dd0dde1d7816107463c3c1678d83003237541d780970a7a0584591420787ea2b020f6c09703da052c0b08207152a29f41bb8a8b0966154c28b87cd0f7a30ec1fc8a6a86ef12cc5808c3b0f723cd428b854518f62452103c1ed02c2025c1d7853d0d6e1154307870d06ee081c53987f714c5081e2bd81ed02960ebc25b82070aa6261c3fb85170f9a2e8c4f68e1f1359261e5d184b713d226ba103c4b703da052c04b83af040e25f63fb8a7086ef2a142bd837714ea2e8c258868514ca27cc65b89b286ef2be44c38b0b13960fe425881f51431081e4be8af7138e3b3c3e687e510420fd424f8ad283db025c1d7853d100e360c7878e0103da34cc764820706ee0cba2dfc5bf14b5282634286871411296e04b8499107107061d781611c1e0e8c1e381c092d315a463d45bf8d6e0ebc04b853d12d216fc54b86b7075e025c29e8969169212cc799868f09262f1452d8d3f15652f1636b8a5f07ee17545e24b498d6e0ebc04b853d12d227424e3c1f103ea271c1c0832e952f1adc1d780970a7a25a46a38b49078e070454b4d47812e0ebc29e86b71c1e25a454bca9b0dae2a5a0e0c3af1baa025c0b081c101812b161fb8ac493d3298453e89ef14e63b3c2bd89e89a7f0fdc2e58bc4960f12cc25b8b0694cf0464533449b8936030266fc6711be92ebe5d78ece93eb27d418f4c9983ea337c4104c678bca2ebc28c4c458d2a19cc2c6c58d18891666341859897373b14590c40309d12c0e34a8c469583208422787e11e6a1462554c1ff041e00a23fec2fb0d0e1ff2549c69906f20d8204bc0971985223e1fc888f150f326c61d4a67841e0cd22ccc2fb06d21bbc5b9859910260c7c2cd86a693d3387c3e6473586fe1cd23cdc4ff11e112e630289208707326441041b99c061dca0aec4af1a8d025e0ae8b9b0d520e0c4f484b9012e1e6c5338a93089e2e8c54981b9096e2a1a4facb63104106e62bd8a4115262a9c54389f50aa606e21c1c4b907062322502cc9b104112e636c8ac10a8212e404b8a9b14e21e6c4b8844f1c3627040fa8a0503d20d9c5814a058db225c44e081f50f3615ec5548a050f9a34fc5d18a0089732b042a083af0d6e12e2560c6d913d2102c04b8ac1153629c44e0879b12e20fe4227857b03ea16843548d7b0fc11bce37987e095831b6470d4a199642223a4f4c3af0d6e150c25cc9691581025e04b84b891df249c3ec8556889b0c2c6c38c668373387c0dc4219875e008c6e2409787f60ebc33a84c702c21a444f4831306160c1429b86b7089a28646fc80bd012e36c410c88ef0ff5025e1d78675098e058434889e90a6e28643fd853702c20ebc22e80971b8108660e682189a7f0bec70f84af1a7d387e17d868d0ff9386e1c188d29b9315040c64b03831a16cc1f580f904c923be34885430cea0ebc25f818d023637244f4454b8a96153c47749698c0a115225cc161075e12e4331867109823c3c58189690e3e0df41b049e98d6e27a46c144b98ace12e2581c53702c20ebc4038b0310a60ddc38f4e1783ea2ffc14487670fd5384e22e8dc0812f043404b81989c1f0584700c3af0e3d37d618e8dc9880637025c3c1f5170d2c0e1d78b031b0536d65d785e49b53136c64d864a8e93172c3a44b7b889e11c2574c1f50e8d1fde22783f918762dec3df814b0fee2ba47874d9f8a820474275833500a6291c20f4c999e6a1f82639c03d086531be1fc8c3b15bf326c2d14a9f87f22f120aec15d1985081e00c80231c0105763cd815d0d6e0ebc5608d9f0a6e2a4c6ca8a671b52102c103814b0966113c76787cf0fee24b454f8aa6840f081c4a1c6651e6508660ca81970092049a0aecda9081605746ca821919861b643cd8ac1153629c44a1844f0d522aa42b184fb0a8e3af2344c68909af12c45b9415d9b52102c56f86d91b2a1e6c5608a9b14e2135c0ae8a5e95bf365456f4b238e160a1c0cb4adf875e0c140b08807066a043c7878d8315be1c7c6fa856695bf14dc2958c7318de36d210cc3af02c214dc56f871f0ce21fec29642078c0637220aec3af060a375410c8b230c0632645fe85a902ba081a705c4c90ce5380e79a85168433046410c83349c03049c6f04dfb8cca1f2238fcf0f0e3e0e8a56fc3af02c22b7c29b8cc31b520c2c6998e011b06133c1be8dfa9c031cb46614b038032008c5814dfb80322c0a6fcc3cf1e6137d626386991b5537c61f98f249933180c6e48c9906220c4c2004ded8b0616aa6f4c6031819379630185ae89af12cc227850707e6135c23887b30f7d37860ca819901a602826eec4b31d9d376e00c80270839375e023824c9b932b7c40385a89b3b084c2d74b238b12161c6e44b118a12142c46b4b0f962214345694adf8cde16246c14a7795be29da581c1271b612b7e2868a5095b3240c46e850711d52b2659188ac958f3674552450195922b64563850095ab) (ReplayFast.packedGroup 6 0x36bc203842c9beb2b9447b4dd5870e254a6d7c6031b5e169c5c78dcd8b0e10b26e2c1bf028d36be6ca8ef0902336bc4084db18966136a6d7c6d518f731ec6554d9f80fa03026cac603181a084c38d4d878cee180c5044d7b80da09426a3c4c1098a3d4269fc5411b7a04446e64d338c5218b413d41cd817a0732682c6670d9533ee234800e99bf0c2c4f74aeb8d32382a4bacaeb12e932de15582ad05d609ea65ac111037e15d40c8852109c931ee52e84fd151d060e2af872b030615d2103c20709fe142c529472b8abe1caa631c6d511a530d635b83af119d307608886e6982b1df440e86a697c318a42f94bc38d2a2f0a5e2c95517352eae30185a8960b02045824b9b870621525cbc4c717552e461c1842a96ef2c2c3654b67858a0b2c2f94b498b0a180c606862912f217ca1c7c259071d2cfe3018b6a964b077c13c4b23860a0cc2587cf210b4d2c2e8298196960b0f6c0144b0381ce04ba0afc15f08c92c06875800e949b0b5c31c499d949a267257cc30317552bde03c848d1869282635b83af14112b8634b8a850ce52b5e51a8259157929365af825914992b1634c8bc2958316a4337832e957317dc31582729567041c0144a95860e0c240144a85861a2a12545c04d16cd2a16187802894ef233c53ac64711af3d3c00748d591aa142446b4a6b80b63072533ca33077a27fa532cf5506b9298e08e833691ef1504762802902121392478c8f711e22c3a52bc45b099210b2504c6cb0a7a330a4f7c69906c12766087833691fb23f452e8a810a0e2a9247eca770a16142452b48f795e62c7c2838b3e91e3142c2848ae08a97152c47b855311e1151e47e854711e9272e028841d024e0c0c52349c994460ef44f749c581de03c4339499f8c021acc36549978cfa28220dec1bd0181063e2a1818e930b0f341ad49758cfe2c924b4c3b50b0a180413685f312d205841d282d70a9125a66ca85850c0209b42fb846507b608342d649438c020ed435988cf8a7a1b2a408c8ed11be13f447a41c1812e12640e0470d94be141454841c183821c065d188388973233c36b88d28383025c24c81c088ab27bc1b489ae87f701bc0a0431d803a0fea188c3110a1613fc56b4311959a1414582420794a2141453941c1907207043548097075e14f435b8455040e19c423f84e2840f025c1d7853d0d6e115410387011c01081e04b853d063a383a0e0c6a902fe250c1038097038225a418843838d2a1712188c9d1062213f4462431191b61b5c46f42078926025a0f6cc15063d05fe0f680970a7a081c0bf8671061613940888985132e07b4103817f012e14f433884e309ca04444c2869d0e1a0c2c1c383110236086c6d78e3d03ea0e0c1d786b7093e19e429e89ca870720f466f431d8ce20c740b089c482ff081c34e870d03da19e404b83af14ce12e453189850daa3f1c2f4897114e211a40fa844f1c86201c0bf8f4310220e1c4ba8e9882ff052c33c8097097229c429e8a85152205fc25b84eb1d9e0fac1c149978d3a36bc36a8fc7140225c452f82fb0bae2e1a4c2c2070d3a1c3463f48118cf2025c25c853d0d6e2cd425f869902362044271497d8af62e5a4bac3671b5e06fc53542198db62ae2103c70d03da19e404b853d14ce12e4103867105f21994188830b09ca138c07c811102360fac799821b070e2b2471e8975196a3a6410c897d132e07d44ec497d889e272464c898484330584296420783da19e404b8a67097214f435b8207166a12fc08d84e304321a64408ca471515086638686b703da19e453380970972081c59a811b0a7a12fc27186a907d603e47a18a6304320ebc6ea86cb14ea0e1c5648e1d12ce190430b834516063a647518cfb055e2aec6e380791a0a12344088264840f07b433c809714ce12e4531870d150a29947e3899f152a2acc4be814b093e081a559c097075e05fc1d18a97878e200254ac0970cf212e45318a85037e14f453a838715922d142758e3d0986014c545c49f083d299604b8a6703da299433c84b914c62a145d18a74950b025c29e8a7d8ad215d2533ca671071298e04b83af098205846c1802714c51c062b4870094eb0ebc0bf871e94d704440a14a6792862e8c04b83af0a7a1adc22a860f03da299c23f818c94cf025c0f683af0a7a1adc22a860f1c021c040b0856894cb318c5a24207840e17a2531c53d140b119c29649c58ce22b94709852c933f26fc0fa896e92fb025c29e83af1b0600646f047018a7a1c040bf857492eb25d40fa89c492cb0f642174801894a20024a9c251119a092a447c5cb16a91c360f6888f0e19081e5478a6f158629742a98206911f19e404b84b9075e0c1408e86b7168a198c24f8d9e8e1b07b41d780970cf214f435b86cb0c1e0c141d7811d066a08646ea80970a7a299c0ff8b9b15511c0623f84ea86ef205435341ed83da1a747e3837706160c1432e82f903da15ec535882509721c344be87010966298c4a989ed03ea223a380c96513e629940fa870092fb26cc4cf89ad09661a0c5bb470d8d6e025c29e865d075e1b2c25c870c86ef07b434e8fc7140a07b45358377012e0ebc24c869d0daa25f42f44a6b99ea07b21bbc1c106ed298e2bd859894330bec5c34a05904a07b24f4c06f0291261e554832e92db1b6c4b647f78db629fa0f6c1ed12861fdc4c349c787f22b123fbc6b7012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x338c33a86790cf631fc07d8caa88f306fc24c84790281196e35f86468b8f171c35f865b09a60f3232dc90f0cba1b0c54b45c78d7e0f3c269c2ed1c3d0e0e25284a30f9d06f61bc814481bf3ca40de869f01be19dc33a86790d7e2c541c1843d086e171c56c84a50932106c5bc807117ba006c21684d31e3e196c06044d3974a03e4361821f09a5171e2e387ce91b7011c40f47cf8cea19e447e47278cee19e440f465b85da191a2e3c4a5162a03e433b86550cf2196c24c841b16f211e40ed8ba509a615c427c44d389322c5436086750d7e15d4612855f068a05dc78c82ed127632e4323862b127d11e636186bf037e087c0608e0f05da050c32382451e490e0e33a8a5c81bf1a7c06f86751229037e34f85d309a613542e386770cea141c21e8aad0ba62c5407c86c10cb21b0c33a867b0b9617544ed8b55167a03ec4a581bf0aea087c77485450abe020c06b814b166212ac060851708f212040c7822b0f9e316c5bc899907061c9c6298c6b17d6037c65245d38cee19d433c88e88b8f19dc2e388e70a16236c2e988d891cf19dc33c88ff0bae239a47fc6770cf22b2c2e98ace91d32c4c58d85d515a1171e33b86751216245c2ea88dc837b3ca40de842711d2171c21388e9093e19d448186d9123523a633b88e911fe127c48689070b9a242247fc5091202172447f48e98cee19e447485c911cd243e33a8cc292031424480490d8ba6172448645c78cee19d448789170b8e242a0decf29084e19d40de869f156906f60de869f16fa250405e806f01f205bc4eb849f039605024a0cb7d0b8e19d4641894b093e2502641c06f01f205040df867519052df633b867515592b761bc8adc837b1a7c07c86770cea19e433d81bd1626275407d8f2b128906f658a806f1e5203e421381bd02812c5607c86c10d8619d433c867b1b7a2df443f41bd8cea03040de84a31e62275e33a86790cf6275c2e38b1b01f6276a4ebc6750cf219ec58a80fb13ad3ce674486369e63251c2e3894a9e5b24dc07d89be9e571b043618dbd037a1b043618dbd1f7e066a794c6750d3e2a3a792c2d10549243e33a890e9e3f18b4143454b8c5a191a2a3c54b0a8e2412633c44f18cd018e33c83b500c51c6600c87189e3b01240524f1b841a182c2d44d8b8a7e362a70dce1b00513c56125824d00de0e1a493c057019a0ac44934b4d969a420a789c6790d6a14cc3654e6b8a8239aa707c0411c1d22ee1c585e311753c4658083db001d3c2e25f845a8de712cc2bd83f90b3a113c3794f07966a14e4781c05109c52f862c58be09e0311e4024870a9dfb150427443bb86e60eea12dc62904b50cee19d82be9def01fc775c2d1050d3ba636186c103290afe15f8222945b2adc51683bd13f13b86168827a9dbf08b41254edd87ea16724a4c0e10ae924fe4a4844f127d3b6e6958d7702e635f231ac2d70c693b6639f876e9daf008420f49198db62462764c0eb025d3b1e29c85749d8714440b34a3d850228f275bc1e718113ab6221908a9d4b021c4534e9d802e3a721c8c2ff07213a8e03b80751a6d04d60e9827f02693a76012841e912f226436d88969d370ac417341278086049a74bc3e10865176e2da8bdf0ea61fbc2ed4e518bfa394214ec46105393a564f6836913593a4e07d8b5c9d1710a454289ee9d13128c0604e8380a6086a1efc37f07bd3a0611580c09cff2a540148103066139e619786c70b510f7e30182111aa63bd42d4833307be014408180289cef04743aa4cd38cda334c2964e758ce2199427c4e6f8b161712735cec509c5399e36484e49cc7118c2934e5d80a62c1272dcf390a2d1bae1ea803f0dd5396606e80c09cab01fc16680c09ca7035c23c809f00361192728c5850be5312e2998c4a9c9f1bec03046e58b160db20f9c1f30dc939362068bfc9c930bf43774363875a0d8a627c36d04da35d21b6c60106d921ae0e8886b189d2f862fd8be0831f026c0c749d9876627621e0c5410781149630685249c8b182c6404c41875a3102045c0c901151cae298872a890f182c2434b2387562c8a422c677108908860d082209c831d3c37d8169000a1b424f1c07513c538fe0228f449c7b30d404b4e3b85e208241294e3780a23c840914e35808601c2719c3b104120cba716c5a71aa61002586c0fb107d2b361d886ca86230c442af8acc95bb01bc0a24acd95ba2b342868b0c981333946fb8de7181236b2048c9a70121122603d8081091138ae03e80810a59388e34b8ed09c3f0b5c3234e1b950a2b124d9ca0106d22702254c4a91365384e11483cc93e7116c338855c89530da44f9415f8cc6199407b40918c0619dc0af83b5041a0bc42d482ad0cce024446784a8905f234c36a882e9c1f03440504df98b0e101c2d34d959b2a2e3a563cac718fd2c7e5938af309fa2c7a6fac639149a2f5a563c6d506d228024dacac7136936be2d785a90b0e10720afc6031aa636bc705815f171e101c47b8d87941e21ca0afcdaf1c1615046fc86031aa6191c0af85a70cda161c2c284e90c72042405f802882bf37e430186471b5e382c6a9840702be18e405f88f682bf36bc2038e0b1bf2180c3238d871aa6161455c8df502bd382e30184191b3937e66d786031bf22e3c6068583080e08d43218b909c072adc2bf8abc9c0319bc330835e9bf336bc2a086031bf2169c33684e29bf3) (ReplayFast.packedGroup 6 0x3474697830117162e2469885b5039e011c30b813d00de3454691833f19061d3c7848ef121160f6434a8b9109da19b4337813101ca311a0e7cd2f1a3a34c42da82c11a4e177469584370bb6090c1228d211a461a942ef87ed1f621e8419d86d1044634940e785e104ed17766938d2f1a3a16d431e8d21048e090c6918d1b12322f7c3a987ef1a5610dc35285dc8bb7346c48c85da95db07541598d2f027a3454691833f043a1d3c3c2882291e30b4c06c87ad860203021fec3fd0265188606c850780fe31b2188c3010b6a1d7469842238156088c36881d11a360914691833f1a29089603b81d517c906b669880bd091e12346968d290852109c69581ad0b162f843d6855f095906b621387fb1e2e30142af892d11e218841888aed1676141c58c405b9a3a34540d68d2d016a16c427681d51a56089469282c91a420b5c6988d2f00b609d421e8cd4844b0abc0d5834718a208920c9c2b104fe064c82a45bb85a62e2c5c4802301e616ec3398ac50d2a08ca2ddc0e5004601f427682d317162e242dd8233067232e468f81310e461bc43ae8a2f018618ec17a8e9b1a4132e61ab82d303ca0e7c13d85eb172e2b147a84ba59f863b3419c81331a291d5e21a80c301ba2e922f7c39f0a420b3c64a83d10f3a030c5c58b8906720d5c1ac86731a2a17bc2de85eb1a5231cc6988079091a13b415b87571967038468c474b89da0b0406e81f7190616d469741f78e961d3c7fd87431e1204cc097833f068e000c07587811a46349403e82450f3a346c0608d1f059207dc6904c8385822f7c1118d1b067e0914691400d801a1b42635c38918b705bc0b24c1b85660ae469090d11a3d1d8e523876298232e2c5c4908302d2346c01581dd006600a45238d269807003410e42e384fe0b8a5f9c07718352c5e3ce8d1e902f11dc665461181ba148e180875c80b7184416d852300b6033c68c84470ae22fcc4fd86050c8d148e31e85b50566148c68b81a51a29148e40b8d1f18261d4c3cf86250bc2178c69485231e2d205e3ce80d90f133464311c19f1a2909d605485b518261d4c3cf82770bc2178c6948c111e2d073e31e83010566073c00281d51a3e0b3c13a827d05c61db4773806119aa0b3c72c42778c7a16d415986230f12075468f82cf04ee2cbc11147898c7a16d415986d1202e435213bc7530fde1b542ef405b8c7a16d4159805b00ee01d40058d1f1a2e2c5c368839f059e09f43a982770f3e1784312405b8566016c40b896b18063d940e781d50fb6346c13e8d1f0c4a0e5c3a8895d0bc20e746c1408d8b6a02343c44c11816a30940708d19033a068c6084c2587c218f42da830105662e2c5c4879d1a3e07546098b170e9e1d4c7d8827f1e121e7c37a8d1b0c4a17843fd84771a4e097466a84471dc6091478684ed098e348c68a8e3f067e03940984c119a5a148c68b408d8002002c0464bf3819a33542238956974b422466a4b119f9e34522bec3010c7a1bfc69041f783a609fc0fb90550afa060256cc4e5078204aa46ac2f501ba094a286cad911aa2c4428688e4966f0cbc7a3804f024521264248b3693ef27dc1de8a2a970313d427b81e696fb310c1294b3d94ce2b0a598c0cb03652c6e7968a809137226c4764b15950a1572581c4b70a292b3e24f8cc295973c243754a498e3a3fec4064a37809204a2506c05102511e261608788909b213415549db809a1c9a458c6291cdd226e44d88b093af037471a49d583ea25c24cccf3317e62e04330894b911a0d124a2c173002522362fd8b670c56191a440c14f1e7521f61cc8f5690f32aa419947078e0e106a434c4991119218e08e8862907b08b41284831906220f2431c3b30a8236f230dc015003e086c426861a90bf020403f81d68a07140c27f85091101140e43c850310f9136625884ff09b120c6418886910c6217c428885784b2020403d807f00fa021c6a58d37089e053c42b4941941a3b6a49fc2111bd11ca620687290e5d24ee206818c911b1b7444643f180f601fc1f8484d802a007c426461b876a186a180ca0f060121b636d886c90eb01ec03f8342909b0bc410d4515889e36d428a48278cda17da357c07b00fa06444134691846e0a8a347c3810d5d0c0618088728c3701ec03f8a488a5f186c2fa430186020e144154301974621d449d8851017e0f3400f884d0f920ef434786910a5e08cc2b488610602218a49dc0bf00fe01f439683cf1bf60ea2413ca37104d246668d859b1a4d14be040807d0cc614bc48bc5310a5917e605f808100fe17e248ac1730369243603f807d075a0e92356c07f00fa0eac3564909817e0f32483c6610cca39e241bc22d05e2181c125824d06f22f74151864701ba20dc6994905820a05121d3c02504da0c4c0a883a702c61192480c07f0102054247fc26d075a3104474c2ab01aa027a473c6db15191f3e1fc864a8c4f416c3134657837e338a2e3c6d51521039e073813089ab193c18f40df81be171c36a84d501be171c284850b120a237c24f89188b8f19d446844d581be19e447686750cf21b5447544799eee1672147c481051d0e0e33b86750cf6275407d894483c706ac58140df9496243c24f80df0706171c0f184790181115622a8a8083c719dc32e86c30cae19e403e807f002a00842108cc1182231e465984d50716078a23cc90f070603e433a80bf08f2)) (q (ReplayFast.packedGroup 6 0x347c6098fb10dea1d3c78480a9057e04b4276800300ca10d421d908b1a4d02de37e86f10602030431f82d51a4234c4046c5dd04e9018669783010886349c66a80571a3a306c0308d29011a34c48708d2104ba1bd47d8812f1a4a04c468c8ef7016d04c62ee81a1162104be18090e11a42177416b828701823b2c68c84a3025e34b451784270acd04be0d1899a811b01846948d1d19aa110c6938301086a123409780c1018603843c4808c825f34bc68e85b5091a335401980bd03f634940988d1f058a34842ee808d01eb06ac68a40619a3a33542218d27006634bc21a80f51a6216d4030812f1a420b1468f813198263ec437a8064825f34bc66a85dd04ba1bf4378827480c3110c69380331a5e0c0421a80c10e2a125c06180e11a421fec0308d190c7a178437a86fd0f421bc413b880b1a4903d669783010886349c66a90e11a42097437a8fb101ea030424b84a30ff617b468f8c130b6218da07accd51a5e110c693830121c2348412e86f51f620b5c1688d25016f347c36683471a2902b666a80ad0886349c019843500c21bec3c280b5016e0c042478d3101ea04bc68e813105ae2c446924131860202b42218d27006610d403086fb0e7e02d469582871a3215b40dd412f9a5e34ac16a85c1046e310c6918339104503d6870824d05aa170479c40ab8602438468c8cd51a4202ac06080f51a3a04bc1a285c10c6d04be68c8cd501562e2c5c485670aca17045c082330c6e34ac0a086e709462e8c28640f59006309c19c84a081570b5416b8d1d184e349202dcd1500b202ac5c58b8902620b9c097805b1a3a17046988d2f01ea345c03a81a5039e25ac378815b1a4a0b0c13a8d2082b7345402c812f17122e2c173805b1a3a03d468b81a5015601d40e7896b0fb6418c7d78d2f0b8234c411585c30b7a16c4098833901ca009400b801d004615f41e883891b822f3c07b84cf0c4a178478b856902b5073e173805b1a3a08ac11140f581e603d407b405b80b6335417385b102620ce468a8347039e349405481a51a2e0c6c68f8c131f621bd415c41cf9a2a04c41a38d2501560b9c2d8812f165e0b241678d211a3e17745f9405b826234540e78d1500b634640cf812f05ce18442d882c904560b3c6908d1d1a3e1774112412f825e33540988d1509e2073e6928347067a073c68e44f1825e33541738025003a0374060879d05ae06b4771412f825e02b415cc2b9211112865ba8d24825f009407280b51a2a1bd47e1812f09da10ac0988d2b1a5e13c469685ab1a4217ac25085668bd71bf437886f51f6202b417385eb1a3a170413a8d308bd70b9c2d881311a2a0d1c6098b171a4916ae68a801d0b550b9e68a80e5004a10cc21684ed088e335417380b5015a04bc7c085ba85cf04c468a801d05ce34842d5c6ff01c6349431f83471a390b9e012842d088e33546978d15003a1774173819f0356346469280e10eba07ec69842e7804a10b421a843309da345405580e5025e1dac78480011c9d04c668a80ab004a16ac215842d09da16c40988cd500b6184468c819f04560ff468e413185ce34842ee80250b5610ac69581311e121bec3458d2e8b5710d42d58f090df6111c66a82e71a42177484445bb888634bc83c8d268b5734540128b8b171216ac69285bb016a067c0d28d191a2e016c07980f519aa04c4219809d01c208f469841319a2a039427681308b773454072812c8b57345407281ab02590b9e68a80e505ce0b2c16382c9058a34c468e8d251a3e34bc2da8bb91ee61c8c0ac42e7803a1c52161c2e71a290af67c18cd4843b0d1c10e42b9862234ba046c08d1a5d08f60fd8d2e8447007438840f78b7a170c33940ab857202cc05580e50b560ce418782c31a4a088c68a80f71a620af415b8d1f1a4225e468d823d19aa0b860188b2b025903de68a80250b8210cc26585bb01ed0b0e18782e1057200945c58b8905860aec6988d1f0b8217ac56284328c23007472c42238b563454187833901660abc0728025003a04b478486fb0446347c060839f0eae03dc265842a8b570ae4157801d00461e8c69882b70e2a3482170c2b90b5634c415b82e11a41056e696815b1a5116ae15c82af20f50ae660d8d1c8447088c15c8d1c80bf067c07280030f02316c02f43e59a5e18441ec8d271a5610dc06e801b00e20f9402d8143048a24642d58a588c2310b43088d1d0602037474042bf868e314415f461180b634642158d15033e13b421685b101ba188469886111a4a0c041a380c102660b443918d1f1ee62ee2310c05b1a3234540cf874a8583190c256408d858202322efc1eb04f5177606780cd1a32016c66a4275856e09d22edc0cd21050c4621e8d2a85cf0cf411d8d2284eb18f417341fb860203043ce82af05a60b2468f8d1d1a4201dc0ea83110da203345f2875304ea1e7c21d81fb1a4e178c6948c251dc90b8618081f684470ac469081f781c618fa02dcd2f00b6036418080c105aa34c431f8d210c7a0abc72a8d1f1a2a08e40fb8d1b0f0609fc3b682e083ef016c4788d251a5e08fc691833d104634aa0e7c23f1a45016e69584471a5e016c693843701b2073c46680711232006c2168ded11b1073e68e81cf0c42347c1808aed1a420b2c37c405b839e185c68a806f1a3a0c0406c86211de2422c68f85b109da0ae45768c1303ee348402d8714839f) (ReplayFast.packedGroup 6 0x203213bc3f91b5103c60788ca884470de4111427586fe14e408b826389ca098633884c3098a21e212ec2d9149a0e8211ec4250d3212fc33c840f088a2a14423890513de079c01442378092147204fc049013d089601e842e84471a54116836106b6337c338866b0cba19bc7ab842901822b84164806901ea0922110c5f717a20aaa001c0030b9e08842eb85d1168508862e78b4b0b2e173c447421d804e09cc13c82d1181d07ee1bf89d883ef180413683ad0555073e3028ed48367181c1058cc6835b12fc261842a832717ec78c825a83131acc38941859c5a354c1f184011b3905a631486e482b718ac060413387f21672098c415187d044e181837502260cca096c30306ea157207ec3b5032903d602780450289030e181837513dd02de1d88209077502d661083a08167009400d8120815f02040c240ad81da059a055c0ab120623ac27d88f2815702ac3cd88e481571424471408d8cee2fe2044c4bf1b1501e633d8acc80cb0ecc1e2406189fe331202fc2f10c8d016e300826d0bed00ce23083708057085408f8334801b19bc330835c801722d446983bd116d00261a3886a800b0b2c1304003909e219c5718aee800302246908001056a34941588d1f056e34c41598d1d0166019406180bb02b6335402d8b8b17121704766835706b231cc2768c11174a1bd2000c06501c200040ad80091a52346468a8cd5000a347400186f51f863ec403088550e1e13b42d8800d1009002668a815b091a122c00440039a32001468e8d1502b6335403280c302d201e42dd80031a4e3bc484585b109da39047848804800b056c66a80891a42002c03280c3000a346c0ee87a31a5e34c40468d2b0eda10f45b7400582b633540448d210016019406180bd21061bd437e90130de200ac68f8c55000a3492015c6fd0de20224690800b00ca3b346988d2f0c7a202c1a58d248017000419c800b1a3a02d468a80650186056c15e400b867202d468a80650186056c66a800b1a3603840718d1921060b847f2805f0dea1e043788fc3026613b4697802b1a6217040558431015a34b2015c06501c634840708d190c7a123c4058d2d0bde3492005c065046a08dc659815b19aa073c02f40099a6202ac696400182620002002c1d30325000600580051a3a000403280c302b6335402b8f61005600cc01880f51a4d000668a8065018602f40ad8cd500ee01d405780010012347c68b8169073e1bd47e1885b025900160058d1500ca02dc07e80048263019468a80fd833e32ca002c0891a42345403280c302b6335402b87df1fde3d8453586f5202e001427690890da210d42d88430816f345403280c302b6335403b8075015e347c68b8c331f050226071806480170194061815b19aa015c68a8d250356002c7f78fd90fbe1ce40448d1d068e02da044cd151a4a06ac0ad8cd500ae0194061800b0fbe1bd403c8d27011200ac01880f59a36077403280bb00b6071a044cd151a4a06ac0ad8cd500ae0194061800b1ec101e60ad8cd5006603d2005cd251a2a0004004800b00f2346c07a86f51f863ec410e8d1d046e022469140f580ca030c0ad816919a901e60328d251966056c66a80751a2e01e46948009000234540d580650186016c0c4908302de1bd437d816512b21e547e1873f071234b440281bb0a9e0f0a05bcd1503560194061815b19aa015c02d80e101c63464690898d0442345c6358b3080cb03f403280b71a3a0acc0ad8cd50bba015c0988d2f060203041688d1f00ee03d47f78bf31dce16c412e8ef11a4d03d6098830101820b5c07a8d24826302dc0328d31035a349468e82b302b633542ee8130835b03f40ad823d19a903f603280b71a3a0acc0ad8cd50bba04c4692879d1a3e03f40d68d311de2349c01981690dea34bc7d885b5182506b607e8d31091a34a47ee8065016e347415985dd02b633540988d250f3a347c2d881ad182621547d886f50b7503f603280b71a3a0acc2ee815b19aa04c42918d24816f1eb41668d1f05aa34c403285dd02b63354697863d016e346c07e81b30bc2178c3b68d291dce205c12e8d26816f34bc0ee806502b633543d680bf00b602dc12e8d2700a6071e1ec802883670ac417140659a42019469741a3818200842164065860201940fb8d1c80cb019418085b51a620b2c06040658602056c66a81a31a3a32ec0608d1f00ca304c7d886f52112056c1888cd483470c0431f415b888e0f9202fcd1f0c460ce469085dd00b6068c69281fb038e056c1aa83511a2a304402f8a0282b734840d18d250c4606c419c85dd00ba016c691822d027e22dc465838b1a2e05940b781b30e7a1d043c186f102b60dba0fdcd251a3e01f468b8cf11109068e15880770c4606c419c85dd00ba016c1a9835906ae068c68a813f0dc607ec608822d105907ee19c86f50df63f0c39f8133037613b42b5854d0ace34b20e7c22d1a42073c0d8805d027e232a0e7c2270452348c19c85dd0346349415a81c704e609f42b0876d1dce1e0c844836f0ba234ba0e3c623067217741c48263038e3f9468a41a39a46188c0d883390bba017402d835906ae345409f8fe50de21e1c1b7815b1a3e1abc60886f50df63f0c39f898d1662264c68b415b8bba3a6c2e68d2e826334540d58b10825f16142d6406599aa34542ee8d21058e34741648d25068e0b2c69885b5058a))) (q (q (ReplayFast.packedGroup 6 0x52c1da89411ca60a7c1478d9b1b021bac6cb412b825604ec000829b1b1904ae66c829b19ed00d62b88101013a15ac276827d0256067c0b9819d0ac2004c39e8035005a3f642a782479ae204ec670419f8ae213b42b5819e83573c84506419f833e153c6d9419f8106052c38e8287201204ec1238245128238643b48e0c825713b41da83b1075a282c0a1814700860374094801d004a03bc060814d069e153c39186f1055e0ed413e82e90256386406482de829b1a647dd8b14825705cc6714101813a0ed41d883ad04fa1cc42788571166a04ac0828615097e15ac27686c30d7a040409d833b1b5a377c6f9819f09ee3bc42d883151bce06ac19f8df7029a0ff219dc7310ad6185459a84f10ae2040409d828f020a12fc36186bd067634d41c98d54896b18fc6a4439389da13dc77885b1062a35240d584b5029a357219dc731166a04ec0f484f10ae2041425f856b09da1b0c35e84f71de216c418a833b069e0d6c1a8c90904450cee2a787231fb23dcc39e85611c3a384419d84b5029a388218ac1e701ee08b418a434f8796372c6e38db307a205cc49283bd1245040614786c30d7a040428e42879fb23c2439e86fb0ac20fb46744101820a12fc27684f71de20f640808147020a0d3c1a8863503ce07ac1434351803e01fc18a8351050f0e4c69a8d5d1a9a0a1c6a4439387261a946708db3005a2512352c54f1fb21cf42b08e211c2a0a1c708451d828e0a3c0958105097e36b46ef8d3b033e031c27b8ef107b214741a786a5003e0c541a88c088d4b1b0c35e8eb70c69147625f86c30d7a04061808c44813b15ac37c84ed076a0ec40808615166a1cc409080e501da02746d68617026a33946ef80cb100a067c812409d876a09f41d886f90e26040409a809c8727069c0d28dca826b3bb4278409d966a185409080ef01ca007439884bf09da1b2436186bd0aea3b9430b828f09ee3bc44e2809d0b061474237849b055e04d46d98e2919d2350402c81a50e560e4a09ac07502e6067469a8d631ad6336424680cb0ed504061d686f9076a3e341d881250e2613b4363810107963d5c1e68f5505920ce40e282af05ae250472985f50e221a9409a814f02e223e470a8e2f0bc638a2388cd7d1aee35c46c68da71b3601d40ce80eb019e123450b41018e22040438946a58d4a22aa080c3ad0df20ed47c683b1024a13b43638eed128201ec7298295053e0a6c14780d701820abc08082d50bea1d046bb8d931b4e366c45d8d888e8304d40b88e211c52385445d8e2e826b377c6d68dff1bde2bdc7034101826a00246ef8dad1bee37ac0808de6801301d40b880e91b6638847148e0d1c4a384402c83d50076002209acd7d1aee364c6c08d89026a3632398c4bf0e5d1cae36186bd091a38bc04e8ef08e270ed43548ce28e230ed436486ff929207142ba46fd91d6226407d88ae8df30e542af81570d52131c27c86950e1e1bd624f88388dc7054c59a43958d52330a15fc78b072906ae0d582be8d9b1b1c36646d18db22322366c2f30c8d1abe36486c70b5a04bc66946a5912603ec45c468d847e0d92345ce9514dd1966263880e869f0d3c1e5464393ee2aba0a9c72b0abe054a2efc6650cba19ac33885de8c83059429640f381e605aa279c4b70aa613ca31ec9970d1a287231ac105022a00a22b0c19d0ac10f5e29983d681c303843ae4625819228f203bc077124d188e4318d3e830714f40c141c18b2e07020bfc59702fd089632c82248583038c160402b876200aa002c0e30009188629f8b208b771a742dd45fd8bfa1dfa12dc5fb04b518660398ea28c2b12fc783452381c2148a147c0d7051d184e29c84ea8c233c844e545ef8cf621122f6c30f06c117ae2fd8ab88bbb181c65b45cf8d7a2c2a2e6c53d1969170e33d8af88b831ad45cb45bb8cfa25d22dac60b129d16ae2f88c6d0bed12a62548a988afb013c7a2456d833e06ea2b0c0c71229153e0d28ec882b33f6480b8c0302b111ee02683db08f6107a2a6c66318b10896330866f0cce08922a4c11b0212163224bc5790b9213fc24b451d87b23eda286c60700c5125e24b8f228a13125c4ee44f5822205221ebc717102e0f5a1e9c60d07a513c625f8ef30e5d137616a825089ab19e439844a188363ae224bca3f0f7d11461f58b8e886b2524255435786ae281c1d0442f81f613720bcc0fb02f110064de89fd06d22afa1f2c3e516aa187c5ad43e58c2a18645a943d193662b0a1e2cb5916c2184c5af43c3950603ec49c42a3855a0a8c1d68ee085a317dc2f882d10c6d0df629f84e286eb205c0ab436f8b06350a191c2fd06450d5e169823286ab37ec1974353897e16cc271805116d10d2e2ff8920825f17f4097431183ea1f8c3ba82e789aa167a171c37d14150b8605381d683170b5c17182e7079a05842b2807d03160d14517418b85c22dd416b82e305ce0f340b085690d321adc18583110d7e062c27a8672831719040c5431185ae0b8c17383cd02c215941cf807d0622162c2fb849b17750c4616b82e305ce0f340b0856500fa0d1431a42e79802065a171c5370a7a1592170c2d70eba1e7403e854885b302cc2ca8f2f003204820f6c2fd03d90b362e48bf4858b364c6c68d7119ba35f46138d84858700640118122857b02f40e242b981f6307a15bc0cd21b230a209ac0cf071604d2143c1d508a2) (ReplayFast.packedGroup 6 0x2747c6800900220a6c69d82971bc600dc2b5827d079637dc0178ddf0342004c0638941027608ec604402f801202741d686f9076a3e34008828d1bd637dc15d829b0c3234ec07184ed053204e409e8e051aee36b478281af19ca078c02c803f018a3f640188dfe8023002408083ad0df20ed404e8f8d0ad637bc008802f007600d202bcf9113dd00ee15782b5079a37da01ac3671b5a0ce427683b5076209f401a8ce5007602a406480cf1a76377c14f81371bc61c246bb403b85be1db43b78fd90e7e039c2b68d77026e377a01ac05d019a2d340a381451bc60a6461884cb08b500be1d686f9076a02747c6800900220de46f94011813a0eb437c83b51f1a00246f7856b079637dc008802f1be500c62458fee805f13b413e82b50062377c09c813d1aee36b4672802f1f02078a008c3ad0df20ed47c68def1bee0ad41d883671416004425483d11bee0ed413e80311bbe0a6409b8e05035e36b46bb8555006a0cf469d8709053e378a01ac07301920b7c3788bc08063068401d4011875a1be41da8f8d1bde1b2436186bd04fa33940668011055e00c43b88b571a7500c61578def19ca03345a68de280230eb41da8f8d1bde3394066827d00220f2414f8df71bc60ad45a640119f1a0f246f78d3b19ca37dc064802d056a2d42004c0110d9200244a4856b0df213b4782803f00620ba43d640319d1a3a1c02b8dc28023027436480090aea25240a581010ad61be427683ad00623c1401a803f1d7a374c3ce81a90a9e39cc39187251ee61f741e58339079a0b4c16b8e570022019c75f8bb90c3e156a01ac6f909da0ec473a879d019603846ec81a90a26122c01a87d50fb23ebc03b8ce1027a04dc5058d71015e2f244f78d3505a60a9a070c4ed0f3a032c15886c71e0a112c2fb86f9076a0ec413e81a50a9e1c743928f091ff61d0c3ee803501ca03844f180770192343c6b3813d026e0a7c74f8da31ef204aa070c48d08a63b0412f80e1029e20ca072c54f0e3a3ebc0d280eb02aa03942468ec101c2005400e887b108604a407d8da281cb153c38e8f9b1e12069415889e300ee03246878d6703b60a3c2378eb507aa115a065ce7b1b7e015e0d480e88063027436480090aea15ac37c84ed076a0ec413e80311ca60a5414f8057034e032c09580e51cf603a46df412b9c8e36dc074c5130916308c2a740e589da074c40687591dce3f642ed854f19c2376409e8513141627cc2548dc6819739cc7218dd303a629242a740579d5e3aac0d485130916155c3eb8fd90a9e372a018c6c9001225242b586f909da00c475781a91b963c142a7803f0e4a3aac3ee80358a26122c2ab4031813a1b24004857512921be427683b104fa00c40648035141627cc02b80af056a153c5a08722815f371c6ec85130951015e01a80c9056a015a03ac1fd041600a202bca0b0d9200244a486f909da0ec4782803f1d32374c1e884a913c6155475e403f8d8e02ba01ac0c9056a069c04e86c9001215d44a4856b0df213b4363813d1e0a00fc02b803500ea02be7ee83e11e323c5c24982670be618bc21640759ba634246158e5680af37646878c2f1cbd00fe16d8e550d2100d603a8513091623bc4f1805719c100c615a84ed1ace00c409c813d000234d466c854f019a3c244f186fb0916123c3908d631ad602bc6a440319ace282c4f98d5507a212a436985131ad6358c77b80af1a9a05b46a44009820202742b584ed0ae200d40048031033a00fc6aa80cb1aa2033c0b940cb875a0a340718d4d1f4235741c5816d10a212d201fc09d020215c401a8009006215ac37c83b5076209f403d8e53052a0a7c14d828f01ae030401f8a37028500fe157819d09da039401d8dc300b204aa01dc0cf05be3b640dd403180ea1be427683b5076235047298295053e0a3c7148e151c1a38940e9803f07aa050c51b80e51b66016416e854e801300d42b880750202027437c83b50762002402b803b019635046be8e53052a0a7c14d8a37051e38a470a8e0d1c32039471281d300621bdc2ed40cb8ad600d400484ed033a032c07481739a6a40942a740e98ae20274004805d0ad6050402b81010df213b41da83b104fa01ec7298295053e0a6c51b828f01ae039406082af01d204ae03a8e651c723a1c7428dc303a62b2c2a740e9819606740dd8b4d0e7a36dc7ec854e8077017407c8140801300d42b8809d0ad613b4095803b00123c242a78172807715ac04e8571006a04ac07480750df213b439e87391fb2153c1da8ce11a6a394c14f828f1ba636dc6e883d500761b8411f8dba801315ac04e8571006a04ac00481739b6606740b881b5019e34d414d8dc280131d6c07480f9006a15c403a809d0ad61be41da83ad00b206940a08173033e394c14f828f06f208fc1e58009036e38a470686eb1c49067e0a583ad04fa35044a081b5019e35441468d4d101a3e846ae4173834a03e40a5856b02e635044a081b5019e354414682971a9a074c6a2417381f205040d2856b076a0eb47298295053e0a6c1478379047e0f2c00481731c1a0a1c71c417383a60744725412b8df213b4123854f1fb23c2439e812b02e604ec66c8295053e33cc0e98cec82e7000414a829f1b12074c6c0412b8256091c0d280eb00b201d40cf813b1afa05cc143c0cf0369067e1da8cd91ca60a7c1478d0919da1bac683417380ea)) (q (ReplayFast.packedGroup 6 0x2f411589528b9b175c64f45b99c1e066a2dac0370b6915de2bb8c868b6308441dd44ad895a20922b6c213040200a22abcec50aad12b665f849f095915ae1d988ce8ac3353c59c45578c6a2d12256ccbf095a15842ab42f585ea056a2b0c58304620c041a2455b881a363a118c6970c5a08c42e2447d88fa0aa22abc6d5156e174452f455585e21e5c30383b50d661ad44b38a7686871adc1a1454f8a7219e408881bf032206ec1d78d791516066a0f9c6b703e5152e1788c408a430ffc47b451d8a621b2a28cc4c10a66145e32080ed0a59144e2a580c08a1f19e433986bb09c9142633c86b5098219ca27bc6c70c8d13d602482ac899f0f1c06044cd899a133c23381650a55139e25e86aa87fb047c1fe44df8a7e137c27284e3080618d226fc53f09863b1431a841509d513262a0866d0a92139225ecf0309c912ee30a841f0e6112d60298dd6895b12a4247c6d5091d12a6412849d893e32fa247ca5f0bae2aba1f2c4c107c91236034824e891706fc27a416b81da05aa22bcf6b1601114e1bc806f1b8906e60dc883e87fb042c01443e58cf21ad469e845882e704240b943d5844e07fc1274113841e044a1e4c3ad189d0f162648c4487730e4c52e40e98abe03a21d4c4630be10e7e0df821f0f2e073c707813e87271b5452f40798a7601e21c8c1bf028509e60f58278851b053c25b828c871b0bec166436b875e0daa146cbaf165906e60a781b8842b0ec4274828d098a130c10a820300510e2e1748c36839702f40e543779ea206621b5c1110a8206fc0cd8a8b03750d3e08e80ca80cb150408e806503762d140298ba6869b1e943c64347849e092c06d8070832315042e683c1022206fc0dd8575009a1204290819081ab035405141f38cf607ca1a1c53d075e1e5c0c4817e867f1ffc26d433b860a0dfc71940798c1a01e219ac3d306960702030ca4f00c2294a191c1f10b010c8632f8376853b0a7423085fb073e17d424e875c862b09b46ba805a85c70b8c1cf829c85c717fc23080330bea162c51742df87ba149a16ecad1138e2b9a16dc14d1cc600a2169c0a70ce50aee08189868563045c37342af88060df2153c11915650a36146833480cb0474032867109c90a8e30085f2853f0a5419a429b87ee15e428442978fca1cca14ac67116890a3633884e8850f084462e4191832a27940c8425f876a0a9204dc3b50136183415642478c0e01e20f9c3ab039d078e260893283a712dc44041d1859e177a0ddc54109d506de33b86b71b562f3a0dac679138a137c2be41af992a0a920b8ce271bfa05c46cc41a989ca1aec07b41a79f16003a0d2c207151e13f454041a18f060daa0cfc86d10e5067635683cc83030eb41d041798db62aaa0b9cec509d105b65758e1a82b318d427341558d6a19cc0a6c4cf029903f60df853d01f90536266802882731b6c53641338daa2c6a095cc31141a16b2094c3470c3a0ad40ac876c82030eb41368342816b02d41d440eb8cf20e32074c4c709f1039e387869509f1039607184ac81c307d416640cf87ca0f12066c26d1ca1032e1b98754818f0fe41458132806f1b1c01b40c5815e15e47bb40af8b9615e476e40a9876a24da04ec5cb0fd21ea421f403785e2083462e80370c8d022e5f788c2806f0ed4363820d1902121c01b40098d5200246614073897e01ca03bcc15107d01ce77784e280cf01bc0a3405d81163f847fa4057897e16cc31a83d909c500fe00a8ed6807708341788de50c8e121c62e8037851e0a8a018c6a91071004e012801b0251004602b855c80130ec41d686bd04fa004c30a87310d5200ec018800910a201740084009807600fc35e83ad076a1be400480130d522cd407c87310c2a12fc268856b09da019c49b8a9910e221cc4378ac3029e017477989ff14ce3c6c2a2902f00b22ab4287878d0f2212f425d87c70eee1cdc191817b006e07ca033c0310d460022018c6bd075a004c01f803b00e61b241da86f90d522cd407c87310c2a1b1c13e83210ee6263c0188077126e2a64439806680ef0c843bd87370ee6263c79a86d512722a6c7a5814f03620d342ba82550a8a3b9428c85170bee193455e85e318ce20e424c8a7080e70be417d82fd175a2782033cac3029e0604533805d975a0f64542403b80760174009403b8d5220e46c3803a80bb3bc4398403f87621aa463f403b8b721b32009c6a91956004c36483b50dfe2ac41d683b1076a1be4004801300ba1b242ba81b104fa1bd401d845b1da6295a01dc067007e142c50f89ab13d600ec52f403f807e2b0a02ec6a91532142c37a8a548027004c46986a90daa2342009c00900260b8c02e8a831586142c37a8a5e80bb004c17186f90bd2004c171805d096632aa02ec01305c632ac02e801305c615141da83b119c61b5441c814f1636127c24c851714ba29bc3e683f31435019e49b850b1251017600982e300cd004e37c83ad0a8a0ed41d8805d15620ed40338ce31926004c2f4406784fa1b5477f40138966053c28b87d30f2640bc009405d940224e451a89c115362a0c1e184b3029e145c3e6877716ba0d9c50583d080b3396c1c8403f9dfe24dc4df8a99150227fc01dc14f02f20ee48174035817e2a140a640319dfe1b5451a402f9402004e36a89fe802327844d283691dfd0026008800914160bc441c4009813a0de41d686f9076a) (q (ReplayFast.packedGroup 6 0x20e436a8cbf00ee2a440da81fb02b901de03b8cf482bb127c1c9407780ee32fc3418c63036a14e408b84e509d612bc1f5815d05420bfc21f886504e90a861b3898310a209d20aecc9f022e1a0c29c84eb0daa0fac0da869d0c961f9c40c86a70dea1c32087c6ad106101de65f81b50d3a01dc08783690bb611544d881fb096213fc4d58a9f09261a2a087c07700c205744db893114f2043c07d877b0f821b4a0aec1b500ee1a0c34e815d040e0e4c3538815172a32aa0aeccbf00ee1b6c34e8c7f0af605742cc849f1519057624f8a7e821f26dc4988e9314f101de34e807706d231fa03bccbf0d0606d434e82a1072601dc3b585050d4e20543ba815d01f211e40878c9e82bb1a741ef40778db614e4341841300ee03e45a284eb095e0fac2684077882614e433c86830ab613640ae8a89136e2aac2828d7900ee28aa0aec57b0b3a057437744d98d061fac3f3877d103213622adc6830ee6204c26ccb5d0d4e14144d842a1997e1b6c29c8683036a1a741508b4509d612bc1f5847909a310fc64f447985f631fa150c47901f20a843f5877d16ba127c4de4479893e2aaa21fc57b08f1104e29c867905f61d5c6bc89bc854315ec32583eb05410f7e5ae8c7e854303e429c84e3095e127c4de82fb05422d7215fc3df042219bc5d5429f8eea1d1a101ce931255043e2bd87e31012192c2578b8480c3318c65f81bf00c20d9c101810f0285080e0bc806083f714145b841798d3a2b1a030cc6300c207ec65f8c6300c206d40bc85cd104906ee3dd84b11e4615dc404417982f21a0c24f8785037603e440a87750f762d7426c89b082f3080c0bc85cd0fed080e2098195875e06420bfc1f1087e0fac6f24179893e156c3fb4061997e1a0c0da817f09a2065410386a7102a1f8c3dd8061093220ec67f8178832b05fc65f8c63037e080c0ca86cc8407318c65f817f032a13440df8683036a1e1410386a7102a1f8c3dd80610e9a080c41d8cff0f0d080e6318cbf036a05fc0ca87850d06134410386a7102a1f8c3dd849900c313443c08af100c106562688683036a03e40878195093e081c35388150fc61dd45ae89b715e226aa0cac683036a06ec0ca881483771a9c27f88e6832b1dd45ae89a082ff32fc29e8c63037e1a0c0da878303760ecc0ca814b04061dfc14f8a79040e05fc3538a230eb2205417f82be853f0ecc5098274840706fc29e83b30336284c24f81410406124c707420387661fdc30986eb04060a7a0ddc1b518c632fc3c186830f0a1dfc3b581bb040e14142a7883a83771a0c3c187850efe1a9c40a87e30eea1d3c2a781bb07d6192c3c3c739136d1dfe0df874d0782081c6b9877e878306fc29e83b5033602543a683c1174e06ea3bfc77f14f11e160df83fa8f071a0c07c8111021e26bc5ae877d0db6207453f86a7093e081a209ca130a7a06fc1e08111033606ec20c841302823b142438e0e8f0329e45448a591be229a23bfca6112fa29423bbc4c114091dc6412849d07251dbe36a869d18fe327c50c89708ed726c44b18a1915111d5e17d87568ed32c7446142478d6a14c4123475b8daa15846b44759944609644b0475785fe26923aac6d514e11d4e3988cc28e9f29e44b08ae9135d0b1e16382328ad719ec2b546f7893e2092376c60704120bc41d882ad0cf214e426a8d7907961bb400745ef8cea17ba340c6710ded0aee18282ba8a87160c6e643d586e60f5219ac543066918f6340863c8dc714c437144f38d0a13ca18ac3ad0629173e35d85ce83a30e740e84621898618823a5c6bd0d720ab43d582aa870b0e140a1474386062cda2f7ca270bdd1d066a38ad88e7f180447f465f8cbe2ad239ecdcf15a91ce636d8aab062225b239bc6d50ac11cd636e8aa08e67181c26a472b824603b438f42e9855a0aac174827a8e4b119c28c47238e461a741088de910711c8e6318825197e1c8c24f8499072606d420d869d1956327c28588b28e47045c13a8539002a008424c849f083e13aa390c6eb0e5d1c7628588ec8e27141446247118726141447a47098766298a0cec0bf03391be637c8adb09fe2b4a37fc3030d2e0dcc76846f98a0a142c58446f7860e0ff40988a948d570dfc54a86aa8de3130c4c346eb881e0ffc1fe86e19d8a2d12369ca8909b229e2366c37f13d11aae73f8023130d1a9608b8b3485770dfc1d582bb1645166627f84b10b31186617d86188d43103472241b58d3a06d441c469f881a3792295c5c9145906ce1da8095036506be0d7824c8127024c295469196fa094232fc9f906d226e2326c4c70ff6149a1e7cad712e10a9e1e7820f03fe0a9a1e7c3b300720cdc08c8a94854f0ecc1538a9506610e861e78349860a0eac4298349074106d624e81b481eb03d410d463f8daa280230ec55f09e100ee303803a88fb11f4152461981f625322e8c28f055906d61c981b50ba222222e6c69d0121034e06982a8891f146437341b5836a0e4a075c60d01d506d60da882483f708440fd42b9880e0c1c1fe42af97ba09320dbc4bf0a7e0abc31a85b2836b0ae42e68cbf171e12b47568b8f0832180c6fc8de90602160c34a84bf166a06d40db83cb1e210ae6412869d1956123c49f869f0d3a123c0488de903e22e3c1f586a118fe0ae467145e38a6219021cfc37f0cf61cd41d9810f0cd60e7a23fc47f0835176e1b489b68457) (ReplayFast.packedGroup 6 0x8cc35242a78a7a38ac153815685ef2c642288a3a854f0f84153421d843a0dc2165c0bd0c6d08ae18082a6838716442f541a585960bda03cc079152103ce00d802701022efc0aa86b308d101e64f883bd1449002e00580790a5607cc07440a580da070c0a3400b8a5608ac0054077800a0942005c52b001601e419d8599014a1ab415d802500ee260c18286b70cf60f8401e86b101d203cc34d825b00c22974030841b095606941aac6ef1ac103ce18281570a05037636a8a5c80f303cc104835501e638cc3358cc300f203cc10480dd1071033e00180cf0c623aea27fc8e9054912ae25584ff162503ce07486b101e608442e640f381d21c7c24c800b0b321c7c14a80e9093e0ee420d80a5079603cc030872b167a1bc2079c0f30e43327c55640f38772002c38f8295083603a433d81890a621c842cc80a5079603cc1df8cab07ee3aa21dfc5d70b9612ac6ac8afd1322021c4a340f3877228b4079859d0c420efc1fb8a870bd11c86074871f093e002c38f829501d21b4c395841b0e420ee2395c06115591c860308b3d00161664052871f052a0f2c378c4ab1ab21bbe671896f0ddb021c53746d3893e1baa32cc55f0cb1188659e850b0b3b27245414295822e0a522ccc20f13290b1e12982c7049d14ae0058bef1985134675384d11cd91476255874910422d4a268c5990956134427fc3f307ee2bea255c3f507ee2bd21abc6210a661b3463a864085731a3c661400b80160a6638f822b8d621bd20b8cec50e4104d633685f91d8903ce321852b16790376178860719a1002e00580dd0d4903a6358883880171ac400583051646214c107872b0016214c0ff83051c661c7c33d8539107206241d082ed01c709441158356801720ac00582091c760ae2005c0e3066219943e480e3066e083c1088135103e038c19b8331041e2a540ff81350e3e002c369874c801708441dc83cb0016225c074881109fd03a6332842901d239d400180f312ae05c4681843909fd038e35881350b1a0f2c0718299160210ac33d84aa81c704d42c683cb0e3e19ec41c849918ae2c0400580e30a6215bc0b586ef102212ae73a8f05130e2f0c21640e3893219ec071842d095610aa27fcea71a0210ec75844358d6a14721dfc5790b3a02bc1fb8a60826b1c7c09a82090dda0ae61aa8838826b1c7c09a8295852a0cc209ac71f0a7219ec08586f109c613fc15c87470e9e04d42b483bf031210d209ac74702691d3e38f853902161bc427184ff05721d1c3a78a7c877f1ac4030828c85730ae41df46f18ce21bc23a7c10b0e3e1cc427f85bc8e9b018446844ff880613fa3a3cd6f0a311c7e3588cc2846702f411946f3945a172c32146ef94422252375cbe10b16096c3148bc48da700942c8812316460f842f5c5fb0bd617c2366c0250a661aae23186408a07059c38f428d9226226447988fb117a242c470828d114d13ee281887f111613ec441457786c21edc33085f8834315dc3b681a11d41117e2fc816c86e3117c1b844ef8ac6151c6b68d131c6213bc70446a5919a01c40218336878b0f14153468b8e62291c25d4681804a10b22dec73107b212ea0a8c45f02a112ae33d8253009e0c9c0ff86810b7a0942071c0e30c8a12aa340cbc3078a00a2168cbcb05a1194e01284208c9b0f8c5d54625815a360a26cca9509b11876040845f0d55186631b85f28bb717cc2fa8081014d17363018ac08b332c641f98afe8b1b009400d81228aef35a473e86251d1d156e68883ed1ad113fe340898689b30ff419844d1947209644bb447987ee0a2c578445184b225ea21fc3f715be277220ec69901d1104e1f18a8517590dd61ba8730878304441e043db89821ddc1ed852c855f1d7c2c68ae0848f181c178822d055e0ab2030c63f00c23e520bac07f00f60aaa0aeccbf09322092030c0611049043e25f837c80c3342c4128061197e318c0ae8247073e10fc35281b5021e0afc0ba415d904a018465f8413087e091c34181b50d3a10740ae86d519560f444e085e90ac2338c53882fb1d2612cc22787790ee61ecc377847308a2380a0aec1b518c632fc123841d141e057220ec69d0daa0f443b74413997e018463181b50d3a127c0488f430daa10721efc60700fe01ec23c42478d3a20e40da8c6300c232fc1ef82470d3a00ec13bc49f0121091e34e841310721a7436a841d048e05d636a869d19562abc59c8a710bd21f3c1fc84b3089e1f843f482771e6a1ed40ba8ddc88271a7436a841d0db613444de840114fe104c49a878f0fd5134634e86d5083a127c1c98cab13820f445578b390a160fdc30c4479909a0aa221fc5310abe193220ec1bf0a7a15d46558aaf14e215142af86f30bd1104e53f8aab0f9e29b21efccbf00c21a7439888390c3a181c5e585390cf2002426a82a19af20a7e1e5800e8407002478941bb8d6a2fb20bfc37f0ca501de1bf821110a501864128077197e318c030820304220afc24f8de5002a008424c841c80c31a7436a83d100c105763018d531c1637e42ab406180ee32fc03081b504061a0c24f82070d4e205440c87750f4e05743dd8603054205fc0dd8df105f612644d6417f935e05fc14f42a194a226ac17d81ba840701dc3018cbf0e52318c7058d531bf2155c430885d0a0a01dc70581b500c232fc01d8499014a1d6a0aeca73040626c203bcc9f0d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x29a096c005041212b434e84a90726327c36a812399563f1c0fd8a9081931b1c114863906c102ae7a4813e814f0f3409640658d3a1b542f48fc7089e29c201ac035024500e625b82c6800b057415f8209000a00b42548430805b0c0c4f74005800a00e410781ff104a17ec3598209095a0c0c31d82bf0cf608d411c80a71cee04d402580650d5a0eac59184d509b2042c0e48591175a19cc1ac80ab0ac6151c6b68e911c623acc689802d056a0ada055c5330ace0b6a032c039014e082415f80050d6612b418188250d3a19ec0328699093a1a2c661406592aa39dc0258239041e07fc06480ab0d920cb4032841f1d3a0ea2055c5fb0d663d1c26a80aa819304d424f8309015739dc0e4810b064e0cc40b584ee814f00e411c8209000a083c0ff88250bf61acc2568303057e1a7433d831701921ab41d58b230156117c05380ed1e1e25fc1b040ab88620ce424f80ab09463a84050855b114a1bea064c825095208ca01ac67b06061acc22f85910069003618180350e85001615f869d000a09d46614005800a082401c8825095a0afc34e800d03e6330a006c20f03fe03240a2832d0206187410e85eb033a00320a2c5fb1e8e1b241c0821d0bda057c1ad866110fa1d440ad85f2819301dc10781ff0bf60ce418b8229046a255424c80c90206087403d84fb034103267a386c90702434a002c20900ee00e410781ff057e001408b8135061101de09680c306920674114802505760f32002c039041e209415f80770206051400286ad038603240ad41c38bf6176c13880c101931e646bd4005857e20940a2803903fe070c1d8862b04e608245cf804b0bc212b431d8005040e03220e1c209028a01dc0818039041e07fc41285fb057e09bc2ed414584122094114814508621ab47444145807207fc41284331d2e070a03bc20906060afc1d0814500ee01b42bb875d06b503267308d691cfa3a3c06481d505022e821d8c06f00ed0ea672e81c2828b0afc01c823902890e8610482bf0072083c41285fb06c20e842ed85f30cc217b21d0c825041200e415f8b230bf60d840ff826e873f31bc5384361846a191a01cc15d00710d1e4eb837e867717ec23285f4808708a41e6855c8073082415f85810072047c18183bb0d92209434e8043004e089c1b0866309c62b3c20f404384120afc2c080390216047c19380a7077620943648853026a00a41f785ea80730d1c1048303057e00e44298581104a17ec16183370676010c127822906fe17cc1e68e008677082415f8581060600e41a38123003a214c1618337104a17ec19d85f30cc23e4c7004347904a1a744d3834687030084244849508410876053821d00510d2608986b3060619ec09680c3033a089c053816c868f0afc429867b104a0824181858100720eec3648113020605542fd8349004e089c2c98465068e17c21a4c2bf10a6209410485810226040c1a4885f033a38021bfc00504a50d262fd83370676176a1a3c00504950cee46a815a866f2554137c95d06b5055614a80a702aa198c28b84630052089c0f7826f13090a5614a885e866300a423182e08657176c03f80a7075200a2193c19d1c0217e2184ce671e8d00d600b855d006a0f32183c1ff029a1aac554415582aa089c53281ee85ff2f5c1a441a395ca068a14ac66d1c5509d614a8275022e1b1c03f8081104e2d12176c6db14610b1e0a7851a857f0dcc10442a78d3a175c153420980160dfc1c0820911a10ae63988caa854f127c1dc42999ade123a131c5cb14b90826005837f18c5068e053850882a7185c12641078a721cbc25e8b6880f30ffc1fe400b8532041c074800b0d8e082438f807904220afc00a84991b5d01e6131800b07560ecc1d880e904121c7c358807907720f2c24c841b02a6407c119806109561cac1df8ea882a71b1c0a984a505da068a13cc4fd1279098e00583ab079603a408382090e3e1ac41d8807907620eac375806107721b1c24c84ab08363a9c754843d060233f403687990a2501e61dc859d167a188432186d500c20fdc31f86eb0d0628d4516807905fe15e45b984b30bd2055c231865884b3172c5fd42338e1e10b4115c0270385082607482090d62269a104c0e9020e045c104800b0d9208ac01f82628457045c275420984222eac3378332820f1ac408341538c8e1374348410781d22b3c358810701d2002c1d583b10e1e10b401381c30e99041e0748107093e0ae2083c00b07560ec407486eb00c2041a08cc4a51199041e34788d080f3190c51686f30b3a0a6c03c40e3948a09644c54065826a13a2005c67b00161c7c29e80e9031201946bc83a1093e0c1442982ed017a07fc1cf86a501c5019638f80e909321c7c074849f0e3e002c29e867b01d2062408c821104120e7c0838b250d620f2c0308b3d00ca08aa083c71f01d2127c38f80e909321c7c505811904220ee4005853d0cf603a40c48061167a0cac1048b25041e07c41e5839f083612ac73482f704660cc407c810704f2054c255872b0a3a1fa43e084db096623ea13ccca70cf60c041e24233841e082429e867106120c9c1538f511bc10466005871f01d214f433d818900c20f2c197866b039e2db433287c9167a04641cf87090f2e19c413c849f0457106c1dc881109a10466005871f01d20e7c24f832f060e0cdc08c8233085208aa119c2c7068e) (ReplayFast.packedGroup 6 0x1a9a0a6c0db055905161d6826d044104fe31383ec823f1cfc02681f6817b3174030409f89fe027c05e827a82271c7446f410b8a1630ea081c5310a5101661de814f00b103a678c85aa81c71acc16940cf948e0212064c0c90ce5032e00f80210b2903260f78ec4818723ec22788e0816f29bc55d844f153102160f080848157021c2278b8c812f12cc540407d8c0e02f417582cf08fa120c154402d8fa23b3a002c2090dfe0012006c04d05d100161048ba30009002e4d38838800b20e44d382bf005a0afc0058005060a38cc00683b300fa025c17f8a97107101f600680050d6e20e42fd856b1985001615f800b0e5a001203cc23903aa01c2002ccc30cf6001403c82bf001602dc181800d076616c45cf834f019603e41dd81f103fe2c9437a829700fa02ac0a28cc281570b1c55640a7817601c203ec41b10220a5c73882f701c60a2c0f94079857e01e403b800a80f300341d982bf0cf614f40c480430015003615f800b001a01de5d18cc2801b003415f86ad001603a425280c1099e2f5a021c72d107100d611c835a801b0afc006802d9746002a006c28d057e002c5d182bf001a002c181804300590036002800d057e002c01a811300ee01e403e8103014e02ac0f881ff1d2e030c2f183010299030e14b850104c22122055c07d057e002c0068303077602ac11483cd06be1b243318e970a2d02ae15f800b07760014006803500ee01e414b841b014e033c1ad83cd05ae0b2427b40a7806a01f408182bf001602dc0068113014e07fc41c85fb065618ac48883010661029e01a807d02060afc005800d02260c0c33d83bb0d92055441c407d857e002c00680351e8e1604363883900fa03244c284d306b501f600585811e8e1b240898295060e01f43308e011c2617b203ec00b1e8e1b2414a858100fa08a411c80c1094a02aa03ec6c7001626141ad862b072e17ca03cc1130d6a0c0c33d82110b6205fc081807d04de02e203bc2b1001900d600282bf001602dc01a881100ee106c14b80791e3a0d5203cc035057e002c05b800500ee0a5c20d88110b02012c1aa4077806a003435a82bf00160c0c10885b106661b1c71b85ad0cc207ea01ac00d006a1d1c08f810b001a0afc0058211050e16c4392840700f900d60068ae5057e070c005400d857e002c5d182bf0016030c34c80a70452003400280b7043a00d47658cc2801b0afc005827500f2030c03b858d027e0cb4006413f857e002c05b80c30d3201e413a8077014e25542c6803510720cec223837e814f2fa4005403581860afc50582bf0016030c1818035027e27ba01ac005014e01e420d8297006a0afc00580b702e23c742c6846b051100d603c8171057e002c0618077058607a4107803483d30afc00580b7018601e40b8883900ee16341618337068e0cea0b8c2bf0186282c15f800b016e160403c80a7000a20e411982b4814f0afc00580c30d322fa411480a7057e002c061869900f2084418183330b621af40fd4079857e002c0618005097e05c45d1887300f21cc40d0c56508b501e600584bf061201e422483d482e3030c15f81e902e20afc00580c3016e0c0c002867b043a09c40d0883884e312fc2d882710d7a170a0b8c2bf0016030c18186b3175a045e2c8842c81870afc0058475056e09cc15f800b016e001408b80c3042203e40b840c3800a045c13982bf001602dc15b80f9018605c60b8828d959e20e20b8caad051a32ac15d8a9d067d030e15f800b0606030a08bc00504e60afc00580b7043a0adc08f811703fe0b6c0b88cc285b70014139811704222ab415f800b016e07c414682c783e61f843f882bb956a3f1c2f48a6f089e339c4ce8340851b2ab453783f514b9045e15f800b000a09cc05b821d056e042c08f88390c9a045c146426384c62ad215bc2bf001611d413ac273057e002c05b85810422001441c8275159e0ad6025841b052e330c4b38288852f12ac16e42899f8e17a4537844f0dde357a13ac2bf001609cc00280b7043a070a139c2bf00162e8c41c8acf057e002c5d182bf001602dc119883881d30afc07442718422161c2c483fd0b0101f636386af0b5a01f41f1426f8cc61994330832f0d8e1b242d685171bb62c12130c1f30fd232ac3e08f23151d038e0718b46843b224441a8859108221dc42b888683f716c4363867b0c223bd20f9c5a1104215e45a9417b84d613fa096c719148e1652002c005016e0822078c0f109f10016002821104120dcc18188530187241c7c9835e800b1c8c41282bf0412001406186ad075604b434c844d078e434c0968209057e030c591885307560c0c0028807104a07cc0a580f903e212b40bd41f387561a6422683c70606200404b412d800a082418180c307560afc42981ff1646201c07686ad041e00a4412867b025a18140f98e3d0c4a14d422e814d0ace149a096c2bf0412030c00283030756214c5918807029603e40f884ad025a39dc0bdc69d19c6327c36a8fc70ac22ccc14b817a83ab3d5c1ae40c3904a342c06141c384c20c220d0ccc30d321b8c398849f1b221a2c0cecf6b001d05ae36a870c8187001410482bf018639dc25688250d3a330c64f86d51f8e158424f83cf1c0629c44b88a5f1dba0fd43f58cf90ece112c03282890a320c8a0afc4bf022e0c220a2c5c1199e055a061c209025a318c061813f8452)) (q (ReplayFast.packedGroup 6 0xd8a063c0e9024612641b380e90246127c2a785390cf2165c2de814f1af20a64063822902fd031e178849f0b2e031c1288069026e1b820a7c36701d2048c0a78229068905fe2b489490181053e2cb8005036e04dc2a6872f029e093a09bc5bd0a9e14e403681370aea0d6c0bf8568836f165c0028539168a13ac261814f091a107a0bfc4cf0531048e5fb883881d32fdc6614021941e318c00286a306ce00840918cbf095a165c074841d0daa1a744128c7f195625c42f4849903ea0e7a035c0a500d608a4060415f861a089c4f740e981d2070c0db830d045e27ba074cf4302be1a6425680e9000e0f940d041398cfa09a2091c15d000a077465f8021095a1a8c091849f0fee04e41fc817e824707741c9812304f61b5434e88891956125c54841238d2e12b4116812282ff26844b6817f19362ffa091c69d024622c441c41dd800a32fc010859706ce081c10480070dee14e40ee42098a7206fc08885b90915081e65f86f7004232fc0ca80070a72165c1b381dd829e1cbc27584c30c6a07742a641358d660822010c0050041031e11381fd0495008663180c70b2e0d9c116882505e2092c105802100120f7c745402186ce031c116882505e209440378135004210aa09ac0c7104a181c178822d06ce0944323809d8c5a0272063ccbf018e1074004859706ce0294412860707be0bc424f864709323c6452b88d70eba3be432e855c818f32fc41284ad0b2e127c24c80c70a9e155420d8cc104f60e4a063ccbf104a126424f84ad026a081c0634135997e20941788499000e082c0fe86070c8e127c2cb83670cf214e46bc8299026a37d20e1c5b70a7e01ca04ac09503850a26116835b19be0d4213dc3f707ea2982091c69d0daa048c1c94249802a00842108488818f1a7436a80c714e104d629c8679031204d41488b4509c604145e5803f05c101ae037806b19be0d6c7d0824880d71a640028add0bda30c202ac095041601ac207811b00a905ce2908e6a80eb07f4105817300e908f634e800507a105e60bc8824847709b468641798d3a330c24c8178843b118402d83150cda087211ac26d0dca18bc6864179800a05e2085c3f7021505e60bc86d518fa001c03081f10d3a18fc661883905f60b3455b8287093e096c314858b046a2e6a0a7c7191d0503a6398823d0b79001e01c8007193d00460528011083a19bc074410780120eda04fc09f05d103162a98b02800f1d5465f80070d3a20e424f8039035a041a003cc630daa001c1b380c5095a1a74351814f0d2e08b413d8393000a32ac0f7883908f222c47e3414f800a0314256869d018f32ac55b857903de031a070c3f909b5001e0038754813b01b40604007800a031400384ad0d3a1b540a7867918fa20e46618b390a7235e44b88561013a30645ff8e1701f21fa412a87b5168a1b9c664866d0bd2112c0eb844f1f8d027634e83f5051a0e4a003c0c501c231f411d84ad0d3a1b5451a8abd05fa2e1c4b888391986181c24f809d072620dc0f9800707ea16ec3868440847712b436a8a3512722a0c55e87cf16c62c32104c58b15c1038635980c501c218040a7809d8daa1a7441c8cc309aa127c004883707261c3455b83f5013a02ba0a7c0c5095a1b5434e8a831072330c0a7849f0a160e4a070c6d5076e082411d869d13820bf407088390da6330a11dc6b30dba0bb451485fb09a9082606284ad0daa27044b88a8303de0fe460c40c5997e031441241f793620da44f840c58d3a001456382a7018a01842a586d503ee127c2c5825b0c522e6c1438c57047615846ab41f78daa01842a5800503ed038655b80e112e107de34e863f18fe2adc1048970818b1b54538806103ee0bc424f8393018a0a1e2fd8b6a818b001463e8a15146a0bf455b80af018a1fac257877d107e03e45a283c283ef01842fd86b3000a0edc26a8287146a27540fb4287800a31f213dc06f049d019e1bc806684eb130436642738c061ca2138c4ed0c7909be2c8837084c31ad43598f17016108ce0028f148443001422c41a98cf206a210ec29d05c5084636a889a841f2ec40cd420983ea0e320fbc1ed093e07da0ffc46500b507ee1ce880083ef0fe41fa8ad2834b0fe42d1417f8db61fdc7918a8c81b737a476f822d1b42093c06d81a4807300e46f4882480731a7401c8cc2817b0dac0c840398d3a20e401c80658d3a09da01cc825197e02f400285390072180c01d83b702fd00e601c80bd1bca07dc29c86771af2101c62e846718ae1a8c03287371ac507de62e8ae503ed05ae01d83b6813f012404f40398d3a20e434e8cc3007202f434f81f302d507de20c81ff0c9900e634e8cc30daa07dc05e8c5d036a07ec6f285bb0d4e20543e5869d041201942f48b39152200e451a4209880e1c9437341fb8daa37945388c5d017a14e433b8d79036a07dc2dd86a7102a1ebc1f581fb00ca1cdc23941fb98ba02f420c853915ca07ec32641ff8a6607ee0b183da83ef02f434f869d03e6330a0acc4bf02b107ce29c807283df0f0c4e040bd817a318a0a7c69d18fe32ac0a78b3883d3150c5d540bd8d3a330c37b869d1072379441280bd0cee2eac333866f0cc202e400a804706f21e6412941d58832101c20941c38a82005c08d8376834312fc0d0417f8cee34142d441718b6602cc21641558c0619dc46786671755053e07d8649190a) (q (ReplayFast.packedGroup 6 0x191c252830101820b540028dd4816b06cc03040b186021e6204bc6d50225024e2b881b30c06126467580970126148c3018499036633ac04b80930c8e0c0463b40978c0619dc77d82530a4602c43234093894a06cc30180b5012606fc04b80051aa600dc28f83b719e22f5c6cf40978c0606cc0628061012e191c4398798812f03140d98061012e21cc78f409783661264364849f0c0602dc00280c50366025a049c093041a03fc24f8103000a0eda081c0c5012103fe25286030cee30d40e240b5893e129406280930366180c19480b5070e354c01b80910a3e0edc15e8d9f19e102d604983290c0606cc24c86c9093e02dc0df80ff0012041c73a8f0509e2077c58780b4816f0f5c05b40ff893e05fc0498329018a06cc1bc809780c2025a062c6031e4e1aa475685a68127180c3828005012502b655d8a99158629bc2bf861f0a29024e30181b30932335c12881bf007215cc2b8849f036219dc04980ad07ae03fc2938d79095e05f454040b799d60b7a056c60304a206fc0498499093e02b40b380171b5d024e0d98251093200e46f481bf0126025e04b8c7e812715cc2b88499012613340814097893e12645618abb0ae22ad42bf861f153202dc06285e514ae1fd44ff84f1012e1ff2062cabb15322a3c0628a6e84a719dc3018435093215cc1084251893e024425281c4836712640d989010c06191c252815a849f0e1444a424b91c23a9444c41b38366240417a855084772d2459f42358cee0dba118c4cf19e1077e0ef851e83c700140f1412797ba049a117c0110801086e00f807f002a020410d86010bed089687085f0843b14442b2421797aa2f4c36542158cce3c6a097c969025d084e5b3847c823b150408e82148423062467d86ca840b004422a41f7802207dc547418b8c0e097a0a8c00518fd051634e84ad070d04d6629818a8247048c4a8412f8b0a149433b83ad043a09b41b681510e7a37045178559046a24cc09a411f8a820d4a019c60b0b0a25a4136812f028a00cc08f420188da1042053c015014d044e38887310225079610b8205005106ce0f28603036633aa0f2c60319d617f42c28c5d17961c1c26081e5189614cc10084e683cb1614040894b1332330a0d9c5850102223474441278336065c0768126817706cc030869701750036029800c8177150405d821109c502ee50780bb03ca084624e81ac83cb165c33c81b300c207941088541097908461ec841f15c2111442341e5941e132205dc5970366018405d8869099102ee1168679046207942e28409082a100c21581ad1e860f9c05d8ae1079a3c4205dc0050176126430d8071058209320f2c37d092a06b20d9c58b0c52096c5f0849d1736079410886eb036635fa108c5fb0cf21a7450442098dda338a0f1c01115910746008865e819b0eb42c280cd04da1494137873d1b820b5c11d41bd83ea1c0a0dbc111032a06fc10f415580120ab432280e4829f0024075412b8df22c7a07ac2670555036e00b86528043228427e88a2802300840088bf71b0d00860108011800a004206ac2110df9034e0598bda8137034c23e406b884a18d2021c1d105510046008870105e2010c035820d0076026c01c406b836e010e380801100ee0354106803702aa00ea008c0db037a01dc021869d00220d9c144815f03ba053c035868101ea09dc64f40f582be126400380f50a86180c09541bd80ee053c24f814f037a05fc21841bd808606de0088c9e830b14e42ab8ec5080e138a0a7c8250085036e6318042815b078c0568b4480971034397404386ce03540a78043036e036a021c0770086127c06a80430c06354c0a78077174602440f984990096150c340812b83ba04ac0de806900520f642d3414f81aa0d9c0218603029e05fc04e8184829f010c03b849f01aa010c301814e82fb29744b78b1b126e29bc1f9817c809723044538367112a049437e804a80870d9c0214207832a08220eec53900ad03560088ba31559012e0438001203e03540258252836f084c0db41c38b0a18620dbc22d1d1505fe8458b8e829f08944b285a6826f101420b8a84824725ec07d891c81bb19c4186830f097a13940b981208043008441740c782e6029608d840f1df9004600880218d26273a008c0110042234204ec30f1c450046008802117ee21ca008c07717ee1bd40088077013a029409182f10c0e0eb41858647094a133c1b1825c814b0274008830b00ee2fdc063800500420d9c06e855d014a133a06eccab026e037449789c281bb32ac09b80dd12e6172c4c8413798fe04dc06ec1f501b904de4b989810536264204ec01106ce08b44c4401180ee00445fb86f480d7114c0354011813a2fdc0108263024601dc5fb80c70042165c24c8297029e05fc03b841d06ce031c09181b717ee00140088c7f0bd23f1c25981371b510046303801082ff00845fb8a5d0042031c04e81b717ee00141fb8ab518fe2a3c06e8579063213f4344409d829e0d9c091860705e2191c04e883c829f2fdc0028c7f06ce00840638077024605fc5fb8597036e2ad44b7857903ea037420e84990bd20a5c25985a10fd21f0426d813781f203ec32b814281bb2ad4547814f026e03720dbcbf7195505fe5fb80050512126463f8597052e1b4c5408fc7151e25bc0fa88210fd21f044ee8a5c829f2bcc5938b59026f172c21f40e98616) (ReplayFast.packedGroup 6 0x93204dc01500ce2eb404c858f0859026600a80670d3219e401e4067802e12fc0334017801205d401a8015097e116c1ec842d083e005c35a826116020a94167849b0ac9005e25f8679175a0abc2a4801680ef001401240678d76138a021c099000500d600a8215175a1a842a14025802e048200ac5bf002a0094186830b0046002425f806700ee3d0c0878379028e138c06386c5013e00d4121804280ef009403b806702360c34181800903f2005473540998c0e0bc403881ae80ef019c181830f061a0c2c01180090242256c02485dd1071019e3198015802a0c34187806700f6071a033c015004a0c3c1858303004601dc59a8375176604840338379051207ca00ac30d0616008c00a8009097e183404c8131009e0ba200ac01b002a002425f84bd0d8a150400681590c66256c04f4025861e0c34181866b001203ac012809b0e6214e40ee80dd03aa0d4a04dc30d004a19ac00480eb01361b143058057039200ec08f40b98c0e20e204dc0250cd60024075830b0046018c0e585df1052026a012c02515ca0682012c66b001219e429c86cb0c0e2e8c0cf402380460c3418780b9004a02041f08028804b00940048679018213844cf40c18046180433785f700fe009418586990e6203047a18f0b01861592060c0b900460c3c3008005004a1acc0318120806b091401a40b9804a18043598679009e012430a80b90b6e14fc0aa40b9804a008c02786010cde012405c8009055a006c00a846504490096012820b004a0304026863281b711942fb40c1804a180400480c1055a005438a40b98c02080a056c6010d66018a012c6010d66018c011830d061e0024300802502ea00a4056866f160a17c405c8b350c020b042e8407197ba053403840ad80460c340048601004a05d45ec4025804619bc00280ad004902e61ff8632815b240410d402580460c341878029166a0c2c3378025017202b40d040b98c02002425f85411dfa066458282930bed02ce59a8cc2813b0c7c520402580460c3c18586010d66018c0b24023804618cc3598bad088602e2011c699000a1acc5d685930b22009401182f10b7e20e2011c009097e19e443a863501c6046c01140258212005c00e40238c0221d435980b30afa13d4090401d8e6212fc22d87170ac9005e2218023003a1a6434080170e4e0014092802509960c3c22b82350442053c74e401d8046001409284e10c2e00140928171013a0074116837b049a1e6441c402380460074012863508863c8406d81070c1230343404107861e005c00e80230022041c1bc8a930472212a083c677026e16940b64103932e09c459340ff802620e207ac5c70a0a1dc2076c5850546070c165821281ab26ec0da8b32819b218c08e40c780f6137c0ed40c5800a0e1a061c115020a09d454281a28183180407a4095876a025205cc58b022d02b626080ac816f00441e840b586f2057a03cc011047901160228078815b00941ab40378c06354c1068e45006e0a3c174405b8b0a240402d8e5d019a0e9a049c1690475019600889b4807712fc063403988de001a010c53b07a5004e24f803b0c0612640328039122e052c2988e2b02ae02dc33b84350d6a024c00980ad004e009400d85871bf219046d785a7075635e41cd839918620fac3b187990c8e0d1431682d50d361ac41c28245049e230c46080b505ca008444f40b581f622b2010c2c505ca0082056c03b0a62180c24c80650072245c71580b70cee10d400280370f32191c1a282d5016a354c05c84b5005100e63018c910159004e01d85310c0612640328e2b016e00e433b8435036600146a980371746031428f8c57094a08c40b180c10f3208a405c84b5005237e4009896f1636082400040b98b5e169c2c3856c816f127c08140a38d52028a032c4c107b900e60328038815b12640d98466807302b40d98499007219dc301803b086a14c42d3866d0b0e334c7158e45000a15b405ac163076d02b624c803900a602b424f871a815b00ec260872f007609cc0d98375080e10aa051c92d086100ee01d892d00761aa404bc49f086100ee05680930e7602e404b81b3093202d43018499036633ac04b8005017202dc056809300763b1c09286fd19b500ee0d98499015a127c05c8005012e00ec46e891311c223ec44c88af123610ec21e8b7b0f621ef43e2842f09e623ac27888f28077180c24c81b319d6030c13b84a5012e02e401d80a304963592061c1b3093202e404b80b58186244a04bc4990072083424f80910c06126401c81b303be02dc0da8847000a02e40308097009e049409084d5003a03b41db84a50461025e24c849f012e05fc59a8d94812f127c04881b50172024c05680970aea14e405a8da4812f3bc404b40c5800a05aa05cc6030172169c24c80ad012615d429c849f0a7a02dc00281ab028102e624f8542816f127c05684990126180c33b80b70b523794333866f0cc2011c76380b8816f02dc12280930286127c00282450d6202b404985750a7209dc24c81ab0a862ff205bc49f0232185c6f240b5800a0352056c49f0ad2180c6a98005093206cc33b86a9012200ec28f80b10c8e12942b7830101821d743168211015a1a040b38231020d02b605884990c0612943238301018218b40d986a91aa6151405a8ab5016e02b430a8184815b17a465584b3015902de35486030162)))) (q (q (ReplayFast.packedGroup 6 0x1a3444e4047808e32fa02bc04d0cf219ec09d8124808f1b042ba4025808e01c40238067009a19ec33a807700da01a433c820500e6008c012867700ae1d7440f806a80af19dc36186790d7e19ec02b805f007e17ba035c0110cea2fac0358ca480ef01cc33a867911fa011c033804d00e601a401186770cf2009440f8cbc80e7011c033805b80de0132028c04d0cee19e446d4047809a111c0268051192e011c03d40519942008c21b8c9c809b292c02d80730046013421e8050809b008c026807716f101360398a4b0cee19e420d8499012a01345b2407396fe019433b867900e6322465e841b13b60f642378ba914860234624407380e6008a04dcc49012a2ed204cc0650cb6292a04ac6750cf2140427680de812313f406f40258cee19d433c867b00490236142813e8117318c46840898cee19d433c8383162502160328c8f189a09fc63c40758cee19d433d8081155900d60328035173a2e4c13f8b9880a31b0436186bf004601d4845807b09da014406f8216810307d44df407b8cee19e4221881e80ef2e0c21b8b7e80eb10f421c8cc080e710ec66640718daa01e2035c33d13fd019e33a81e280cb19d4058883880b7127c487404d80a2207a01bc49f004701341dc401980320eb40114033890e00dc019805b0bf9017e29e8a130639015e29d84930491014e1078196809b2fbc45f4037809216d4178820d006e3254119809080933c6c2c183ad0cde0974305805e808b27442058cab0cea01240098a79008a29ec002849f093215544d78a51083609ec5f781250ed2172c6cc4049802601240458a808093001453c804514f6172434e8961135e08141888c71102a000a022c92d1955010e39c89a080071b5436e8aa7095a004402288250daa010c0018a830a161dc2001c013155e12b40088003166a1cc44b880f907d6306400289c0808712b400886d50d4e19fc55b8a0f0085011609c80f50d4d010e11188d2807b0bec64c402b80563b1201dc69d0bd100d601a8283050a31a201acc39050230f2014c13303dd009e33681d6804b1c841fb8204804709b409780ec803f19b426284c1098600540ff80950051007634e80050dba019200cc07f010202fc297400d8cf2002400680190e622cd430a801d0c1602242038013003e1acc2c2802301de2f0c32c82d08047240430581e502f600a200fc539003a002400180890e620dd46c881a70119007600e873108ee000c00e8009034e03aa00ec0b3001a1d4c2708d5b198620e400180090cf20a8439940198012150433c899f1e861aa4001874c801b1aa40068009072a1ccc41c4015804e18042c98014802f01fc06d401584d6036a006c5b700061adc35986b50d7606346c8829e800712fc34c8023002a00d4006801700060064029801d0cce143c00281fd004a0c0401d401d8006008c00a8035001a005c00c8699097e19e421380ce803306343198dc90085000e0228019001a00d42df801500461a6400884bf0cf200f40248241003a033c35c801f0b9e000c23d8a74809300f400c800d006a16fc00a80230d32004425f86790092033c35c801f0482000c323881711ad012601e80450a82005c00680150d32002425f86790e623bf431181cd030e01d41208049177e0fa410080f28093063c4fd403d808a003401a84bf0a8234e433c8699002a005c01e81e1004600640678bad019639aa022c019002e003401a85bf002a008c34c84bf0cf2011404280cf000a034a022c011003e12b4468403d8d6e0044022884a803f328c1228846803300341058019001203ac25f80150cf200643af8035083e007200cc6bb097e10a42718301000a12fc00686bb1a7200d420f8b010d6a00642b284bf001a1aec69c8667002a1a6428781fd01e1006625f800d0d7634e400b8b350936009416482cf0821005e01a8015097e3c2c00b80190852007c35a86bb04c22c042b284e31f52120425d401f897e19e407b8a92803319e4039842d0d762f9a00bcf43001a00d400a80230d3212fc33c85b7084e1094042866704c22c0428782371f51003601a801500461a6425f8679001a005c02484270032007c05a806a802f005c0068f43002a1a6400484bf0cf218cc27181150d8a1aec0ba84ff007a07ac31a4049802e003401a8015001212fc38c8e9d007e0f6402b8635005210b436281a9009a011c60582ad18ee050200bc4bf0b6e183408781d9082a005a006c035002a008c34c84bf0cf2019c006801f803e01ec065874b0ce500361c584bf001a012401185bf0b6e00646e483ff014a042401486790d32332c0ce81eb031620e2033c427001901260068019097e012427184bd00ed01260068019006a005401180438d762eb4213800505b100662218632801b00342df8009048e20e2006c009001a03ac00c84bf001a04c401a85bf0046002435b80430091003600c85bf097e003477e800711a100360338607003200d42df80150046002438c80710d6e0124006804280e31a6433c812d1759019e00c8b35094d012600484bf0d721aec42384e9008e01c200cc0190b7e02e200cc035002a008c34c8009097e19e40ba80670032006c02482ad05d21d2c1f3859501ee0d9417784ce80cf00d400a80230d3212fc33c8067175a026404d81e701ee165204dc099002a019c5d6800900e2005c01a802301361654123873101ca) (ReplayFast.packedGroup 6 0x7c4661828d004601ac00f86070012019c01a82f1054a0ab412a80830072126401d406b83ea0542010c021198500e62bd844f16520fd4211402185e2181c02683ad008601f401081fb1399000e001803880d3000c081406580062ad2031c00318f5018600184aa80bb000c59e405b80062c1a02ac003146501460018aa4809f000c55f403b800629ba019c003135100ae00189a2803f000c4b7401d80062b0a00cc00313cd005e4ef8003997e20940098002802b130401a400f80a220e2003c60100660062001cc9f00ba000c008801d00e60182001c05d0d3a0574032800f0cda19c426184c1003e12b400188150fc61dd400b800703e2168c2cf83eb0c9e00ec300801501b601fc0158ec5009e0c7c30989d28077007c2568003102a1f8c0ae8017000e07c42cf864f0eea001418f80d4802f007c00188150fc612b4032800f02ba017400b80551666168c1f580cd0076035202ac05d00aa016c303886c80ab07c4031801f000620543f987e300ca003c26080350ce219b4334866300de01742bd897d1652008c12a80551d8a089c0344063801e019402e805b0c0e057400b821880b70174007866900c6019201dcc0701f2184c39a40178982130c3368016803f019400784c1098619b40ae805d00c205e400bc601002e007a00ac7170029003e007807b00ba057402d8007076a01942cb803b00c20294300807904d60e2c152400f80ca057402d80070a8201741da84ad000620543f1806b0102181c178850d1e2611a400788d70dd10206032821915463194325407b80ba057402d80070d3a0fc40cf40798b2e05cc01d405b83e2016c02e8065015a07c40328179095a000c40a87e30b460fac3978179095a000c40a87e30b3e193c3ba80050139016e00281b500c2000c40a87e30eea016a032c05d00ca018465f8073800205e2032c8250d3a32ac2568003102a1f8c03281f1034a01be0ae875480cb000c40a87bb093a008c032806f0069019602e815d000e0ed4032406f821633d202ec82519de0014037805d002212b41888c7c80bb165c02e406f8b2e2054001805d893a00ea02dc2e701a9014e29e80431071011e27e8022807300e40088839076a14f40b7805d00a201e424c8469034d00e618b81e300222ab401c83af032a081405b8b3d12de07d451989ff05fa1a1c41c849f00460fdc02381d10dd62aec1a6838e808f065410285790b961d1403984b303ee060c01a4039808e078c556836700a603e40888cab0a7a20e44b7803900a2127c0fa89c71f8e008c3288cb080a706fc10f81491c1e016c0e04047862e00445568b3d06ce00440f183cb032206fc29e857500a6010402383911e02069a029c36703c606fc29e806f0abe014c1c880d7090a0434050406f840a078c1b381f7028e01bc01184fd07ee11fc753407981520196303806480ef0084661407583ea0c92039c3f709fa135a038c06d17de2312036c5c7151d0006000894280d700044cf406980020322033c0010869019600081ba80bf00041a1405d80021e5a02dc0010695015e00081ce80a300040c4404d800230d2023c00116ed010e0008d7880830004365403b993e05e401d8041183a318a020c0710046327c022850b0082175c0ae83210ea9010633e8683140100ee0118c9f0bae00d401d80450a16042c3e0881b0daa01e450086830d4d00ee64f817900760444631403b993e32fc0bc8041000a00ea020c1b71b1e0f04545403b8002008c64f8cbf02f201844a185d7197e2cd46dc869d03c61c4c35388150eea1f8c0ae8179007602bc02180bb111100ee4f689ad15d2257a01cc001066900de1fa8036806b231c01d8bef153100961fb802280430084000c0990cea00e4468805b004a013436086c30d7e008c023813b00022f3410b843700a22f1a000c0390cea19e45408047004a013402086bf00ca1b0c0008379047e0a9413e813b006a008c01c86750cf219ec0488c2d19122fc46308129195a0c6c7748b1a808309140264001809a0094023813b004600e433b86750cf20004020898b12f60fdc02b809113b632f202bc9db178d01060268025008e04ec01c804100ea2ed2020c04d004a011c09d800100820344050803900ea008c624809b189a037c24c84fd0ba500060268025008e04ec01a802300721b0436186750cf2066c02b800100ba305c5c98c4902ee09e406f405d8d8601340128047027600d4360819b0072022402b86750cf60202000c065176a2ef4142800080af008c02686770cea19e433d898b12f6048c1fb88db178d011e01a8039004a013403286c10d8619d433c867b048a2f7409386fd00ae08fc0a98046806b00e4012804d00ca1b0c33a86bf027a09140538bdd055a229c7758034808f1afc03286c3055a1b0433b8675042e2ed45de8bc70002166c142898a80731b5403286c30d7e00940268039048a036428382a5027a19ec0a28085115100e633c867b008e00e436a805d00be226a02ec05b036a00e40118ccd0a0a037a01cc025009a1b0436186bf00ce00e409d81b5042d00e6011804d00ca1b0436186790d7e19ec5ee8245024e00e402b8bbd00022ed411f8217176e1764159805c80cf019c012867b028a01a2033c02500ce015c1fd4069804a019c02b86c10d861afc10b4067804a0134033813b07f5019e023805f804a013432a865d026a)) (q (ReplayFast.packedGroup 5 0x2426d40259956330c0098721093e0092010c49f008d001e0b28034800320e40008cc3007e010a000c05f029601247e388390042001c39083ad0d6e012c62f825500ee00ec2bd8b29198600043fc873300b600b2025c05f0296001c39080491f8e20e4029804b005201dc018805b195600ec0708f371d9d012e41c83ad0d6e012a02fc83900420eb41d2825507460be45f180070e4201247e3857b0d6e330c00080770e6601a402d803b089e179a024c8390042014c1e4890d02b60bcc024810080971ccc661404984da060418983ad074a0c540478ec300de3702003c83900a60084024809301d2001a020c8390063000403f8cc2801b1aa400686a90062017c0188b350b66015c0208695043a12fc27c40418096180c6fc842c80631aa4018804100f100c6030818d080e1aa408280311b0e15b2018c031009607a2030c04b0a86018435485390dbd01862708bfc809712fc0188061009624ec7268057043a3c12030c6a90019017e59a86de80832e8c020804d81fe330a020c5bf0019006e032844b04b63f1a007ccc3008214f41d7804d0106003c00d40418e4220e4029805f0082000424f812a808302f4045401b8a7a014c1d7804100ce0184042860f00d619c4182803508ce006c6f0870b142232ba035c067075e0e8c78782cf1001010601d80410e42000403640419f8e113c39080530a7a02041d786b719161f343f280410c1e01ac01b8820810b005401a8ccb0e5d020e02985ff14b50206029801e80c31adc1d780610081014e0298cc280ff004c3904079818a01e203ec57b003e01ac01d80ab19c501ee07c801500ae139203ac07516c606f203cc6b10115008e2ea8022806b14b401a407388c200d2037c4630069019e0b0803480c314dc01a40578a6600d201fc531006900e61b3820703c500661fa8022801b0004390400385fa0bec00c40019072000400680031f8e20843f487b5007200d44d38b7b007500e60018cc30932330c0ab844b001a00047e388210fd21ed4238803a80070034661828d0006055c263855f01cd0036661828d00460fac1fb82b880070004661828d0046000c655800d0932015a006ccc30fd61d9c24c8cc3001a007c35985fb09aa1854398828d0b2e00ec77284bb1d3a00fc11582e10756013412a8c7f191a338a001c0350bf60004661828d0046165c0028c7f007203ec67180030932013402b87eb0efa095c02a40578e92064c03240398ca236c4004c5a10f86193c5a7400199860a34011859700721acc41c85fb00d6007c004800d0002019c02b8cab19c600d4030815100d6007c07d8db105e20a1c3df80650fce096201cc8391f8e) (q (ReplayFast.packedGroup 4 0x1c414686d900a214e40098b4509c603e46ad8105000e12dc2a981b880270a340d680088007003c008800100050046004800f0002330c00a808a801f330c008800f001600ec39080090072001463f86f50032004a008c0050e42002c01d8cc3003e338c0438c7f03ea20e401b801104aa32343b087650fca1ed40de8821003611ca008c00b0e4200ec661801f18fe00246718087107200dc0068017002200bc0108fc717c2025a010c00b0e42002403e807b0079005e0048721107200dc0fa800b002e3f1c03e807b04c9005e004803703ea2f84032857900ea2e3407c844b004e2d12001c00300a9004e02a82fd003e07d418f87790fce06f40098064802b1504088874101f9004e17e81ed13ea008c7e386eb009d000e004800d000a07dc05b80110712017400a80130aa6338c00181d2802b0e246618009002a078c3978b45020a001c02b84bd160a001405b80170dea1c6200bc6d7093208ba009c4b7002e00cc48f802b0aa60162003c057000d002641c8025000a011400e8c7f00120154018806d198612c434280130e4200843dc8f35131e39242bc857b00ca3f1c314825b093e2f84225806304aa322c24880730d9e1282010ccc3006201b40108f2280130114000804100e212c400f800518fe009466180130e42003c0fa80290ca2) (ReplayFast.packedGroup 1 0x2001400188d3093e1b42002c00309710006051800080072fbc000c04d000a000c63f808b0022338c00e800f0002002c02a8009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34182 : (runProg 6 (evenMask 217) (s34182,get4 s34182 0) p34182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h75 h79 h84 h96 h99 h103 h104 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,Z6248,Z1741,Z1741⟩,⟨(R u126 Z2807 126),(R Z7386 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4596,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5615 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6500,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3021 57),Z7699,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4884 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5749 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,(R Z6852 u108 108),Z2247,Z2247⟩,Z3373⟩,⟨⟨Z680,Z5283,Z680,Z680⟩,⟨(R u84 Z1435 84),Z6020,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),(R Z7091 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R (R Z5510 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1762,Z6312,Z1762,Z1762⟩,⟨Z2839,(R Z7457 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z296,(R Z4774 u12 12),Z296,Z296⟩,⟨Z1121,(R (R Z5634 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u104 Z2074 104),(R Z6562 u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u64 Z3089 64),(R (R Z7764 u108 108) u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z487,(R Z4951 u127 127),Z487,Z487⟩,⟨(R (R Z1311 u30 30) u58 58),Z5794,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u7 Z713 7),Z5320,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1495,Z6064,Z1495,Z1495⟩,⟨(R (R Z2585 u54 54) u58 58),Z7162,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z5570,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1842 u35 35),Z6364,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u104 Z2907 104),Z7540,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),(R (R (R Z4827 u12 12) u32 32) u96 96),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103)⟩,⟨(R u7 Z1148 7),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6622 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z7850 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z5040,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1350,Z5853,Z1350,Z1350⟩,⟨(R u126 Z2393 126),(R Z6942 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3473⟩,⟨⟨Z799,(R (R (R Z5351 u32 32) u96 96) u127 127),Z799,Z799⟩,⟨(R Z1574 u32 32),Z6132,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u99 Z2658 99),(R Z7242 u75 75),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4436 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1048,(R (R Z5598 u32 32) u96 96),Z1048,Z1048⟩,⟨Z1905,(R Z6434 u108 108),Z1905,Z1905⟩,⟨(R u121 Z2955 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4857 u12 12),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5692 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2180,(R (R Z6760 u75 75) u108 108),Z2180,Z2180⟩,Z3317⟩,⟨⟨Z635,(R (R Z5237 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1391 u75 75),(R Z5872 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7012 u108 108),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3530⟩,⟨⟨(R u65 Z845 65),(R (R Z5418 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6184 u75 75),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2719,Z7314,Z2719,Z2719⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z5479,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,Z6264,Z1749,Z1749⟩,⟨(R u126 Z2815 126),(R Z7395 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4648 u127 127),Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5619 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z6518 u108 108),Z1975,Z1975⟩,⟨(R u57 Z3032 57),(R Z7721 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4891 u12 12),Z473,Z473⟩,⟨(R u121 Z1271 121),(R Z5760 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z6870 u108 108),Z2254,Z2254⟩,Z3382⟩,⟨⟨Z692,Z5296,Z692,Z692⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z7114 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z3996 u12 12),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z948 84),(R (R Z5514 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1805 99),Z6326,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2852,(R Z7475 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4783 u12 12) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,(R (R Z5639 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6578,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7774 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4979 u32 32) u96 96),Z491,Z491⟩,⟨Z1325,Z5829,Z1325,Z1325⟩,⟨Z2344,Z6895,Z2344,Z2344⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z5338,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1499,(R Z6086 u108 108),Z1499,Z1499⟩,⟨(R Z2608 u116 116),(R Z7179 u75 75),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5583 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1857 104),(R Z6386 u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2940 57),Z7572,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4831 u12 12) u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z6668 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z598 u108 108),Z5052,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1361,(R Z5859 u127 127),Z1361,Z1361⟩,⟨Z2403,(R Z6967 u108 108),Z2403,Z2403⟩,Z3498⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5395,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6146,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2668,(R Z7259 u75 75),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4456 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1054,(R (R Z5602 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z1921 u103 103),Z6450,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u121 Z2959 121),Z7652,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4863 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5699,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,(R Z6789 u108 108),Z2187,Z2187⟩,Z3322⟩,⟨⟨(R Z649 u79 79),(R (R Z5241 u32 32) u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1398,(R Z5964 u75 75),Z1398,Z1398⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z7032 u108 108) u116 116),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3545⟩,⟨⟨(R u65 Z853 65),(R Z5430 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z6200 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),Z7337,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z5499,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,(R Z6286 u116 116),Z1754,Z1754⟩,⟨Z2825,(R Z7419 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z287,Z4716,Z287,Z287⟩,⟨Z1107,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1107,Z1107⟩,⟨(R (R Z1998 u35 35) u40 40),(R Z6528 u116 116),(R (R Z1998 u35 35) u40 40),(R (R Z1998 u35 35) u40 40)⟩,⟨(R u121 Z3047 121),(R Z7730 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z479,(R Z4898 u12 12),Z479,Z479⟩,⟨(R u121 Z1279 121),(R Z5773 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R (R Z6879 u108 108) u116 116),Z2295,Z2295⟩,Z3388⟩,⟨⟨Z699,Z5305,Z699,Z699⟩,⟨(R (R Z1470 u30 30) u61 61),Z6044,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z7139,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4072 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R Z5518 u32 32) u96 96),Z961,Z961⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z6340,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7486 u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4798 u12 12) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1132 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6592,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7792 u108 108) u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4985 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1337,Z5835,Z1337,Z1337⟩,⟨(R u126 Z2377 126),Z6900,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3451⟩,⟨⟨Z758,(R (R Z5343 u32 32) u96 96),Z758,Z758⟩,⟨(R u126 Z1544 126),(R Z6104 u75 75),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R Z7196 u75 75),Z2613,Z2613⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4372 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5588 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1883,Z6400,Z1883,Z1883⟩,⟨(R u57 Z2947 57),Z7599,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4836 u12 12) u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5670,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6704 u116 116),Z2136,Z2136⟩,(R u64 Z3221 64)⟩,⟨⟨Z615,Z5206,Z615,Z615⟩,⟨Z1369,Z5863,Z1369,Z1369⟩,⟨Z2412,(R Z6988 u108 108),Z2412,Z2412⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6160,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2674,(R (R Z7268 u75 75) u108 108),Z2674,Z2674⟩,Z3739⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4463 u32 32) u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1064,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1064,Z1064⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6470,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7663 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4869 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R Z5706 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,Z3326⟩,⟨⟨Z653,(R (R (R Z5246 u32 32) u96 96) u127 127),Z653,Z653⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5984,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u104 Z2489 104),(R (R Z7049 u75 75) u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3550⟩,⟨⟨Z864,(R (R Z5434 u32 32) u96 96),Z864,Z864⟩,⟨Z1720,(R (R Z6218 u75 75) u108 108),Z1720,Z1720⟩,⟨Z2766,Z7356,Z2766,Z2766⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5505 u127 127),Z910,Z910⟩,⟨Z1758,Z6296,Z1758,Z1758⟩,⟨Z2830,(R Z7440 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z292,(R Z4749 u12 12),Z292,Z292⟩,⟨Z1114,(R (R Z5630 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u104 Z2070 104),Z6546,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3060 121),(R Z7755 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R (R Z4902 u12 12) u127 127),Z483,Z483⟩,⟨Z1290,Z5784,Z1290,Z1290⟩,⟨(R (R Z2319 u46 46) u61 61),Z6886,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3420⟩,⟨⟨Z703,Z5310,Z703,Z703⟩,⟨Z1476,Z6054,Z1476,Z1476⟩,⟨Z2563,(R Z7150 u116 116),Z2563,Z2563⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z5545,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,Z6354,Z1833,Z1833⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7518 u108 108),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4816 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5647 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z6606,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),(R Z7814 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z584,(R (R (R Z4990 u32 32) u96 96) u127 127),Z584,Z584⟩,⟨Z1341,(R Z5842 u127 127),Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6926,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨(R Z782 u32 32),(R (R Z5347 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨(R u99 Z2651 99),(R Z7221 u75 75),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4416,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5592 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1895,Z6416,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z7620,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4843 u12 12),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,Z5678,Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6727 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z624,Z5227,Z624,Z624⟩,⟨Z1385,(R Z5868 u127 127),Z1385,Z1385⟩,⟨Z2425,Z7001,Z2425,Z2425⟩,Z3521⟩,⟨⟨(R u1 Z828 1),Z5413,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6168,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2683,(R (R Z7287 u75 75) u108 108),Z2683,Z2683⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4556,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R (R Z5611 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u104 Z1954 104),(R Z6486 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7677,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z4879 u12 12),Z440,Z440⟩,⟨Z1235,(R Z5731 u127 127),Z1235,Z1235⟩,⟨(R (R Z2238 u75 75) u108 108),Z6842,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3353⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5273,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1428 84),Z5998,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),Z7070,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩,⟨⟨(R Z887 u20 20),(R (R Z5438 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R Z6232 u75 75),Z1729,Z1729⟩,⟨Z2771,Z7367,Z2771,Z2771⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5445,Z895,Z895⟩,⟨Z1743,Z6252,Z1743,Z1743⟩,⟨(R u126 Z2809 126),Z7387,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨Z1082,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z6504,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3022 57),Z7706,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z469,(R Z4887 u12 12),Z469,Z469⟩,⟨(R u121 Z1265 121),Z5754,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,(R Z6854 u116 116),Z2248,Z2248⟩,Z3375⟩,⟨⟨Z681,Z5286,Z681,Z681⟩,⟨Z1436,(R Z6022 u116 116),Z1436,Z1436⟩,⟨(R u121 Z2535 121),Z7101,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5511 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,Z6316,Z1764,Z1764⟩,⟨Z2847,Z7462,Z2847,Z2847⟩⟩,⟨⟨Z297,(R Z4775 u12 12),Z297,Z297⟩,⟨Z1123,(R (R Z5635 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u104 Z2075 104),(R Z6564 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 Z3090 64),(R Z7765 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z488,(R (R Z4953 u32 32) u96 96),Z488,Z488⟩,⟨(R (R Z1313 u30 30) u58 58),Z5800,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2336,Z6891,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u7 Z714 7),Z5325,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1496,Z6068,Z1496,Z1496⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7167 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4284,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R Z5571 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6368,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u104 Z2914 104),(R Z7553 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z334,(R (R (R Z4828 u12 12) u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z5041 u127 127),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1351,Z5854,Z1351,Z1351⟩,⟨(R u126 Z2394 126),Z6953,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3489⟩,⟨⟨Z802,Z5361,Z802,Z802⟩,⟨(R Z1577 u32 32),Z6134,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u99 Z2659 99),(R (R Z7244 u75 75) u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4440 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,(R (R Z5599 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1914,Z6440,Z1914,Z1914⟩,⟨(R u121 Z2956 121),Z7637,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4859 u12 12),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u20 20),Z5693,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u108 108),Z6773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3318⟩,⟨⟨Z644,(R (R Z5238 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1392 u75 75),Z5956,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7023 u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3531⟩,⟨⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6188 u75 75),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2735,(R Z7316 u108 108),Z2735,Z2735⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5484,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,Z6270,Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z7405,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨Z1103,(R (R Z5621 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6520 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7722,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,(R Z4892 u12 12),Z476,Z476⟩,⟨(R u121 Z1274 121),(R Z5767 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z6871,Z2256,Z2256⟩,Z3384⟩,⟨⟨Z693,Z5301,Z693,Z693⟩,⟨Z1461,Z6032,Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z7122,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩⟩,⟨⟨⟨Z35,(R (R (R Z4000 u12 12) u32 32) u96 96),Z35,Z35⟩,⟨(R u84 Z950 84),(R (R Z5515 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z6328,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z2855,(R Z7477 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R Z4785 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1127,(R (R Z5640 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6580,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7783 u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z492,(R (R Z4982 u32 32) u96 96),Z492,Z492⟩,⟨Z1328,(R Z5831 u127 127),Z1328,Z1328⟩,⟨Z2345,(R Z6897 u108 108),Z2345,Z2345⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R (R Z5340 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),(R Z6088 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2610 u116 116),(R Z7182 u75 75),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4319 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5585 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7574 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4833 u12 12) u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5666,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z599,Z5054,Z599,Z599⟩,⟨Z1363,Z5860,Z1363,Z1363⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,Z3500⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5396 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6148,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2669,(R (R Z7261 u75 75) u108 108),Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4457 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1056,(R (R Z5604 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1922,Z6452,Z1922,Z1922⟩,⟨(R u121 Z2960 121),Z7654,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4866 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5700,Z1212,Z1212⟩,⟨(R Z2188 u108 108),Z6800,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323⟩,⟨⟨Z650,(R (R Z5243 u32 32) u96 96),Z650,Z650⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5968,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2454,(R Z7033 u108 108),Z2454,Z2454⟩,Z3546⟩,⟨⟨(R u65 Z854 65),(R (R Z5431 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z6202 u75 75),Z1712,Z1712⟩,⟨Z2758,(R Z7339 u108 108),Z2758,Z2758⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z5500,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R Z6288 u116 116),Z1755,Z1755⟩,⟨Z2826,Z7428,Z2826,Z2826⟩⟩,⟨⟨Z288,(R Z4737 u12 12),Z288,Z288⟩,⟨Z1108,(R (R Z5625 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u104 Z2067 104),Z6532,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3048 121),Z7735,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z480,(R Z4899 u12 12),Z480,Z480⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z6881 u116 116),Z2310,Z2310⟩,Z3412⟩,⟨⟨Z700,(R Z5306 u127 127),Z700,Z700⟩,⟨(R (R Z1471 u30 30) u61 61),Z6046,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z7141 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R (R Z5519 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z6344 u116 116),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R Z2874 u103 103),Z7495,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4799 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5644 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6594 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4987 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1338,(R Z5836 u127 127),Z1338,Z1338⟩,⟨(R u126 Z2380 126),(R Z6911 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5344 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u126 Z1545 126),Z6112,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2617,(R (R Z7198 u75 75) u108 108),Z2617,Z2617⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5589 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1885,Z6404,Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7602,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4837 u12 12) u32 32) u96 96) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5671 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,Z6708,Z2140,Z2140⟩,Z3231⟩,⟨⟨Z620,(R (R Z5209 u32 32) u96 96),Z620,Z620⟩,⟨Z1372,Z5864,Z1372,Z1372⟩,⟨Z2413,Z6995,Z2413,Z2413⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z5402 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z6162 u116 116),Z1659,Z1659⟩,⟨Z2677,(R (R Z7279 u75 75) u108 108),Z2677,Z2677⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4464 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5608 u32 32) u96 96),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z6472,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z7674 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4874 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5707 u127 127),Z1224,Z1224⟩,⟨(R Z2210 u35 35),(R Z6825 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3341⟩,⟨⟨Z654,Z5256,Z654,Z654⟩,⟨(R u84 Z1422 84),Z5988,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2495 104),Z7056,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3563⟩,⟨⟨Z873,(R (R Z5435 u32 32) u96 96),Z873,Z873⟩,⟨Z1723,(R (R Z6220 u75 75) u108 108),Z1723,Z1723⟩,⟨Z2767,(R Z7358 u108 108),Z2767,Z2767⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5507 u127 127),Z915,Z915⟩,⟨Z1759,Z6300,Z1759,Z1759⟩,⟨Z2831,Z7447,Z2831,Z2831⟩⟩,⟨⟨Z293,(R (R Z4750 u12 12) u127 127),Z293,Z293⟩,⟨Z1116,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1116,Z1116⟩,⟨(R u104 Z2071 104),Z6548,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3069 u127 127),(R Z7757 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z484,(R (R Z4903 u12 12) u127 127),Z484,Z484⟩,⟨Z1291,Z5786,Z1291,Z1291⟩,⟨(R (R Z2320 u46 46) u61 61),Z6887,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z704,(R Z5311 u127 127),Z704,Z704⟩,⟨Z1479,Z6056,Z1479,Z1479⟩,⟨Z2576,(R Z7159 u108 108),Z2576,Z2576⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4201 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z5549,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6356,Z1834,Z1834⟩,⟨Z2878,Z7525,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4822 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5648 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z6608,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),(R Z7817 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z586,Z5010,Z586,Z586⟩,⟨Z1346,Z5848,Z1346,Z1346⟩,⟨(R u126 Z2388 126),(R Z6928 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3470⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5348 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1565,Z6124,Z1565,Z1565⟩,⟨Z2652,(R (R Z7223 u75 75) u108 108),Z2652,Z2652⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4420 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5595 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1897,Z6418,Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R Z7621 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4846 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5679 u127 127),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z6742,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z625,Z5231,Z625,Z625⟩,⟨(R Z1388 u75 75),Z5869,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2426,Z7003,Z2426,Z2426⟩,Z3522⟩,⟨⟨(R u1 Z830 1),Z5415,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1692 65),(R Z6172 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u20 20),Z7295,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4560,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R (R Z5612 u32 32) u96 96),Z1075,Z1075⟩,⟨Z1957,(R Z6488 u116 116),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7682 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,(R Z4881 u12 12),Z459,Z459⟩,⟨(R u57 Z1239 57),Z5741,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z6844 u108 108),Z2243,Z2243⟩,Z3355⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5275,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z6006,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),Z7076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩,⟨⟨(R Z888 u20 20),(R (R Z5439 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1735,Z6236,Z1735,Z1735⟩,⟨(R u126 Z2800 126),Z7371,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5447,Z897,Z897⟩,⟨Z1744,Z6256,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R Z7392 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z259,Z4636,Z259,Z259⟩,⟨Z1088,(R (R Z5617 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z1966 104),Z6510,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3030 57),(R Z7708 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z470,(R (R Z4888 u12 12) u127 127),Z470,Z470⟩,⟨(R u121 Z1268 121),Z5757,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,Z6857,Z2250,Z2250⟩,Z3376⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨(R u84 Z1440 84),(R Z6024 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2538 121),(R Z7103 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5512 u32 32) u96 96),Z943,Z943⟩,⟨(R u99 Z1793 99),Z6318,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2848,(R Z7464 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z298,(R Z4780 u12 12),Z298,Z298⟩,⟨Z1124,(R (R Z5636 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u104 Z2076 104),Z6570,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3091,Z7770,Z3091,Z3091⟩⟩,⟨⟨Z489,(R (R Z4966 u32 32) u96 96),Z489,Z489⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5810 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2339,Z6892,Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u7 Z716 7),(R (R Z5327 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨Z2596,(R (R Z7168 u108 108) u116 116),Z2596,Z2596⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z5575,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1848 99),Z6378,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u104 Z2920 104),(R Z7555 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4829 u12 12) u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5661,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z6660 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5045,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1355,Z5855,Z1355,Z1355⟩,⟨Z2401,(R Z6955 u108 108),Z2401,Z2401⟩,Z3491⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5371,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1579,Z6136,Z1579,Z1579⟩,⟨(R Z2661 u116 116),(R Z7251 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4448 u32 32) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1051,(R (R Z5600 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z1919 u103 103),(R Z6444 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2957 121),(R Z7639 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4861 u12 12),Z387,Z387⟩,⟨(R Z1206 u32 32),Z5695,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2185 u108 108),(R Z6775 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3319⟩,⟨⟨(R Z646 u79 79),(R (R Z5239 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1393 u75 75),Z5958,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7025 u116 116),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3533⟩,⟨⟨(R u65 Z849 65),Z5427,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6192 u75 75),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7326,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z5486,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,Z6272,Z1752,Z1752⟩,⟨(R u126 Z2818 126),(R Z7407 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z272,(R Z4672 u127 127),Z272,Z272⟩,⟨Z1104,(R (R Z5622 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6524,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7727 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z477,(R Z4895 u12 12),Z477,Z477⟩,⟨(R u121 Z1276 121),Z5770,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6873,Z2259,Z2259⟩,Z3385⟩,⟨⟨Z695,Z5303,Z695,Z695⟩,⟨Z1464,(R Z6036 u75 75),Z1464,Z1464⟩,⟨(R u121 Z2547 121),(R Z7124 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R (R Z5516 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z6334 u108 108),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2858,Z7478,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4786 u12 12) u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,(R (R Z5641 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6586 u108 108),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7785 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4983 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,Z5832,Z1331,Z1331⟩,⟨Z2346,Z6898,Z2346,Z2346⟩,Z3446⟩,⟨⟨(R u7 Z723 7),(R (R Z5341 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z6092,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,(R (R Z7184 u75 75) u108 108),Z2611,Z2611⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4320 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5586 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1876,(R Z6394 u116 116),Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z7582,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4834 u12 12) u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5668,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3219 64)⟩,⟨⟨Z606,(R Z5055 u127 127),Z606,Z606⟩,⟨Z1364,(R Z5861 u127 127),Z1364,Z1364⟩,⟨Z2406,(R Z6978 u108 108),Z2406,Z2406⟩,Z3501⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5397,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z6154 u108 108),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2671,(R Z7262 u75 75),Z2671,Z2671⟩,Z3737⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4460 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1058,(R (R Z5605 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z1923 u103 103),Z6456,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2961 121),(R Z7656 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4867 u12 12) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),Z5703,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2189,(R Z6802 u108 108),Z2189,Z2189⟩,Z3324⟩,⟨⟨(R Z651 u79 79),(R (R Z5244 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5972,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2461,(R Z7034 u116 116),Z2461,Z2461⟩,Z3547⟩,⟨⟨(R u65 Z856 65),(R (R Z5432 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1713,(R Z6210 u75 75),Z1713,Z1713⟩,⟨Z2761,Z7347,Z2761,Z2761⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5502 u127 127),Z907,Z907⟩,⟨Z1756,Z6292,Z1756,Z1756⟩,⟨Z2827,(R Z7430 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z290,(R (R (R Z4738 u12 12) u32 32) u96 96),Z290,Z290⟩,⟨Z1110,(R (R Z5628 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u104 Z2068 104),Z6536,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3058 121),Z7738,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z481,(R (R Z4900 u12 12) u127 127),Z481,Z481⟩,⟨Z1282,Z5781,Z1282,Z1282⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6884 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z701,Z5307,Z701,Z701⟩,⟨(R (R Z1472 u30 30) u61 61),Z6048,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2556,Z7146,Z2556,Z2556⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z6348,Z1818,Z1818⟩,⟨(R (R Z2875 u103 103) u127 127),Z7506,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4800 u12 12) u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5645 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R Z6596 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4988 u32 32) u96 96),Z519,Z519⟩,⟨Z1339,(R Z5837 u127 127),Z1339,Z1339⟩,⟨(R u126 Z2382 126),(R (R Z6913 u75 75) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3455⟩,⟨⟨(R Z780 u12 12),(R (R Z5345 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1546 126),Z6114,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R Z7209 u75 75),Z2620,Z2620⟩,Z3677⟩⟩,⟨⟨⟨Z87,Z4392,Z87,Z87⟩,⟨Z1023,(R (R Z5590 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1888,Z6408,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z7606,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4839 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5673,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z621,(R Z5221 u127 127),Z621,Z621⟩,⟨Z1376,Z5866,Z1376,Z1376⟩,⟨Z2415,(R Z6997 u108 108),Z2415,Z2415⟩,Z3517⟩,⟨⟨(R u1 Z823 1),Z5406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z6164 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R (R Z7281 u75 75) u116 116),Z2678,Z2678⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R Z5609 u32 32) u96 96),Z1072,Z1072⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6480 u108 108),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7675,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u12 12) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5715,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u99 Z2226 99),Z6833,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3351⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨Z1423,Z5992,Z1423,Z1423⟩,⟨(R (R Z2503 u108 108) u128 128),Z7062,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3564⟩,⟨⟨Z882,(R (R Z5436 u32 32) u96 96),Z882,Z882⟩,⟨Z1724,(R Z6224 u75 75),Z1724,Z1724⟩,⟨Z2769,Z7364,Z2769,Z2769⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z5508 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1760,Z6304,Z1760,Z1760⟩,⟨Z2833,(R Z7449 u108 108),Z2833,Z2833⟩⟩,⟨⟨Z294,(R (R (R Z4771 u12 12) u32 32) u96 96),Z294,Z294⟩,⟨Z1118,(R (R Z5632 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u104 Z2072 104),(R Z6554 u108 108),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3071,Z7758,Z3071,Z3071⟩⟩,⟨⟨Z485,Z4935,Z485,Z485⟩,⟨Z1302,(R Z5787 u127 127),Z1302,Z1302⟩,⟨Z2326,Z6888,Z2326,Z2326⟩,Z3424⟩,⟨⟨(R u7 Z707 7),(R Z5312 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z6058,Z1484,Z1484⟩,⟨(R (R Z2581 u54 54) u58 58),Z7160,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4204 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),Z5562,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1838,Z6358,Z1838,Z1838⟩,⟨Z2885,(R Z7527 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R Z4824 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6614 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3199 126),(R Z7837 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z589,Z5019,Z589,Z589⟩,⟨Z1347,Z5850,Z1347,Z1347⟩,⟨(R u126 Z2390 126),Z6934,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3471⟩,⟨⟨Z795,(R (R Z5349 u32 32) u96 96),Z795,Z795⟩,⟨Z1566,Z6126,Z1566,Z1566⟩,⟨(R u99 Z2655 99),(R Z7232 u75 75),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z4424 u32 32) u96 96),Z141,Z141⟩,⟨Z1046,(R (R Z5596 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1902,Z6426,Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z7622,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4847 u12 12),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1198,Z5689,Z1198,Z1198⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6744 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z631,(R Z5234 u127 127),Z631,Z631⟩,⟨Z1389,(R Z5870 u127 127),Z1389,Z1389⟩,⟨Z2427,(R Z7005 u108 108),Z2427,Z2427⟩,Z3524⟩,⟨⟨(R u65 Z840 65),(R Z5416 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z6176 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u20 20),Z7301,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5613 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1959,Z6492,Z1959,Z1959⟩,⟨(R u57 Z3019 57),(R (R Z7683 u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4882 u12 12) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),Z5745,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z6848,Z2244,Z2244⟩,Z3357⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5276 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1430,Z6008,Z1430,Z1430⟩,⟨(R u57 Z2515 57),(R Z7078 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3570⟩,⟨⟨(R u84 Z891 84),(R (R Z5440 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1738,Z6240,Z1738,Z1738⟩,⟨(R u126 Z2803 126),(R Z7375 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5474,Z899,Z899⟩,⟨Z1746,Z6260,Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R Z7394 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,Z4644,Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5618 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨(R u57 Z3031 57),(R Z7719 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,(R Z4889 u12 12),Z472,Z472⟩,⟨(R u121 Z1270 121),Z5759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z6859 u108 108),Z2253,Z2253⟩,Z3378⟩,⟨⟨Z689,(R Z5291 u127 127),Z689,Z689⟩,⟨(R Z1443 u96 96),Z6028,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5513 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1799 99),Z6320,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2850,(R Z7466 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z302 7),(R Z4782 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1125,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1125,Z1125⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6572,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R Z3095 u58 58),(R Z7772 u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z490,Z4971,Z490,Z490⟩,⟨Z1322,(R Z5816 u127 127),Z1322,Z1322⟩,⟨Z2342,Z6893,Z2342,Z2342⟩,Z3441⟩,⟨⟨(R u7 Z719 7),Z5333,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1498,Z6080,Z1498,Z1498⟩,⟨(R Z2607 u116 116),(R Z7169 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4313,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z5578,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6380,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7561 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4830 u12 12) u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5663,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6664,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5049,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1358,Z5858,Z1358,Z1358⟩,⟨Z2402,Z6965,Z2402,Z2402⟩,Z3495⟩,⟨⟨(R Z806 u79 79),(R Z5381 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1590,Z6138,Z1590,Z1590⟩,⟨Z2667,(R (R Z7253 u75 75) u108 108),Z2667,Z2667⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4453 u32 32) u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1053,(R (R Z5601 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z1920 u103 103),Z6448,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u121 Z2958 121),Z7646,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4862 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5696,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2186 u108 108),Z6787,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨(R Z647 u79 79),(R (R Z5240 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7031 u108 108),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z6196 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7328 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z5487 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1753,Z6284,Z1753,Z1753⟩,⟨Z2821,Z7417,Z2821,Z2821⟩⟩,⟨⟨Z285,Z4688,Z285,Z285⟩,⟨Z1105,(R (R Z5623 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6526 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R (R Z7728 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z478,(R Z4896 u12 12),Z478,Z478⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2265 u12 12),(R Z6878 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3386⟩,⟨⟨Z696,Z5304,Z696,Z696⟩,⟨(R (R Z1469 u30 30) u61 61),Z6040,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7131,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5517 u32 32) u96 96),Z958,Z958⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6336 u108 108),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2864,(R Z7485 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z308 7),(R Z4797 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1129,Z1129⟩,⟨Z2083,(R Z6588 u108 108),Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7791 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4984 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1336,(R Z5834 u127 127),Z1336,Z1336⟩,⟨Z2347,(R Z6899 u116 116),Z2347,Z2347⟩,Z3447⟩,⟨⟨(R u7 Z725 7),(R (R Z5342 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z6100,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2612 u116 116),(R Z7185 u75 75),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4369 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5587 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1879,(R Z6396 u116 116),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z7591,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4835 u12 12) u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5669,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6700 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z609,(R Z5056 u127 127),Z609,Z609⟩,⟨Z1368,(R Z5862 u127 127),Z1368,Z1368⟩,⟨Z2407,Z6986,Z2407,Z2407⟩,Z3503⟩,⟨⟨Z811,Z5399,Z811,Z811⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6158,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2672,(R Z7266 u75 75),Z2672,Z2672⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4461 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1062,(R (R Z5606 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1924,Z6460,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7661,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4868 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5705,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2193,Z6812,Z2193,Z2193⟩,Z3325⟩,⟨⟨Z652,(R (R Z5245 u32 32) u96 96),Z652,Z652⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5980,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u104 Z2482 104),(R Z7047 u75 75),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3548⟩,⟨⟨Z859,(R (R Z5433 u32 32) u96 96),Z859,Z859⟩,⟨Z1718,(R Z6212 u75 75),Z1718,Z1718⟩,⟨Z2764,(R Z7349 u108 108),Z2764,Z2764⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5503,Z909,Z909⟩,⟨Z1757,Z6294,Z1757,Z1757⟩,⟨Z2828,Z7438,Z2828,Z2828⟩⟩,⟨⟨Z291,(R Z4748 u12 12),Z291,Z291⟩,⟨Z1113,(R (R Z5629 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z2069 104),Z6538,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z3059 121),Z7742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z482,(R Z4901 u12 12),Z482,Z482⟩,⟨Z1288,Z5783,Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z702,Z5308,Z702,Z702⟩,⟨Z1475,Z6052,Z1475,Z1475⟩,⟨Z2560,(R Z7148 u108 108),Z2560,Z2560⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4197,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5543,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨(R (R Z2876 u103 103) u127 127),Z7516,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4813 u12 12) u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6600,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7813 u108 108) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z583,(R (R Z4989 u32 32) u96 96),Z583,Z583⟩,⟨Z1340,Z5841,Z1340,Z1340⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5346 u32 32) u96 96),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1547 u96 96),Z6118,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2622,(R (R Z7211 u75 75) u108 108),Z2622,Z2622⟩,Z3683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R (R Z5591 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1893,Z6412,Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R Z7619 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4842 u12 12),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),Z5676,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6725,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z623,(R (R Z5222 u32 32) u96 96),Z623,Z623⟩,⟨Z1378,(R Z5867 u127 127),Z1378,Z1378⟩,⟨Z2423,(R Z6999 u116 116),Z2423,Z2423⟩,Z3519⟩,⟨⟨(R u1 Z827 1),Z5410,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),Z6166,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2680,(R Z7282 u75 75),Z2680,Z2680⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4548,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R (R Z5610 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u104 Z1951 104),Z6484,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7676 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4876 u12 12),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1232 u96 96),(R Z5716 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u99 Z2232 99),(R Z6835 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3352⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨Z1424,Z5996,Z1424,Z1424⟩,⟨Z2507,(R Z7064 u108 108),Z2507,Z2507⟩,Z3566⟩,⟨⟨(R Z885 u20 20),(R (R Z5437 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R (R Z6228 u75 75) u116 116),Z1726,Z1726⟩,⟨Z2770,(R Z7366 u108 108),Z2770,Z2770⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z5509 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1761,Z6308,Z1761,Z1761⟩,⟨Z2836,Z7455,Z2836,Z2836⟩⟩,⟨⟨Z295,(R Z4772 u12 12),Z295,Z295⟩,⟨Z1119,(R (R Z5633 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u104 Z2073 104),Z6560,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u64 Z3088 64),(R Z7763 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z486,Z4950,Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5788 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2330,Z6889,Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R (R Z5314 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z6060,Z1487,Z1487⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7161 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R Z5565 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u35 35) u40 40),Z6360,(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨(R u64 Z2887 64),Z7533,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4826 u12 12) u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5650 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6620,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),(R Z7839 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z593 u75 75),Z5034,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1349,(R Z5852 u127 127),Z1349,Z1349⟩,⟨(R u126 Z2391 126),Z6940,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨Z797,(R (R Z5350 u32 32) u96 96),Z797,Z797⟩,⟨Z1569,Z6128,Z1569,Z1569⟩,⟨(R u99 Z2656 99),(R (R Z7234 u75 75) u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4428 u32 32) u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1047,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1047,Z1047⟩,⟨Z1903,Z6428,Z1903,Z1903⟩,⟨(R u121 Z2954 121),(R Z7627 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4848 u12 12) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5691,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2171,(R Z6758 u75 75),Z2171,Z2171⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z632,(R (R Z5236 u32 32) u96 96),Z632,Z632⟩,⟨(R Z1390 u75 75),(R Z5871 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2428,Z7010,Z2428,Z2428⟩,Z3527⟩,⟨⟨(R u65 Z843 65),(R Z5417 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z6180 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2691 u20 20),(R Z7303 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5614 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u104 Z1962 104),Z6496,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3020 57),Z7691,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4883 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),Z5748,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6850,Z2245,Z2245⟩,Z3372⟩,⟨⟨Z679,Z5280,Z679,Z679⟩,⟨(R u84 Z1434 84),(R Z6014 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),Z7089,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩,⟨⟨(R u84 Z892 84),(R (R Z5441 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1740,Z6244,Z1740,Z1740⟩,⟨(R u126 Z2806 126),(R Z7384 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34182 ok34182)
