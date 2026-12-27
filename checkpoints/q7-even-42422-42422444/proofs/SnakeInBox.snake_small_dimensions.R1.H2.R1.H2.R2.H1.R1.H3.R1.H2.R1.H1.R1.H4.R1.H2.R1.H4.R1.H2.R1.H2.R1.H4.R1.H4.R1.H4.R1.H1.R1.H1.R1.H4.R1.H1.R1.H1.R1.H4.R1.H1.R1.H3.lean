import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7305703361494888349704) (lf 90117)) (node (lf 1450149) (lf 94561892663324) (lf 1450149) (lf 1450149)) (node (lf 13758980293) (lf 1116991671688151092) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929895) (lf 1053962166686400598) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9740205143287027277830) (lf 819749699241558060) (lf 7305703368091958116372) (lf 9740205143287027277830)) (node (lf 62126769446957) (lf 1144019866924613660) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 1144014369366655030) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 1103478674856214536) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 125353654517846) (lf 8781623047872106397734) (lf 954846693886673028)) (node (lf 106115288703129) (lf 9150395803058917769260) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029609626) (lf 1144039658134208570) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 1130496975293464602) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 8486322012608304431128) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 9150666019036560490540) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369543845) (lf 128649974693960) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 138001998348358) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3408249) (lf 8781623031379431981064) (lf 1597573)) (node (lf 129204227498147) (lf 98960878764060) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 9150620987438333214772) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 1117021358502264918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 94567463469188) (lf 98965106901044) (lf 6493992586751244533782) (lf 94567463469188)) (node (lf 3691421747) (lf 1035940071326973980) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 918839882200645690) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 1103512759717183496) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 1053968765702455398) (lf 891820490707484740) (lf 819738705199775878)) (node (lf 532539) (lf 1026915279751823404) (lf 532539) (lf 532539)) (node (lf 69825364418639) (lf 1053947873035092032) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 1103490771363348516) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 8486367048604578218008) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 98961818337332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 1035953265466703944) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 1103500669115629636) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 83571943637016) (lf 6272568601973985820684) (lf 4630585349)) (node (lf 95119232770189) (lf 954863182198259740) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 7527136373262611120182) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 8855464099248444571744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 126452897726522) (lf 1071957876451164182) (lf 1140957193)) (node (lf 1098977826827436180) (lf 128649974693916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 126450682888250) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 1130514566540247052) (lf 2056413) (lf 2056413))) (node (node (lf 14563877015) (lf 1053925882802176024) (lf 7969903275824812474438) (lf 14563877015)) (node (lf 96114251527134608856825886) (lf 1026915279751938092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 23623114846) (lf 1053947873035206720) (lf 23623114846) (lf 23623114846)) (node (lf 3244315) (lf 1103500667102363686) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436579) (lf 8043735262827291246616) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 8855301945472603127860) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 9150611993433217990732) (lf 16712081637) (lf 16712081637)) (node (lf 3277145) (lf 1130534362850115672) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 9328607260) (lf 8191237151226128269324) (lf 13221798021)) (node (lf 4228243495) (lf 125351036928028) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1144014369366540342) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 9150666053121420951658) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1053947875249963072) (lf 7231979450987862016036) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080989262411497500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204568) (lf 125351037157434) (lf 136354006204568) (lf 136354006204568)) (node (lf 1148555360443547838) (lf 1130488178931875862) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50031738724379) (lf 7084360455804573614104) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 8412697176895033917484) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181459523) (lf 1035940071326974024) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 138001058758704) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952352403462) (lf 8412697165899917639704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 8486421107193269551156) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498218) (lf 9371954912317672259668) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375461) (lf 828744803935240200) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286727) (lf 3408241) (lf 909828288926007304) (lf 286727)) (node (lf 12416589961) (lf 954857684640038940) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849541) (lf 8486484157588052852788) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833871) (lf 1035951066443415638) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 352267) (lf 954857688062918700) (lf 999900282278887444) (lf 352267)) (node (lf 11216124826914795126800) (lf 119852807815196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 8486529194683838267446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 1103486371437723656) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087250813060) (lf 136348502523990) (lf 1071957877793341482) (lf 954862087250813060)) (node (lf 136901614280857) (lf 819749695013699628) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853205) (lf 1144040757645852730) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 1130511268944838682) (lf 3227913) (lf 3227913))) (node (node (lf 1573016) (lf 83567716024344) (lf 1573016) (lf 1573016)) (node (lf 55530236715013) (lf 7527091336166825705524) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029808365639) (lf 1008926169741606984) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162439) (lf 138003206307928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3506553) (lf 6124985642184786214924) (lf 1597575)) (node (lf 1053936882281627786) (lf 981883680853491740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989319) (lf 9372026952319524274228) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 8486511200076538052698) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 139275) (lf 1116991672695062580) (lf 7231871356900223533078) (lf 139275)) (node (lf 12148170915) (lf 981901273039798300) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1008911876090232890) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 1130488178260787212) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1080992560946429959) (lf 999907981276201030) (lf 13745439023113)) (node (lf 532533) (lf 1116987273641410604) (lf 532533) (lf 532533)) (node (lf 123710025195727) (lf 8633995066380284166208) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293461) (lf 1130534359360454692) (lf 3293461) (lf 3293461))) (node (node (lf 8338730055520019054755) (lf 83568655663128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1035926877187293236) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1053968763756265544) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 1130534361507938372) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 83571943997464) (lf 7969669056758351577100) (lf 2483200005)) (node (lf 1062946280693907620) (lf 1035927976698888220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079629) (lf 8412580088802280210486) (lf 16175079629) (lf 16175079629)) (node (lf 16175194289) (lf 9371981940512506298464) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 128649974464523) (lf 7969885235038023893014) (lf 1543675923)) (node (lf 30239992635415) (lf 1008926169741606940) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 139646433034298) (lf 66526963769417) (lf 66526963769417)) (node (lf 137455329968348) (lf 1130488178797658132) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10268876937) (lf 6641602569237720039448) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117039) (lf 1116987273641525292) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321433) (lf 8412724209487914467392) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 1130500274902138922) (lf 3195173) (lf 3195173))) (node (node (lf 12148056197) (lf 8634031073187070640152) (lf 12148056197) (lf 12148056197)) (node (lf 1477229061188665412) (lf 954862082686779444) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 136355549855972) (lf 1026937269984608340) (lf 136355549855972) (lf 136355549855972)) (node (lf 3440987) (lf 6272523563778688778248) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 9060286492) (lf 828744804740546580) (lf 188423)) (node (lf 11879702695) (lf 136347495383068) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 954863182332723254) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 1130480481410842632) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 9328836680) (lf 828759099599880230) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1144040757645852700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 136347495612474) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 134702523662358) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 810731501582188568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 9371927868729675431980) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 981901273039798344) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 1103490772168654896) (lf 3309873) (lf 3309873))) (node (node (lf 15503646887) (lf 9371954879332323426328) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461699) (lf 8265096207105371308084) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 9371972926716181774420) (lf 16175177963) (lf 16175177963)) (node (lf 3506533) (lf 828747002958528520) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 7231979435594699227144) (lf 286739)) (node (lf 828759099600830600) (lf 1035922479140667420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14832738501) (lf 8486511179185817124916) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332299202606) (lf 1144037459110920278) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1400971) (lf 1053936880133685292) (lf 7969876226739257507860) (lf 1400971)) (node (lf 12953460911) (lf 128649974579228) (lf 12953460911) (lf 12953460911)) (node (lf 48934106587207) (lf 9371972910223507357750) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 1103490769484300296) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 1053962168901124186) (lf 891813893100847152) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 8412535047308448284716) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 1144050653250650170) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1130525562596212762) (lf 3178765) (lf 3178765))) (node (node (lf 15033958552) (lf 1035911484024504344) (lf 15033958552) (lf 15033958552)) (node (lf 117111747289283) (lf 8486322028001467220020) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1117012562409111624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 138004682702958) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7010429357724455305228) (lf 1335443)) (node (lf 3288703019) (lf 1053941275965161500) (lf 3288703019) (lf 3288703019)) (node (lf 1695943) (lf 100061329965110) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017742) (lf 8634112174264247173210) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647199) (lf 954863182198259723) (lf 828755799991205910) (lf 647199)) (node (lf 1482805) (lf 1053958868151468060) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1080969471201902650) (lf 53332287348809) (lf 53332287348809)) (node (lf 25233924184) (lf 1103478675124649996) (lf 25233924184) (lf 25233924184))) (node (node (lf 1261056275853262868) (lf 819738698689249304) (lf 1071975470918910040) (lf 1261056275853262868)) (node (lf 434205) (lf 8633941012189639344172) (lf 434205) (lf 434205)) (node (lf 123160269373646) (lf 8486457142587358347328) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277079) (lf 134702523793446) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 1053925882802536472) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1144013269854797876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1080992560946430024) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 1130525565549002822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 828755799320117260) (lf 10000343173)) (node (lf 1433647) (lf 1144014369366392860) (lf 1433647) (lf 1433647)) (node (lf 16107962574) (lf 9150449851752004452406) (lf 16107962574) (lf 16107962574)) (node (lf 974947) (lf 8855473108646722584676) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 139647037456442) (lf 972878684917268506) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1026943867054456860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103971162662587912732344344) (lf 1117004865827602490) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1720444884563640382) (lf 134702523645972) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119309428007061) (lf 774702704563159064) (lf 119309428007061) (lf 119309428007061)) (node (lf 139650863194286) (lf 8412670155297269645356) (lf 139650863194286) (lf 139650863194286)) (node (lf 15101305049) (lf 9371972915721065496640) (lf 15101305049) (lf 15101305049)) (node (lf 3227943) (lf 1130511270018580522) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 981868287690981400) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1026919677798449204) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 1117009263874195540) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 7305541231908302716936) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 9328836636) (lf 6272631656766815633428) (lf 1237127)) (node (lf 12819226795) (lf 954868679756480540) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 8855392018564662329398) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056403) (lf 1130485978969063432) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 116557561380948) (lf 909828290939273254) (lf 99516071190675)) (node (lf 136901614297269) (lf 1144046255204073500) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 1053962166686400570) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 1130512368188047382) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 8486313005409049673752) (lf 119857170497674) (lf 119857170497674)) (node (lf 15235326147) (lf 8634103141776224976940) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1053958868151468104) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 1130522265537675312) (lf 3424567) (lf 3424567))) (node (node (lf 1368229) (lf 8634112137980363456536) (lf 1368229) (lf 1368229)) (node (lf 8634058124478226456714) (lf 8855392017465150701620) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177957) (lf 8855491114249139077204) (lf 16175177957) (lf 16175177957)) (node (lf 3457383) (lf 6493992579054663139336) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 7969885227341442498568) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1144008871808172060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 8855464075059188760628) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090831) (lf 1144039658134208598) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 80999653353768227677749252) (lf 819754097556504628) (lf 8191327227616722354196) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 954875276826345500) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641470487) (lf 9371999931821271629878) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 1103500665089097736) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 1035951068658057312) (lf 7969876242132420296752) (lf 84023517546408279781031942)) (node (lf 3959775259) (lf 954857684640153644) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701915) (lf 981890277923422272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 1130500274499485732) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 864790088797077556) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 1053965465221333064) (lf 16040911075) (lf 16040911075)) (node (lf 3162443) (lf 1103500668712976446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 3441023) (lf 7969660049559096819724) (lf 1089541)) (node (lf 3288703013) (lf 100059450884124) (lf 3288703013) (lf 3288703013)) (node (lf 14966972619) (lf 1053942375476838454) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 9150639022727563657306) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433735) (lf 9060286522) (lf 891813891356016662) (lf 1433735)) (node (lf 99517816152213) (lf 119852807929884) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 5771952186) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089211) (lf 1130507969470382092) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462613) (lf 954846689523630104) (lf 7969885260326791331908) (lf 101715094462613)) (node (lf 69823350956091) (lf 954857684640268332) (lf 69823350956091) (lf 69823350956091)) (node (lf 139652943790286) (lf 981890277923536960) (lf 139652943790286) (lf 139652943790286)) (node (lf 3490073) (lf 1130511269750145062) (lf 3490073) (lf 3490073))) (node (node (lf 11611185315) (lf 7822338305145354944536) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 864790090273521716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 1144050653250650184) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 1130534361910591562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 98965106622492) (lf 972878683977744396) (lf 11074117765)) (node (lf 7449485359) (lf 116553870163996) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1026920777310076982) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 9372063007504822370404) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 105562176667712) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 105015642841255) (lf 1117015860944044060) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762026649) (lf 1053958868151468090) (lf 136903762026649) (lf 136903762026649)) (node (lf 140204310257855) (lf 1103500665894404116) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822186296669536392) (lf 8633850929201975492632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389105) (lf 1035922479141011500) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 954875276826345544) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 1130522265135022122) (lf 3162411) (lf 3162411))) (node (node (lf 10846928735012479320070) (lf 1080947480969527320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1144013269854912564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 9371927890719907987540) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 7231790284410349322248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947292) (lf 7231871355800711905300) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 1035933474257109020) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 1026920777310191670) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 1103473177297993736) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 1117009264881107028) (lf 7231979452087373643814) (lf 117108257235077)) (node (lf 12416639129) (lf 7822230229749414133804) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1144037459110920250) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 1130525562327777302) (lf 3416479) (lf 3416479))) (node (node (lf 1946329101) (lf 9371756720948718764056) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 8634112148975479734316) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542244) (lf 119852807929928) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277119) (lf 134702926594110) (lf 3277119) (lf 3277119))) (node (node (lf 12416508041) (lf 9150666008041444212760) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 1008905279020646452) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 9372026969911710318676) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 6494019600652427411464) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 7969786148149640167432) (lf 155653)) (node (lf 12416491657) (lf 864785690750451740) (lf 12416491657) (lf 12416491657)) (node (lf 14832738507) (lf 1144013269855027252) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574827) (lf 1117012562409111638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83572078723204) (lf 94561892663303) (lf 882806691967041556) (lf 83572078723204)) (node (lf 62125695672337) (lf 112155286896668) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 9371927874227233570870) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 1130500272620437512) (lf 2007221) (lf 2007221))) (node (node (lf 954862087250813074) (lf 126452897726550) (lf 828759099868315690) (lf 954862087250813074)) (node (lf 136902151184565) (lf 9371756731943835041836) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224362949183415074970) (lf 1053968763756265530) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 1130500273828397082) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 8633895965198249279512) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 131948912230472) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 134703731900490) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3424633) (lf 5534689831825006821388) (lf 1138823)) (node (lf 783720904639398026) (lf 918833285130780700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9371981916323250487348) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 1117024657037197398) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112159649513604) (lf 1008905281637974068) (lf 7305649325995941199894) (lf 112159649513604)) (node (lf 3959857203) (lf 1053954470104891420) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 954868679756480570) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783927) (lf 1130534357481406472) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065759912070) (lf 1117019160485757030) (lf 972885284000301124) (lf 100065759912070)) (node (lf 483381) (lf 1035922479140782124) (lf 483381) (lf 483381)) (node (lf 105784551419033653416149022) (lf 1116998268757803072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 1130514568150859812) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 8633941001194523066392) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 981883680853540916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1053967664244621384) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 1103503967650562116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 774702707851493400) (lf 6493929530858903093260) (lf 1409392645)) (node (lf 97318390243469) (lf 100061329932316) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190349) (lf 7822284278442500816950) (lf 15101190349) (lf 15101190349)) (node (lf 24696987696) (lf 9150612004428334268512) (lf 24696987696) (lf 24696987696))) (node (node (lf 3288473613) (lf 126450682773515) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 1098979476296204436) (lf 131948912230428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865737) (lf 128649974579258) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 1103500665357533196) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462601) (lf 1080947480969052184) (lf 8191327255104513048646) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 1035922479140896812) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556818520) (lf 1080969471202082880) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277083) (lf 1130522264866586662) (lf 3277083) (lf 3277083))) (node (node (lf 12148121765) (lf 8265096191712208519192) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 9150449850652492824628) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 9372062994310682837068) (lf 1974501) (lf 1974501)) (node (lf 3342681) (lf 1130534363252768862) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7231862348606289805445) (lf 105557411463175) (lf 7453376395475658784780) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 126450682773532) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7822338321638029361206) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 9372063010803357253738) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 112159514787912) (lf 7305766427282834440228) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1144039658134208540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007576) (lf 126450683002938) (lf 136354476007576) (lf 136354476007576)) (node (lf 1148555359906676926) (lf 1130494776001740822) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50031738740763) (lf 810731500642664472) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 8486484153190006341676) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1053954470104891464) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 1130507971886301232) (lf 3178801) (lf 3178801))) (node (node (lf 12282290339) (lf 9371927857734559154200) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 8855355988668131672116) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444023324234301610) (lf 8634103163766457532500) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391845) (lf 7231799291609604079624) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 972878683709308936) (lf 155659)) (node (lf 1515697) (lf 94563771711516) (lf 1515697) (lf 1515697)) (node (lf 112713566560397) (lf 8855419039062914973748) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833839) (lf 1053965465221333078) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 614411) (lf 94567060389932) (lf 1071957876316946452) (lf 614411)) (node (lf 11216124835161333678096) (lf 123151745351708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9002984002601856041108) (lf 8634103147273783115830) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 1130507969201946632) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1035947770123173978) (lf 7231979454286396899370) (lf 1237015)) (node (lf 12953526425) (lf 7822239236948668891180) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 1117021358502264890) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 1130512368456482842) (lf 3260681) (lf 3260681))) (node (node (lf 1835160) (lf 954846689523875864) (lf 1835160) (lf 1835160)) (node (lf 55531042086981) (lf 7822239241346715402292) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 1026940568519524424) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 134705074077790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 3539321) (lf 6272559594774731063308) (lf 1204363)) (node (lf 1053937981793255562) (lf 1008905279020367900) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731143) (lf 864791188308705334) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 9150593986731289870426) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253969) (lf 1116991672963498036) (lf 7305658333195195957270) (lf 253969)) (node (lf 12148170899) (lf 1008922871206674460) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1026926274868150330) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161176) (lf 1130493675819008012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 1144042957273284714) (lf 1071965575314260038) (lf 48929945346069)) (node (lf 532525) (lf 1144008871808286764) (lf 532525) (lf 532525)) (node (lf 140202833862875) (lf 9371864829330008408128) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 1130496976098770982) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 1008889885857742872) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1053941275965210676) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 1080990361923141704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 1130514570432561222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 954846692946640920) (lf 6272586616372495335436) (lf 4630683653)) (node (lf 1062946280693907596) (lf 1053942375476805660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15034073292) (lf 8486367065097252634678) (lf 15034073292) (lf 15034073292)) (node (lf 1974509) (lf 9150666047623862812768) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 128652189450298) (lf 8781623039076013375510) (lf 1812111379)) (node (lf 34638307581975) (lf 1026940568519524380) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 112155958018106) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089087) (lf 1130494775867523092) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 774702702684110872) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833775) (lf 1144008871808401452) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 8486529200181396406336) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 134702523826218) (lf 3227941) (lf 3227941))) (node (node (lf 15369412773) (lf 8855392002071987912728) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 98961818452020) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1035944469373567060) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 6493884492663606050824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 9328721948) (lf 7231799298206673846292) (lf 319495)) (node (lf 12819243183) (lf 139646432919580) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 8412670160794827784246) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 1103463281693196296) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 123154362794056) (lf 855785095410728998) (lf 46732801187861)) (node (lf 106115288719541) (lf 1080992560946429980) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 139646433148986) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 138001058545686) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 8043591147639215128600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1008922871206674504) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 1130512369932877872) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 8486529178191163850776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 8412670159695316156468) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726117) (lf 8634112170965712289876) (lf 15906726117) (lf 15906726117)) (node (lf 3359079) (lf 7305604282303086018568) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 7969849198544423469064) (lf 548883)) (node (lf 1400875) (lf 1053936877918584860) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 9150593965840568942644) (lf 15906480325) (lf 15906480325)) (node (lf 110621361574202983892762670) (lf 1053967664244621398) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1663115) (lf 1116987274648551468) (lf 8781532965983954173972) (lf 1663115)) (node (lf 16174686383) (lf 131948912115740) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 8855473083357955145782) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 1130512367248523272) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 1144034161180262490) (lf 972878686393663536) (lf 84023517438318590189256710)) (node (lf 9150449853405433594008) (lf 8633895976193365557292) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008927827197329612) (lf 918839882200711232) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195149) (lf 1130534358689366042) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1053925882802421784) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8633895980591412068404) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 1144034160575987784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 1130511271360757822) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3359103) (lf 7231790286609372577804) (lf 1597587)) (node (lf 26941055131661) (lf 1080962874132037660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 981884780365168694) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017710) (lf 8855473103149164445786) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044590002182) (lf 100064618528822) (lf 828759098526138390) (lf 81605370723245044590002182)) (node (lf 3557187621) (lf 1080980466318344220) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 1116998268757737530) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 1130500272888872972) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261056275853246472) (lf 83566776254488) (lf 7305793463174249873470) (lf 1261056275853246472)) (node (lf 368669) (lf 8855301941074556616748) (lf 368669) (lf 368669)) (node (lf 139653010940122) (lf 8634031095177303195712) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293463) (lf 138001058676774) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404677) (lf 1080947480969412632) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821732469624815622) (lf 864790089333997620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 1117021358502264904) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 1130534361642156102) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 1080947482513244184) (lf 7453250294686092181516) (lf 11074084997)) (node (lf 3288719403) (lf 105557411708956) (lf 3288719403) (lf 3288719403)) (node (lf 16107962572) (lf 918834384642572342) (lf 16107962572) (lf 16107962572)) (node (lf 974931) (lf 8855491123045232099428) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 139647305891898) (lf 999900282681540634) (lf 12013707411)) (node (lf 105015777091751) (lf 1035951066443415580) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048106303450790821912) (lf 116554004594746) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1720444884563509310) (lf 1103489670777962516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416393353) (lf 8043555118842196099096) (lf 12416393353) (lf 12416393353)) (node (lf 139650796011694) (lf 8634031084182186917932) (lf 139650796011694) (lf 139650796011694)) (node (lf 1843421) (lf 8634112159970596012096) (lf 1843421) (lf 1843421)) (node (lf 3260711) (lf 1130512369530224682) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 1008889885857857560) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1035926877187407924) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1144030862041071700) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3318163) (lf 7969624018563054534664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 123154362794012) (lf 6493992585651732906004) (lf 1368199)) (node (lf 16040452267) (lf 105558888153116) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 9150539923744552026166) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056371) (lf 1130488177992351752) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 1008922873824018516) (lf 972878685722574886) (lf 117108257235091)) (node (lf 12953526455) (lf 810742494819418156) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 1117012562409111610) (lf 122610379350219) (lf 122610379350219)) (node (lf 3285391) (lf 1130514567211335702) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 8633886957998994522136) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8855464070661142249516) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 1080980466318344264) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 1130525564072607792) (lf 3522871) (lf 3522871))) (node (node (lf 12416589991) (lf 8855473066865280729112) (lf 12416589991) (lf 12416589991)) (node (lf 8634058123378647646346) (lf 9150539922645040398388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177933) (lf 9150639019429028773972) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 828752500516749320) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 8191246156226359771144) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 819754091852234780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 9150611980239078457396) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 1053968763756265558) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 98959939239947) (lf 8781623037976501747732) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 112155958018076) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 9372026953419035902006) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 1130522262853320712) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615582834835) (lf 1117015861950873696) (lf 7969885249331675054128) (lf 100615582834835)) (node (lf 34638576115755) (lf 94563771826220) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 1008911876090298432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 134702523777060) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 864774697110732824) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 98960878813236) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007367) (lf 1080987063388209224) (lf 15504007367) (lf 15504007367)) (node (lf 3195211) (lf 1130525565012131902) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 3473791) (lf 8191020978444014092300) (lf 872488965)) (node (lf 26941055082509) (lf 864791188308672540) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1080963973643714614) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 9371999951612480929882) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695879) (lf 9328721978) (lf 909828289865531414) (lf 1695879)) (node (lf 1098979476296319140) (lf 123151745466396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 119852807815226) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056427) (lf 1103489670241091596) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507029) (lf 83568655302680) (lf 8191246189211708604484) (lf 119307280507029)) (node (lf 69823350956087) (lf 94563771940908) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1008911876090413120) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 1103490771497566246) (lf 3522841) (lf 3522841))) (node (node (lf 12148056227) (lf 918817892639277080) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 8412580087702768582708) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712081639) (lf 8855392030659290234956) (lf 16712081639) (lf 16712081639)) (node (lf 3490135) (lf 1103503968992739416) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 98959536390155) (lf 1071957875780075532) (lf 13221601413)) (node (lf 3154468903) (lf 5771837468) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1035927976699035702) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 9150639029324633423974) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 981890277923356679) (lf 828755800930730020) (lf 14161207443)) (node (lf 105015642742935) (lf 1144037459110920220) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 1080980466318344250) (lf 136904298930329) (lf 136904298930329)) (node (lf 140203773386943) (lf 1130522263658627092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 1053936877918928940) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 112155958018120) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 1130525563669954602) (lf 3195179) (lf 3195179))) (node (node (lf 10847144907794593103878) (lf 1116976278525362200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 7822338320538517733428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411765419) (lf 8634085149367948017748) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440993) (lf 7305577260705321746440) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 131950724382748) (lf 6494019607249497178132) (lf 79791760533807327459983364)) (node (lf 8781505959783715651750) (lf 1053947873035026460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785941) (lf 1035927976699150390) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 1130494775062216712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136316053) (lf 1117009265149542484) (lf 7305793449980110340134) (lf 117110136316053)) (node (lf 16711622839) (lf 8412526040109193527340) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1035953265466703930) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 1130534358420930582) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 7084369463003828371480) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150620983040286703660) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 123151745466440) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309887) (lf 138001461477438) (lf 3309887) (lf 3309887))) (node (node (lf 1515687) (lf 9372062965723380514840) (lf 1515687) (lf 1515687)) (node (lf 182524098199620) (lf 1026919677798563892) (lf 182524098199620) (lf 182524098199620)) (node (lf 15906480301) (lf 9372062998708729348180) (lf 15906480301) (lf 15906480301)) (node (lf 3162479) (lf 828755799051681800) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 882806691161735176) (lf 286725)) (node (lf 1515685) (lf 94562832187420) (lf 1515685) (lf 1515685)) (node (lf 15906480331) (lf 8265123228703135580212) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574823) (lf 1144034160575987798) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 106507) (lf 94567328596012) (lf 891813891221798932) (lf 106507)) (node (lf 11215908654132681342992) (lf 116553870278684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 8855446061760190873654) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 134702523547656) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 131950455947350) (lf 882806693443436586) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 819749694074175532) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 1080990361923141690) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 138001058578458) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 8855256894083166552088) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 819754092120686644) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 136347495612488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293509) (lf 138002266783818) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204359) (lf 3449251) (lf 5682263784414951669772) (lf 1204359)) (node (lf 8633859947400709554314) (lf 954862082686615580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 9150639001836842729524) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1144050653250650198) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 918828891447050372) (lf 1026919680415924276) (lf 7969732112650693017622) (lf 918828891447050372)) (node (lf 3959873587) (lf 1080976068271767580) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 105558888153146) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1103463281961631756) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 1144040758250029158) (lf 1071964475802632260) (lf 100065692762246)) (node (lf 483373) (lf 1053936877918699564) (lf 483373) (lf 483373)) (node (lf 105785658228184424664121374) (lf 7822338327135587500096) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178773) (lf 1103500666968145956) (lf 3178773) (lf 3178773))) (node (node (lf 12013887651) (lf 918817891968155672) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1008905279020417076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1117018059967332424) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 1130525565414785092) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 810731504870522904) (lf 828744804203675660) (lf 2483134469)) (node (lf 130304007577741) (lf 1008906378532012060) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174932173) (lf 864791189785149494) (lf 16174932173) (lf 16174932173)) (node (lf 1974511) (lf 9371972933313251541088) (lf 1974511) (lf 1974511))) (node (node (lf 3288473609) (lf 128649974464519) (lf 7969876227838769135638) (lf 3288473609)) (node (lf 1499191) (lf 136347495612444) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 131948912115770) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007261) (lf 1130525561656688652) (lf 2007261) (lf 2007261))) (node (node (lf 119307280507017) (lf 1116976278524887064) (lf 8781623065464292442182) (lf 119307280507017)) (node (lf 106115691372719) (lf 1053936877918814252) (lf 106115691372719) (lf 106115691372719)) (node (lf 23623114840) (lf 8412697187890150195264) (lf 23623114840) (lf 23623114840)) (node (lf 3293467) (lf 1130525563401519142) (lf 3293467) (lf 3293467))) (node (node (lf 11611185285) (lf 8412670144302153367576) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 9371810779537410097204) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 981901273039814740) (lf 2040037) (lf 2040037)) (node (lf 3359067) (lf 5460866824533992112136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 105557411463179) (lf 7969885229540465754124) (lf 1105927)) (node (lf 7449600047) (lf 128649974464540) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8855355989767643299894) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 9372063014101892137072) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 116557561364552) (lf 7969876235535350530084) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1053968763756265500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554264) (lf 128649974693946) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 9408965512754617893054) (lf 1130496975025029142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85231410240267290920763402) (lf 7527082313574408159256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1117004865827602504) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 1103489672657010736) (lf 3211569) (lf 3211569))) (node (node (lf 12282355879) (lf 8412724187497681911832) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 954862082821095476) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224435015574619766954) (lf 8855464092651374805076) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424613) (lf 7305586267904576503816) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 999900281473581064) (lf 286731)) (node (lf 1450121) (lf 1008900880973791260) (lf 1450121) (lf 1450121)) (node (lf 121509793849485) (lf 9371927873127721943092) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324303) (lf 1080987063388209238) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155211) (lf 1026915282100977708) (lf 7305793440084505690132) (lf 1155211)) (node (lf 11879702701) (lf 125351037042716) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 8855464076158700388406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1103489669972656136) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 1035947770391609434) (lf 7969885246033140170794) (lf 47830433718291)) (node (lf 16711688377) (lf 819749695953223724) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1144042956669141050) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1130514567479771162) (lf 3293449) (lf 3293449))) (node (node (lf 15033958552) (lf 83568655548440) (lf 15033958552) (lf 15033958552)) (node (lf 97926090784102505085681668) (lf 819754093999734836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 1035947767908483144) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 138003608961118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3187075) (lf 6493920523659648335884) (lf 1335435)) (node (lf 1417261) (lf 1026919677798285340) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 100060390441014) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 8634103167064992415834) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 954863182198259719) (lf 7969741119849947774998) (lf 647185)) (node (lf 12282388643) (lf 1026937269984591900) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1035933474257109050) (lf 66526426882133) (lf 66526426882133)) (node (lf 25233924214) (lf 1130494775330652172) (lf 25233924214) (lf 25233924214))) (node (node (lf 48929945346057) (lf 774702701744455704) (lf 972888582535184458) (lf 48929945346057)) (node (lf 532509) (lf 864785691287486508) (lf 532509) (lf 532509)) (node (lf 140202833862863) (lf 954868679890862144) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 1103478676869480486) (lf 3211543) (lf 3211543))) (node (node (lf 55528357404707) (lf 1026904284635660312) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 1080962874132086836) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1117019159478976584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 1103500669249847366) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 83571944112152) (lf 828753600296828940) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1080963973643681820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16107815116) (lf 8633941017687197483062) (lf 16107815116) (lf 16107815116)) (node (lf 16175177905) (lf 9372026976508780085344) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 136348502523962) (lf 828753601236353050) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1035947767908483100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 981896874993221690) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1103478675661520916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563877013) (lf 774702703623634968) (lf 14563877013) (lf 14563877013)) (node (lf 105565935550638) (lf 9150503889449974857772) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843423) (lf 8634103152771341254720) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 138001058709546) (lf 3162407) (lf 3162407))) (node (node (lf 15369281669) (lf 9150539907251877609496) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 981883680853655604) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 1053958868151484500) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 828739306377019400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 116557292929052) (lf 7969669061156398088212) (lf 581639)) (node (lf 16040468655) (lf 105557948629020) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8486457137089800208438) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1130484879457419272) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 136348770959432) (lf 882806693175001126) (lf 83418980732527781374738436)) (node (lf 12416639157) (lf 1117021358502264860) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1026940568519524410) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 1130511268676403222) (lf 3227907) (lf 3227907))) (node (node (lf 10403070090) (lf 8264952076524132401176) (lf 10403070090) (lf 10403070090)) (node (lf 13624713411) (lf 9150593961442522431532) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1026937269984591944) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 1130514568956166192) (lf 3359031) (lf 3359031))) (node (node (lf 11879637157) (lf 8634103130781108699160) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 8486457135990288580660) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726093) (lf 8855473099850629562452) (lf 15906726093) (lf 15906726093)) (node (lf 3408231) (lf 7969687068957837836296) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 7305793433487435923464) (lf 548899)) (node (lf 58827831877675) (lf 1080958476085461020) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 9371954894725486215220) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090855) (lf 1080989262411497558) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155085) (lf 1144008872681259052) (lf 7969885233938512265236) (lf 1155085)) (node (lf 12953460909) (lf 136347495497756) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 9371981917422762115126) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 1103492968507588616) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 1144034161448697946) (lf 1071957878195994672) (lf 84023517546404981246148614)) (node (lf 4228341811) (lf 864785690750566444) (lf 4228341811) (lf 4228341811)) (node (lf 1826911) (lf 954868679756546112) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1130494776941264932) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1080947480969297944) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8855256909476329340980) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1026943867054456904) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 1130512370872401982) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7305577262904345001996) (lf 1597603)) (node (lf 3020251173) (lf 1116991671687872540) (lf 3020251173) (lf 3020251173)) (node (lf 1958095) (lf 1026920777309962294) (lf 1958095) (lf 1958095)) (node (lf 8855513644349823500462) (lf 9371981937213971415130) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433739) (lf 1053942377423388726) (lf 7969786155846221561878) (lf 1433739)) (node (lf 3557072917) (lf 1117009263874179100) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 112155286896698) (lf 53332287348761) (lf 53332287348761)) (node (lf 16711884985) (lf 134702523580428) (lf 16711884985) (lf 16711884985))) (node (node (lf 10268893333) (lf 864774695634042904) (lf 7969885257028256448574) (lf 10268893333)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 8855392024062220468288) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 1130507971215212582) (lf 3326231) (lf 3326231))) (node (node (lf 10773132750418740527108) (lf 1116976278525247512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 7527136372163099492404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1144042956669141064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 1103500669518282826) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 828759097855049740) (lf 13221568645)) (node (lf 3288719399) (lf 4832313372) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 954863182198407222) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 9371999957110039068772) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 918839886428602432) (lf 8781623041275036631066) (lf 14161191059)) (node (lf 105015777091735) (lf 1053965465221333020) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1008922871206674490) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884026638398) (lf 1103490770289606676) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14563877001) (lf 8264916047727113371672) (lf 14563877001) (lf 14563877001)) (node (lf 1581121) (lf 9150539918246993887276) (lf 1581121) (lf 1581121)) (node (lf 1843417) (lf 9371999937318829768768) (lf 1843417) (lf 1843417)) (node (lf 3309863) (lf 1130514568553513002) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 1026904284635775000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 1080962874132201524) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407546245323) (lf 8265123246295321624660) (lf 131407546245323) (lf 131407546245323)) (node (lf 3342687) (lf 5534689829625983565832) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 123154631229468) (lf 7305649324896429572116) (lf 1630343)) (node (lf 12819226791) (lf 1008911876090232860) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 9371900852629469298742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 1103472077786349576) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1008922874092453972) (lf 999900283486847014) (lf 117110136283283)) (node (lf 106115288719513) (lf 7084360466799689891884) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 1144034160575987770) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 1103500666028621846) (lf 3293443) (lf 3293443))) (node (node (lf 1946378261) (lf 8855247886883911794712) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1117009263874179144) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 1103512762401538096) (lf 3211583) (lf 3211583))) (node (node (lf 11879637129) (lf 9371981900930087698456) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 9371900851529957670964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 9371999948313946046548) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 828753600028393480) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7969903241739952013320) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 98959939239964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 9371972909123995729972) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735783) (lf 1080990361923141718) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000834017446539126980612) (lf 98965375107124) (lf 828747003898052630) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 1008918473160097820) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 9372062982216054931510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 1103503963624030216) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 1117015862219309152) (lf 8781623053369664536624) (lf 819738705199775878)) (node (lf 34638576050203) (lf 981879282807029804) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1026926274868215872) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 138001058660388) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 8043645190834743672856) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 918833285130829876) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 1117015860944044104) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 1130534361105285182) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8781316788803793485836) (lf 1409359877)) (node (lf 97318390292645) (lf 100060390408220) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1116992771199549494) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 9372026973210245202010) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 119855827861562) (lf 972878684648833046) (lf 1695919)) (node (lf 1098979476296319124) (lf 125351037157404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332425) (lf 123151745351738) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 1103490769752735756) (lf 2056411) (lf 2056411))) (node (node (lf 10268893321) (lf 1026904284635299864) (lf 8191327254005001420868) (lf 10268893321)) (node (lf 69823216705591) (lf 981879282807144492) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818520) (lf 1026926274868330560) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162395) (lf 1130512369261789222) (lf 3162395) (lf 3162395))) (node (node (lf 15369281699) (lf 8855355973274968883224) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 8486367063997741006900) (lf 126457663250566) (lf 126457663250566)) (node (lf 1974503) (lf 9150539935839179931724) (lf 1974503) (lf 1974503)) (node (lf 3539287) (lf 1130525566756962392) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074183301) (lf 100064618266652) (lf 7231979437793722482700) (lf 11074183301)) (node (lf 4228243499) (lf 119852807700508) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 1080963973643829302) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 9150666050922397696102) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 981890281211904064) (lf 7305676355290286866468) (lf 12013756563)) (node (lf 135802505322663) (lf 1035953265466703900) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 1144030862041055290) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148555360443678942) (lf 1130525562193559572) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 32437673631771) (lf 9371720692151699734552) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575601) (lf 1116987273641639980) (lf 12953575601) (lf 12953575601)) (node (lf 6778806339) (lf 981896874993221704) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 1130534359763107882) (lf 3244331) (lf 3244331))) (node (node (lf 10847144912192639614982) (lf 1143997876692238360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 918833285802065972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 8855446078252865290324) (lf 129207851638955) (lf 129207851638955)) (node (lf 3490145) (lf 7969660047360073564168) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523932) (lf 7231889370199221420052) (lf 9740205138888510980100)) (node (lf 1450033) (lf 1080969471201902620) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1053942375477067830) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 1103475376321282056) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 123154362794070) (lf 7969876236634862157862) (lf 117110136283269)) (node (lf 136901614297241) (lf 8486313016404165951532) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675210) (lf 1080989262411497530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 1130493676758532122) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 7822239225953552613400) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 9371981911925203976236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 125351037157448) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 134703329247300) (lf 3350935) (lf 3350935))) (node (node (lf 1368201) (lf 810742494416699420) (lf 1368201) (lf 1368201)) (node (lf 1495237412451287052) (lf 1035926877187522612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855504637150434525356) (lf 1026940568519524438) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244399) (lf 828759097586614280) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 891813890416492552) (lf 548869)) (node (lf 1351817) (lf 918828887084204060) (lf 1351817) (lf 1351817)) (node (lf 13758980237) (lf 8412697181293080428596) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 1026943867054456918) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 864785695783780396) (lf 972878684514615316) (lf 221195)) (node (lf 11216124835161333678124) (lf 5771952156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002018649834406084) (lf 9371954895824997842998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 138001058430984) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 131950724382806) (lf 972878685991010346) (lf 954862087049461892)) (node (lf 16711622837) (lf 7084369473998944649260) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 1117019159478976570) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 1130507970409906202) (lf 3211529) (lf 3211529))) (node (node (lf 15101075609) (lf 864774695634288664) (lf 15101075609) (lf 15101075609)) (node (lf 55531042054213) (lf 819754093060210740) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 139646433149000) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 134704671424600) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 3473785) (lf 6051198665889813790732) (lf 1335431)) (node (lf 1053937981860438154) (lf 98961818288156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731147) (lf 9371999930721760002100) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 8412724223781565628506) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112161729912970) (lf 1053941278180196404) (lf 828753600967917590) (lf 112161729912970)) (node (lf 12282405043) (lf 116554004594716) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 981890277923356730) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723958) (lf 1130484879725854732) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1253401) (lf 1144040757645852683) (lf 972886383511928902) (lf 1253401)) (node (lf 483357) (lf 1080958476085575724) (lf 483357) (lf 483357)) (node (lf 105785658223678075989245982) (lf 8412634137495366893632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 1130525563267301412) (lf 3195157) (lf 3195157))) (node (node (lf 15235113123) (lf 954846689523990552) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 1026919677798334516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143526599) (lf 1144039658134208584) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 1103512763743715396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 864774700399067160) (lf 7305586270103599759372) (lf 4630618117)) (node (lf 792728653582860428) (lf 1026920777309929500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079631) (lf 8043645207327418089526) (lf 16175079631) (lf 16175079631)) (node (lf 16175194289) (lf 8855473106447699329120) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 128651921014842) (lf 8781532967083465801750) (lf 1204243)) (node (lf 34638307680279) (lf 139646433148956) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 136347495497786) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 1130534357749841932) (lf 1941725) (lf 1941725))) (node (node (lf 119309428007063) (lf 1143997876691763224) (lf 119309428007063) (lf 119309428007063)) (node (lf 140200686117047) (lf 1080958476085690412) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321437) (lf 9371927879724791709760) (lf 15101321437) (lf 15101321437)) (node (lf 3178789) (lf 1130534359494672422) (lf 3178789) (lf 3178789))) (node (node (lf 15369347237) (lf 8486457120597125791768) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 918833285130944564) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040049) (lf 1008922871206690900) (lf 2040049) (lf 2040049)) (node (lf 3391835) (lf 6051162634893771505672) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 105562444922908) (lf 8191246158425383026700) (lf 73735)) (node (lf 11879702699) (lf 131948912001052) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 9371864823832450269238) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 1103458883646619656) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 9060401224) (lf 828755801064947750) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1080990361923141660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 131948912230458) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1130500273559961622) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 7822230218754297856024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 9150566939844758159404) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 116554004594760) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 1130511270421233712) (lf 3244337) (lf 3244337))) (node (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 129207314784459) (lf 8043735278220454035508) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444022773874507946) (lf 9150611997831264501844) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457381) (lf 7969669054559328321544) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 1071957875511640072) (lf 548875)) (node (lf 1515657) (lf 1026915279751708700) (lf 1515657) (lf 1515657)) (node (lf 130305886871693) (lf 8412724202890844700724) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 1117015860944044118) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 1035922481624170540) (lf 7453367392674450538516) (lf 1269899)) (node (lf 132503030849709) (lf 126450682888220) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 9150611981338590085174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 1130511267736879112) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447000599) (lf 1053962166686400519) (lf 882806693846089776) (lf 47832447000599)) (node (lf 136902151184537) (lf 8043600165833586163756) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 1144046255204073530) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1130522264061280282) (lf 3326217) (lf 3326217))) (node (node (lf 1835200) (lf 1026904284635545624) (lf 1835200) (lf 1835200)) (node (lf 97926681115943859833552900) (lf 8412535051706494795828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029808136231) (lf 1053962166686400584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 134706147819630) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 3219847) (lf 828743704692031500) (lf 1597579)) (node (lf 26941055131685) (lf 1035926877187244060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 954863182198292534) (lf 1695947) (lf 1695947)) (node (lf 140203773452463) (lf 9371972930014716657754) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385055) (lf 954863185621057590) (lf 6494019608349008805910) (lf 385055)) (node (lf 12282388627) (lf 1035944469373550620) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1053947873035026490) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161176) (lf 1130496974353940492) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 810731499300290584) (lf 999917876880851032) (lf 48929945329673)) (node (lf 434221) (lf 8412580083304722071596) (lf 434221) (lf 434221)) (node (lf 140202699612367) (lf 8412670166292385923136) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 1130500274633703462) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 1035911484024619032) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 1116991671687921716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 1144040757645852744) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 1103503967784779846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 1008889888475185176) (lf 7305658327697637818380) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1116992771199516700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429406412) (lf 8855301946572114755638) (lf 131956429406412) (lf 131956429406412)) (node (lf 1974449) (lf 9372063005305799114848) (lf 1974449) (lf 1974449))) (node (node (lf 10134659219) (lf 136348770959418) (lf 7305703371390492999706) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1080983764853276700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1053954470104891450) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563640414) (lf 1130500273425743892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 119307280490633) (lf 119307280490633)) (node (lf 139650863194294) (lf 954857684774584364) (lf 139650863194294) (lf 139650863194294)) (node (lf 15101305049) (lf 8855464081656258527296) (lf 15101305049) (lf 15101305049)) (node (lf 3211559) (lf 1130507971483648042) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 9371900836136794882072) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 1008905279020531764) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 1080980466318360660) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211615) (lf 7231754255613330292744) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122439) (lf 9060401180) (lf 7231817312605183361044) (lf 1122439)) (node (lf 11745452199) (lf 918839882200645660) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 8634031089679745056822) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1103464381204840456) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840614172431630340) (lf 116557292945492) (lf 891813892429758502) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 1144042956669141020) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 1035947767908483130) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 1103490770423824406) (lf 3252619) (lf 3252619))) (node (node (lf 14631002250) (lf 8412526029114077249560) (lf 14631002250) (lf 14631002250)) (node (lf 14161584323) (lf 8486529189186280128556) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1035944469373550664) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 1103500667773452336) (lf 3408183) (lf 3408183))) (node (node (lf 12416508069) (lf 8855464059666025971736) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 8634031088580233429044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 9371981933915436531796) (lf 15906726061) (lf 15906726061)) (node (lf 3424615) (lf 6272631650169745866760) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 8191237149027105013768) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1116987273641295900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 8486529193584326639668) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 1117018059967332438) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217805837) (lf 819754097288069172) (lf 8191246162823429537812) (lf 42334217805837)) (node (lf 16174686381) (lf 139646433034268) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 8855491097756464660534) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1130514566271811592) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 1026943869403299936) (lf 7305793455477668479024) (lf 84023517546408279848181766)) (node (lf 4228341787) (lf 94562832302124) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034775) (lf 105558888218688) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 1130496975964553252) (lf 3293453) (lf 3293453))) (node (node (lf 2885984291) (lf 864774696171208728) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9371765743541136310324) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 1035951066443415624) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490121) (lf 1130514569895690302) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1144013269854748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1035927976698921014) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762365821102) (lf 8855491117547673960538) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695883) (lf 105562444922938) (lf 882806692101259286) (lf 1695883)) (node (lf 1387137825643986964) (lf 1144030862041055260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 116553870278714) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521802424) (lf 138001058463756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84122774184073) (lf 83567715778584) (lf 8191327250706466537534) (lf 84122774184073)) (node (lf 35738356244535) (lf 918828887084433452) (lf 35738356244535) (lf 35738356244535)) (node (lf 139653010940110) (lf 9371900858127027437632) (lf 139653010940110) (lf 139653010940110)) (node (lf 3424537) (lf 1103489671985922086) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 1143997876692123672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263053914246) (lf 7822284277342989189172) (lf 113263053914246) (lf 113263053914246)) (node (lf 16711999717) (lf 1144046255204073544) (lf 16711999717) (lf 16711999717)) (node (lf 3408215) (lf 1130525565817438282) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 94567328481308) (lf 7305703363693911605260) (lf 10000375941)) (node (lf 4228259887) (lf 112155286781980) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 100061330079798) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 9372026978707803340900) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 954868683179196480) (lf 828753601907441700) (lf 10403111059)) (node (lf 101717107859607) (lf 1080987063388209180) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 1035944469373550650) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388959) (lf 1130512368053829652) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139161) (lf 8412490000317058220056) (lf 14564139161) (lf 14564139161)) (node (lf 4362592305) (lf 1026915279752052780) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 9372062987713613070400) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 1103500667370799146) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 1053925882802651160) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1116991671688036404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 8855419056655101018196) (lf 131407546245291) (lf 131407546245291)) (node (lf 3375457) (lf 828743704423596040) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852209157) (lf 126450682527755) (lf 828753600833699860) (lf 40133852209157)) (node (lf 16040452263) (lf 1026926274868150300) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 981884780365398070) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 1130493675550572552) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 1080980467862077524) (lf 1071957877524906022) (lf 99516071190661)) (node (lf 136902151184567) (lf 810742495758942252) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 1035951066443415610) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 1130522263792844822) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 9150395792063801491480) (lf 1946378253) (lf 1946378253)) (node (lf 15235342531) (lf 9371972904725949218860) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542276) (lf 1144030862041055304) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244351) (lf 1130534360165761072) (lf 3244351) (lf 3244351))) (node (node (lf 1450151) (lf 9150638986443679940632) (lf 1450151) (lf 1450151)) (node (lf 1679437) (lf 981883680853770292) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 9150666041026793046100) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 7969741112153366380552) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 8191327221019652587528) (lf 1335429)) (node (lf 129204361732267) (lf 864790088797028380) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854107422429315212) (lf 8855473082258443518004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 1144040757645852758) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552835717) (lf 954862086109429812) (lf 6272631657866327261206) (lf 112711552835717)) (node (lf 1466419) (lf 1026932871938015260) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 105557948629050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1130525561388253192) (lf 16712130743) (lf 16712130743))) (node (node (lf 83573018345606) (lf 1053968763756265479) (lf 891817192172601406) (lf 83573018345606)) (node (lf 32439015923739) (lf 1008900880973905964) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 1035933474257174592) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1103489671851704356) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 8412580072309605793816) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276964839618) (lf 954862082686664756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 1144037459110920264) (lf 16040911047) (lf 16040911047)) (node (lf 3260747) (lf 1103490773510832196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 9060401163) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 97318390292621) (lf 918834384642424860) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 864791188845625398) (lf 16040714439) (lf 16040714439)) (node (lf 24696987758) (lf 9372063002007264231514) (lf 24696987758) (lf 24696987758))) (node (node (lf 113261375733894) (lf 119856096297018) (lf 999900282413105174) (lf 113261375733894)) (node (lf 9002839869819446395028) (lf 126450683002908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 125351037042746) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 1130512367516958732) (lf 2056429) (lf 2056429))) (node (node (lf 12416393367) (lf 1035911484024258584) (lf 8781623064364780814404) (lf 12416393367)) (node (lf 96111964126363120197550110) (lf 1008900880974020652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818520) (lf 1035933474257289280) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195163) (lf 1130514568285077542) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 954846689658306584) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 8633941016587685855284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040039) (lf 8855464088253328293964) (lf 2040039) (lf 2040039)) (node (lf 3178841) (lf 1103512765085892696) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 3892543499) (lf 7969876222341210996748) (lf 13221666949)) (node (lf 7449468971) (lf 123151745237020) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1116992771199664182) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 9372063008604333998182) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1026926277485690944) (lf 972878685588357156) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1053967664244621340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671256) (lf 119852807929914) (lf 123159866671256) (lf 123159866671256)) (node (lf 1148555360443678910) (lf 1130534358286712852) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50029725442067) (lf 810731499703140376) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526449) (lf 1144008871808516140) (lf 12953526449) (lf 12953526449)) (node (lf 7181492323) (lf 1026932871938015304) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 134702523875376) (lf 3260715) (lf 3260715))) (node (node (lf 10847144912193109417990) (lf 8265123213309972791320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 8412634130898297126964) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234498250) (lf 9150593983432754987092) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3514795) (lf 8191020976244990836744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 810742500255236140) (lf 7231916391796985692180) (lf 9740205143286557491204)) (node (lf 35737416605713) (lf 1116998268757737500) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 1080963973643943990) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007269) (lf 1130496974085505032) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 123154631229526) (lf 7969885243834116915238) (lf 810731505810817156)) (node (lf 12953526453) (lf 8855247897879028072492) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1117018059967332410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 1130494776270176282) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 8412535036313332006936) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 9371999926323713490988) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 126450683002952) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 134703463465030) (lf 3547567) (lf 3547567))) (node (node (lf 12416589989) (lf 819749693805658140) (lf 12416589989) (lf 12416589989)) (node (lf 182524098150412) (lf 1080962874132316212) (lf 182524098150412) (lf 182524098150412)) (node (lf 1957999) (lf 1035947767908483158) (lf 1957999) (lf 1957999)) (node (lf 3260783) (lf 7231916385199915925512) (lf 3260783) (lf 3260783)))))))
set_option maxRecDepth 524288 in
private def p34175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4400875296cf044403c872b105a1c125a8c82f0e4d1b5635c86f9069e2d4435c86bd0daa2da437c835104ea0d3c90d92371eba19cc33383351df60b9491582fb05f21a445b389530da2455c8a94b0387ee0f5a36ac6d50df30d6c7c846d58d720d3c5a892371eba488435c835104ea0d3c35d8b7f1656486c36a86f90ce6199c77d82e524560bec17682f908b62e0c581895d0d16454c151915b103e48e641a8812a46f1aec90fc091243d48d60279233827a020a918c40707e148ae9158fc1818e03347e05221a44248be7e1922d8d7a1ae48b85221a44213a490b8f12a45701a435c834f06a20b14128827502323d1c399819924530764913c6f70ea9488628e86bd1f72024c9108f5d16360c640b78f12a44b20dc3fac8310fe9488e3aa80b30dee1c82900c6bd2401488635d921f84e2089a90ed1711f85486e90b8f1302f63bec7c892198d720b541ad834ea42f1af4909c08f02dd48460cc81d8a403035c0b851f1850a47b6059876323bb20b438c51cf80ae02828acc6bd0d7610a42128b819f6646dc7dc4b738d7202e41a946d58b8a1b52406c48302091bf637e880c8dab1b5435c8b83066a170c2dc8b8116f61a3c381d1cf0da11b5636a84a70d720cd45b087030d124562381c6d5094e1aac40f8703066a2d8435c8b7322b316e45be4b738fd61ae45a586bb16fe157c2c883ad16bd2d863438b730da11b562e28b610daa170c5c046d58d7a2d845b386b917060cd431f88070e0620cc36a851d16b93f065b88f1296ef072c8da4b718d7a2dbe047817096c30cd45b04b6b887a14e25b0c6b90f7a2d2c35c8fc1096e2d7a3dec68722b11be635c833516ee1be45ba86870da220cc381881f0f792d4616a8f908f7b1ae45bb86fb8d0e1ab237cc6fb0f7a3f0c2a592010df11ef635e8b610d722dbc5bb46f98df61ae45bb833516221a4c3de8b7516a2205437c88370da11bee35e8b610d722ddc5b585191f861bec05e853496df14745ab4b518d720d3c5908b11054a2ddc34986bd16c21aec5b886670cbe16fc5b7855f0cb611641868b5109aa1ada3decb110d722ddc19a869322b11dce30e86de8edb13248e646fb8df60d4c3b686fb06a61b641a68b11066a2dac28a868123ba2d5c34c91f116ea1ef48f692128e031c043b951f196d612cc8f851dd8ca61a0437d83530db20d345b58b5723ba47b48f8921316e947b625384b30d6e2dd28eecb570df60d345b591ed096612d48ee8b74a3db1bec1a691f1061a2dd23b6cb5116d62d5c2548b6b16a21b6c8f88b750d362c8437d8b11054a0cd428a8b570d32115c5a091ed240a2dbc29e87d70e061db44099211242b075c16651ed8a2a1ed23dec30f23da255c3b991d70e021ef2909c5bf16de2d5c34d8b110a2a2d048f483ad09b2255c08784a30f6b1ed438187d70a7947c637d91f116d5484624e865b0752155c2da520f864e283a906c47324171ec435786ff8dfe20a28ffd1f716e72dcc41951f196221a3428a91cc8df70cd45b585150df62dd48ff834716ee1a1c90388330e06207c8f852098d121aaa903c6870da51dae418876aa4071a0c9014b738e06207c35746fba402129c5ab83350a2a47fc1a38b770a6e14cc348843908821af436988390df61ee43f78b410d3e0bdc1a38b7716e616fc5b74b738d220eb490284a30caa042c2c885950c0a181c0eb8b7316e20b942f486770bbd481634a83ad0939480e15382bca40347f48ffcb2f06422c828fec69f0cfa0bdc35b51f3a3e614fa8fdc6870d5d47e629f84570fb61eb423951f78d261b4a8fac8350ed947ce3d588310fb147c635784c9168147be28586c8a3db0c0c1878afb12ae0a848f5c10f059d47a633e830d0d6d205e40b865a8f5b20943d651e78d721a6c36f47398dfe1ce28f2c7a90f8b20d43e251e3893a47863d491df906a1ed28eec30f12ad476e33d91d9806200cc2b951d78d3212d48eac10f093d474e1388222a3a31b3c8e7c63f106620d440351cd8d56472e29e91c9904620943ed51c78956471622b8470a387007401983a0a38302440d08271044946fe21e8530a37b14340c551bb8a1e062a8dcc2b901a603fa8bec37322f946de049843706e60fd28dac68305fe0aea8d9c0cf01fd46c614491af8e9a46b64168762a3571ae436443b780ea0eda8d4c06f0292020a8d3c78f0b472004398459b8772166c2d1867aa34b02dc05d8036a34701d421b83b6a3431a6c299519f8d6a46760ab84e4a33704f40c45199888202fa235c0d508d5465e21985308a8314642a05195827a062a8c9c06f23230554041518f819e04028c6c5fb0d91462e33e869b0d6d46262a69187886611428c2c6b90d7634328c1c0f1037e00da8c0c69b0d4217228bfc26d0c7145f6049843707d945ee2a986c8a2f33a5c2748e9ea2db024c1b6916ca2ef10c48bac07506d60ee28b9c43108a145c62a684330a6945be0378082a2db100421783eca2d710c41db516984e6089a8b3c1a304454596356857922c720843f1c8310fc5458633886630bf6457e28786c8a2bb0f44278515b8ab6196a8acc6ad0da2455e40f9155906a20ca8a9c68b09761aba8a8c68d0d5d453e8a78321065a299a8a7ca7d064e32c28a6c46308ca00da8a5c1a304de07aa8a4c51708b613b28a3c4b1228d34ee69d84b3096e346a69dcd17099234ea8a3c3ad0791) (ReplayFast.packedGroup 6 0x1e260448ead1d523b1494086f282bb038491886d5015209640ae82411e563d4c73f842b018a4a147578789078a3d64948c141251f15540c552878e3220b43885285a50a057407082411cfe3d4c046928707863d4420a805b01494a16054815d01c2090473f80c50daa3d4c2158f2b24620964921808d250e0f141e18f591ea2105494280bd251b155422542418d76024413882270482490a0aec0710d76057404882710456007c919415d81c248c4333866f0b6a480436a80a904b21afc8d28f2b1e023d4c215815d040e092478b819503b61d34373876315d23abc945c0c304760a22574c08d009e02820aec2590d7e1af435d86b9040e092478b819503b61d44377871d25160574572860315d105760ae816101660a0c5b1528b8d761ae468486031a05341635e8e331a0a058457347898076493403e81db0e0a0054373878907611cc62178730a513109c2158faaa49b1d343aa86e70dee1c143c8924ca50f0384120808d24621b5405482591e563d4c73f842b018a4a1405e87311eaa0da41d887890f221b9c37b87050eaa01f400281daa50b480478091a500e21ae41a980bf058a10cc0ef8f5b25031d440bf927f8dde49ee38e80b28483023435d86b904e2089c1a9824105aa084293ac0b30e321c7437386ef0e0a1e34926d24d00f9496640e878ca46301ac0368f3ca337076c447c19304551d4e90c8f8c8de706640ed40a981c21b548cd888f0de601c491a8f2f250e3d240cc92011e0601c4054808d04c601ac35e86b9243245c41088f7300b21d4c375874f24fe076c16285870b1e0d4c7b580bd07791d4e046927b0eb61e6c93a87311eda1734274821907b608b41fb80a48e63023435e86bb24611bce44780ab23361b540708f2f04c601ac77392871e92066490b92591e06076406687530de61cc408881271ec20d6c0c4527d86d2126c1da488fa33602340708f2f0daa4a149438f49251202e405e927d111e4a0293ec19924f6098c03586bd0d764804781928b03b6161c2c78f6b236e49f47b680b30b9a1c6c375879b112a3dcc27483dd06c60ee2945d2011e0649ec131806b0ea21bbc38e80b302fe22547b9528981c23cbc36a919b250e3d240cc808d250a49ec131806b0d7a1aec35c86730cde199c1a8835305e60b145b982e503b202fc90087511e061bbc38e80b302fe3dcc21e84390b6a3dac7b6858f0b9a340c0b18e30a50f023435d86b90ce6199c138822704820d441a9822b05e6007c01382e524660842942c6bb010e02247818f4916e209c4941c03104554a0693d826300d602cc38e86ef0ea2496493fc06b0d76076490881931e9209c411552598d720b1492c527d8d7a1ae49008f0302fe14e47b9519ba3361ae492cc34f06b63d828cdc0e10daa3cbc92192371e920664131806b058a07643a886ef0e3a1d3c375879b1d66021493d86730cce496405980c11d06466c10782e4a4f71af435d8427085649e67b691b71ed5466e9008f0300e2490c91b8f491d66021435e86b922e23dcc21680b301823a0c09e927523360d1405f802b023d46a602891a8a4eb10b421784311eda3dac2e6836909d20f7292cc6bd0d72223c9008f0302fe45c47b95201811e480244ac6bd0d7214e2447d21724b1038635c827501c20d4c16d86bd0d7245c490b925a81c31b5493a80e1248648dc13a80730d72486c1a8835305b607a47b08eb706aa08cc0048421017e1aec35c88951122181c4474009811208cc0618008a4ef46dc7d8527581c2490c91b924ea4e7031c0668b711e0149c678591b71e1949be03c8003022149b604c828524d71c4c934c82f0ec9499e0499265885e02fa92ed25d0165498e40e872ea4c31cbc92fc81d0e39497638f85a3022103860f880e08ed31bdc3b4525ba4ae3c440c18ee0a4af05ec0bf8ef8a49b001c1d8400984b21af435d828523e21d8c004806900da1b9c7728ef10eb246dc10c85cd1de5469604380891e01038613a808d249601cc36a86bf0d7219cc3388249249a0d441a9835505a60b6c05f9217239e038492b8f4d1dd63d84782825f02f6021c210808d0ce219bc03491f1018a3a1c027842f086202948d2841506f94966781817b1dcd495e7b092571e39473e04691cea4af08bc7a652558f360f62395c82d0e55477603c80b323ba1c12928c49b0231493e0fd8f4ca49b09d435c81e306a5492e35d81a30455491e35c835905a60d3a37cc2c506aa492a36ac6d524763dda36ac6f90daa1afc13e824904e2486c7c84fc184aa01ac35c80b323e21c741aa86ef069e1d4416281d88df31be40939247242e3c4c92882c5249a3a8c03386d504863ddc1208f5d04a6493c373872b0e9a48447a382db1df63f04929c17b0221493e37c812724a2491c36a82431eee493475180c500ce09047ae8253045a1ae433986670e0a1d8c03c924f050a00f41aa8edf06a2052c13a82e48df31be40c452518d721be41a7524f80ce049c09a8079007a3b7a926c2031f21492e14291af03b14926416874ca48f1b5491d9242a48b20bc39f52438d7e1aec920c24b049e024413881a1045548fe21c8538a47b20b43c4523b8d7248ae135922986ba0d4236ac6d51f214886914872096e719cc333807100e60b945b946d58daa486e35c915b86b60d4236ac0b5246e3d7436a826b1eee08bc79482331d8e455e02c80a09707)) (q (ReplayFast.packedGroup 6 0x1bcc3aa86f70f220ec41e183c11ce2464477b4eb78d761af48db83551e9a3e04782842b02f600243988eb69d572da41438f849c731ae4138915a9c5b15540c84e018d7a1aec04991b707e2101c75f4287850e2da635c835b069e2d9617c8188921f0814124428782ba3bac143817b242e3c12143c0e102ba090413880b50d72199c33982e5069e0d5414386d5084e022c05486bd0d763d342e680091d6e485c78291711f1a13a448780c51d0e013c8c98f89092a3802487c1991f8208b411791571e391ff61178eaa850f03841438f328c1300f403c458d82f6485c77f42878daa0384054815d050e3cac2e686bf0d760d6c10282491e2a08bc592832116610a1e13882418d7219cc333921b05ca0d4a0aec0e104820572141cf3f0b1e3eaa0aec15d24021b54054825901c21af435d91a505060a1c18f858d1e7e024c3e786090c021cc4217916d1d5a0fc479c8233008e0fdc144926b01391c4e41787128dcf47b4144460981c202a43e786d50c121b9a3e7c0c30dd71cc475646e78daa038435d86bd236e3cf421592310152096437582890ec61b9c7168b650e62490a375c22f1e2a081479946098d761ae4302873124863ab41198b7e8b1b1b54070920102ba0a1c18f8283234a02a435e86bb0b1a46dc3fe822f1e4608147c2458d8daa163c0cc806b0152096435c8fab0f9e182410c87590eb61b9c37587630e9e4844162834f06aa0a14061858c8c131b542c780a90d7a1ae430486070e62490c75f8b691656030c0b18fc08f9f1b542c780a9046616363988ebe8b130b14908431f8d7a1aec77f8f0d0b1e46dc7854287a40205742c380e10daa0a1c77f858f1e1601c448742878daa0a0c0ae80a901c20cd418f9201234a17343e78f4516f23cf42c492310b9a109c12c86bf0d761ae42c68231063238b45928d0d0dce09240e186050ec62eac19482868b1b1afc35e86bb0b1a06ac117824916c91f3e213858700e209640bf84e90f9e3cf4487c43107791f3e35e86bb1b1e243c1b483ad07ba1e6c375871b0f9e02cc29180c50a76465473d4e2d8e321d6410c821b032e058c78a80b3040e031473d431f8daa0a0c90091a502ba02a4118831e8b1b1af435d86b91c76181471b85c70b8638e47168579240e162e8aa87e0863f162c2c6819900d6173412c86bf0d7a1aec35c82190eb21d6c37386eb0ec61d3c90882c5069e0d54143860516fe38ec8c28249038e13ac18f81ab1caa49562bc92398cb648e43f05235863233c2141d201234a057436a80a904b2038435e86bb0d723cac780806b0b1e3d4c8db8b79246a3d547ad842702fe13a405987190e361c7437386eb0dde1d8c39f879b0ea20a0c92a81d9058a0d3c1aa828b0c0a180471d5255845a1aec35e858f1ea646dc7aa84270d72004400a819502ce0f741eb8f170c0e025c48a91571d5d0a0e035842704b202cc38d86eb0f361c6437387631f820a2400a860107b9057690086d50152096407086bd0d7605748db8b79050609047958f5b1e023d54216808b246a01ac5bc8f5b0d7205fc92a80b323e21c741aa86ef069e1d4416281dea46b01c406280c31cfe48d4757525596f23d6c274817f011601ac1169255016603140618e7f15d23aba92ac22d011601ac35c871b0e3a1bac377873f0f361d440ef81db058a004400a835302ce0f5c05a83f7012e029c75742418d76024413882270482490c682c07124690a0e0ae8b7924021b54054825901c20a0c3fe85cd24aa3bfc6828f44a4ab022403581990de6486610c874f236320bc3ad4d058daa0384054815d05061ff42e684270426022412c86bf0d7a1aec0bf84e9121e2d941248205040e3414059871d0dde3ccc3a886f29a0b031474347fd81122de435d86bd236e48040388f0d1e7e3edc0bf8199085a3f0406280c31d2e48d47604789809e020a141c08916f21aec35e91b724020964116822f04661ff414187891e1a3cfc7db817f00d61bcc2169222923f497c3a847898d7a1aec21385cd123e1e2403591b1121d1e2621385cd123e02243c4808d1a0a1bbc3a886f31e4f455c78a4d05811a1c74059817f22ae3bf248fc0891d8a3c9c7a2808d00b201ac05286f307ee10543a78fa50dd60d9c92a47fd96f2480412c8d05084e173430787fd0dde1d4448f8f45125301ac379491f8d7a1aec49485bd123e486471849298d7a1aec4948e3724331bcc8d8c4e91dfd3416119822f045a1aec35e91b71d823c8c5bec05916b12de621e889496b30234050415d815205741188b5902ba0224070923124021b54054825916f23bfc0cc86f30e9e1bac3ad82190b9a1cc47864b7b8c0638d25bcc6bf02ba084c5bc824916b2022407092310cce19bc2da86d501520964398928916f62df479f81990de61d3c375875b0432085c68286bd0d72180c71a820702c63a5c0628fc096fb1aec2e683191a052dee35f82130492096435d863d040e2dec2e68d030c1e1fec373876306420a1a5bdcf3f1d2e1bcc06291b096f32d640ae80e10cce19bc2da92010daa1af435d8b6316462de42e687311e1a05845084b5981521b5435e86b916f62d64216842b22e23ec25bdc071018a030c734813d0106007408f4b59a486057407086670cde16d405486d5243248c490082590d7a1ae4333865f22e21e241198b6316fa2d0c94886b716f62d6428e84b71f79) (ReplayFast.packedGroup 6 0x49d2960d1b71f6d4a269448fb308463ee295fc71901654af63988f96a5774a7c12b8f4ea4e31af435d8425085249c295cc6bd0d7610942148f97236e3e5295bc297044d4ad695a826304ca3cd295acf4704c23e7293bd2771f6d4ace3278450a5630c5c67a52af8d7a1ae47a78f550d9a13a471a52ad8b1e1bca94cc58f25314aae2e68cf0a447488c0ed52358b9a48d2954c14b0201231e35c86bb118d4a9e2e68f4e902b20c440a865aa52f082c7c647178e2e1d52771c81d1dc5351e35e86b9252e0cdc19d8cf4988f1af435c8c471a8e0cf465352a180ce4a82952c31d067d4a8e2c687668103019c04052a1807e01e261ccf5d18723ca294fc25d04a63d8a2d8c5b10c754a762e68fb6a53709947ae529987860ec2937c5a10c752d9e033926f0fa61d540ec8011000a2d9a937c0670e1a1ccc9375159885a456248fc91f03bd4a5e35e86b919060ce4619529590021de2949cf6305963b9a3b0c721042e1f4c3b05291819e4a1a942d2851e2530e60d08c38a50f01c408f5285863a3d72939c2671e551e4e3be8792a4a3023435d823f044d492e13688c68e8b1f4c3a25243a50e02ca90cc71b0165481e7a4831d1ec546b60488ab098731aec048823d0451309e2c6871497df116c28b84ee96ff145c7224b318112085a558c6bb15611c5e3e98716962748ec7814ab1834609bc1154973956225cc5f780e714612ac658980e501d22ac2589c9c901d62502495cef90d9a3bea487c14b06c1231e3248636918b17fc2da48b588b2131c90646ff8dfe1ec23e3c8310f8d208e41288228f571c840594759a4023c12171c8310f5505be46282e302de1d62448cf7b041e3a2a0b7c89102dd1d6658986bb1e0e24ac3ac8355240e490c8c24759918a2c4c783892b118e0b8c78182570d7e243c1b088b51e02469461c82491dfe080c0cc8e73043203143ac91ad050922d61718b131e0e24ac487836105fe22d435c86bb04e63c4c5bf8b310646309a598c6bd0d722cc2487c6bb121d24ae45a82e31e062c4c7838257118a19cc33382c503ca3bfc17082f3125609cc7898f030d7a1ae435d8357166235525bfcf130d7a1ae48c28b318d9a45c4788492b80d63c048d281992432484245acb1305c6231449588b51dfd24ae78388910d721aec9258c3912562c945bf8339166247b6179836092571afc4954c399e0e1afc463892b849207bc782490fa40e32ba463c6b90d76494459248b5918a0b8c4488b1303ae47b41b082f3061622d2448c6bf0d760244046824b112122d65898f070d7a1ae435d88c7116a326405f843522e23c4c3668f10918f231c1718b131e0e231435c86bf0d760cf41658b7f1256243a463c2e316263c1c46286bf0d762c944638c390596243e770811d006208ac48751ed96263c1c35d91ed230a32bc19d8c3916ca3c128f6cb131e0e19cc333920716ca0b82755c421017d2c4e1718b131f823c0a5b9c08d001246447558b731dd93b8e3a881d8962746443398667240247b490d82e51dc63d82464c3591e090b8e462923b119219cc33382e31e0e2c4c14a9207041649ca940c20b05c12c4e1718f07119219cc33386b90d762dfc19c833d16622c4c179927383ee0b82928cb7f067a2c4a903c6b90d76481c19b833d1aa9481e35c86bb19320ce462642e38416480446486730cce1ae435d82e3240e0a545bf92511625481e339866705c6232435c86bb240e31346aa9251867a3dea903c6730cce0b8c46486b90d763dec19c83371931232633986670d7646145928295195e48ec928920104160b8c46448c5918a0c94903925184163c12921c33b187107b60f682e0a40f1aec465816f8d7a05ba462d2171189232661c833b1ef523167828f03064a1aec465822d118a3bf4117823b1e023aa4114801f0141231619292431e06494435d88cb045a07bc1018e73018a481c77f80bd1e0e3c0c12b86bb119223148c286b91e0209ec0cc8765843a1d743ad881d105e1d443b292110de60cec2c3925f851618f431852518d760c94465822d044e3c0411782051df9490e8c8921724363c12918c6910a361b4a903c1a1045147b635c8353232309e48bcc26b001120ce41a8833240d1c9e393882f0e0d456e78085cd1e19455e8bc8e729f8309f40048f8184f23c5a78ec59f0c753c5e21a8ef78d721aec71c4eed886a02fa775c4410a693b8e13e800904f21ae435d835303d219143194ebf80d23d6c7a992730306494275bc6b905aa0d4a755c279243538e631d85bd0c6d2da613e80088ffb20b43ac46098c121ff475747cf8d7a1aec7aa91b71ea51c2604882710d76089c115822d03263f0237bc1990b1e0782377c06b2422077c2c78f528dd720743a84609847608cc78b458d903a1c22143c06b0c1105762e68f3e815301a405992610231002607086d50d7a1aec35c80a904b2057414386f71e7e3b8c3e78093236e01a479e842b001238e479580890b1a0d3c162921b017a0fd40198b711dfe05ec06680b30e3a1bbc3978119093614e47a2458d8dee03841438f3f0daa02a40ae835b00131aec35e91b71e7a10ac77186b90ce6199c172834f04820d54138858d1e56002437546f782ba1b54054825901c21af435d86b90ce6199c0358b6916e60b941a78241016a02f41388eab236e0fd4010803306c60db45b88eb71de23bb4772842b0b1e))) (q (q (ReplayFast.packedGroup 6 0x3cac7a782630eca4b3c93f872e8ecb008c7ae8f2b04c60a0c04986bd0d7602f41fa836d25f51cbe39786b906a60b1475f8ee51d6e3d321a1c2830126008c8ac817f010e019c35e86bb068602f412883f506da1d948d6826925aa3d447a4804107860314969476585060d0c05e82510eca099c67c929b8e624c0a67cc0230cce1aec35e8283236e19bc2da809307ea0db41f8915902fe021c03386b901661c6441687051f521b3418b8d0d1a121804687844919f233ae28b8cea9f53019c7d992c51f511d9601187651eb90d0e141802322b205fc04380670d7a4b3c1a191ad25aa4a6c059916d258e3d42967c0930d76030496d822b004e49921a1c023066a4ad435d86bd0506024c8ac817f010e019c0598719105a1c441a18765230b08ac01a8ee3885e0fd2469c03b01391d9636680230cce1aec35e8283236e19bc2da86b925aa3cac2c783171a110d0e04980870d7a1aec7ae8227045608b401a81a107e63ca41fb8407007e0274763428389d20a0c98984e90eca3d54141825100463ee48ac817f010e019c18e86cd068609a47b680c501661c7c40087790eef0d5c1a04343804613a47dc86cd0eca3d5418e828304a202e40bf8f3f03320d0c16292f28687019c1a18ee30eed1d961418251016a008c2748fb922b205fc043806704e22ac41338f971e7e3db436680c501661c7c40087790eca0d0c1a082cb06aa3bcc7c288d1827e06223b2c28309d209c418b8f968507008c2748fb922b205fc04380670eca3d5412f828311a23e5c46980b30e361c7438f882f103a20043ad87510ef24c4498748d3818a4bda468cf550d720c7436688d311a202fa141c02309d23ee43b28f5504be45640bf808700ce10c48c280b3018a3db491d8f97063a1b341415185804613a47dc87651eaa097c35c871d103a1d448c28f9706a60b1497e93111e7d461638f88010ef210c47d580bb1f72097c0bf831d0d9a0d0c96782c523090a0e0fb8fb90cde199c35c82828ecb008c2748fb922b205fc04393150eca4c3298ac0c501823db49288ec0a62746447cb42838b6a0a0c6845311a4760382987c25f0d723cfc9878f9706a60b1497e530f9e7e066412f817f010e0c74366821706560d02986c0670d760244558822b1e7e009c01a819304c6488c2c383b905054bf60339210a5e70b2c77991859f0a3c8e09f81228ecb02ec05b802309d23ee48ac817f010e019c35c86bb156208ac79f8031032606841318f23016600fc38c871d105a2074382875100f2076409382c5023a0d4c77982cb1f2d008e04380670d7a1aec01192fd0eca024c8db843b25d60fd47d88f5b06da3e9402083c30e623b1406092f304a209b413b8f731e8a08cc0cc821700fa3c5e2c6875c8ecb4bf4011808700ce1ae435d8fb7086a3c5c128826d04ee09e41398f731e8a3e6c7ad80c5033205f498683d30eca4612986c43500ce1ae435d930ba60a488a984c6310c7a08c437351af851646bc908530786b23e32980d23b1ee54bf604386bd0d721aec0bf84e91e2e02d405e825104da09dc13c827325fa3d3c96b8f971ec60fc420083f5018a0d8c98093058b0e4bfe3228630a5fb3c5c139827704da094405e80b509d205fc01180870d7a1aec97f91b707e21cc420083f506c64bec981864500ce1ae435d86310b0e4c0479e92fd1ed54c06033842924fe4c02981c0c501823aca980c0670f1a1d441d883c30de63ce297dc4e902fe021c03392db0f9e3d44060803b08524bea97fc27304ee09b412880bd00ce3d547b68f3f018a191497ec1990d721aec318858703b6488c3a8851f103a343c3ae8777042e0a041a052fb87864b4a97cc3c324e94bc635e86bb25e14bde91d8f6ca5e3024c1fa802925e14bd635d80910456009c97352f1812602fa973c091017d4b0e03d921b824e047a011d2c3004602e413c92f11f35008e0118f9b24363e32011c6bb063a4bc47ad8027004608aa961c16102c6021c03392c325ce0944136827904e64af47a792b91ec6030401d823324860262973d2e725e710ec77b52e7a58613a47cb827924363e12961c4e90d7a1aec18e92e7004e008c01480b9017608ac96152f1863a3d6c977c09104e63bb2910d22101654b9e274831d25ce4b54048827325d63eac976c431017d4bae04886bb04e608ac01a86bd08760fd2974c58724454b9e18e84e902c2058c04380670d7a1aec214843525ca3d5496d809307e2030401d80bf07ee026c1289242a5cb10d4971c6b90d7609cc71c52e18b4a0ef22d8c6b90d7618dc2d886491ed54b7e35e86b91e9e3b947ad8f5d09361b3470252dd8e623b12967cfb91f6e1b3496752bd9f363ae427492bca5b73d6c75784e90e623d5296ccefb1f3a033418e816aa53b1b3494e47238e4602ca10dc31d0b9a086a779cef909d23bca942d29b25092e0635e86bb17014b5e35e86bb1f2a3e6c8db84e91f2d4b563e784e91eb54a167a7825f1f3924ae8d286bd0d724a1467a816b019a24aa942d285063a3b947ad86cd0936149a969c0b30e3220b4382807ca5a30fdc1f8421b8666086a967c6bd0d7233d467584e909363bca966c16f22b63c4a965cec11d8e13a4964c5cd07b94a6e12e929aa58f1c64416870500ce4b1602083c300f94b0e1fa8f54a48f491c7c645b18d721aec2d843d584ba0c74009801502d60f5410e527580ce) (ReplayFast.packedGroup 6 0x4478e491f82fa05fc7cd43d5a4760f52486c91f0165223e12d921087ab0f5401186bd0d76223c7b086d5121a3e5403a91b71f2e2d8c05f8267246a3d3a5b1c6bd0d7602449538910921b1b5479a86bd0cde199c35c86bb0752163c2da890b121a38c46778e35017e180c1338e331e9e0a3c10a8b62911f0f5479a80230d7a19bc33386b90d7610c421a8f950b6a1b542c78e311c6a180c3278e3287ab008c35e86b907aa108429c84210d7a1aec44791591f8610ac21392c12531223e2108f6087ab48b401186bd0d72223c7b083d51e8a3d1c3668cf51226245405f831d24e50f560be808700ce223c7b092b501661c7c40087d100461af435c86bb258a0ea48db83d517020c74678929d19e92e0603a92cf02fa008c36685250a764aca1eac17d010e019c059871b105e1e6c3ad873f00461af461c8b81063a06641ea83d7117e05a410b83f7012e08b40538ec6a58b4ad401186bd0cde199c35c85b525324b142c7890b19de38d418e92d18d9a4b3e94b8f5aa58b1c6c417875b0e7e05f401180872589223e21a92b5111e10c4930488f82fa021c03380b30e3e20043e880230d7a19bc33386b9075216d44478f451e8e4b1e36685271c6a0eb46c9488f82fa021c03380b30e3a20743a880bd016e008c35e86b90d764b1c2c78cef1c6a0c7419e86cd1eb6223c0f052c782fa021c03380b30e3620bc3ad873f00464b1661c831d257b066495bcf1d02d14ac63c5929b905e1e6a1f8c09307e14a6635e86b91f623ecc3668cf512260c747a9929784ce4b9a93fc06701661c64416870500fa001491152758d9a4ac2293c6cd0a4d498605e80b700461af433786670d721aec7d88fb30b6a1b3467a8e3b1c6a0c743008f53256e38f292bcf2b04363ab2928ceb904363d3a925c17d0046021c009836902d60c741a1524781664984089519b8d721aec1288e38a30b1af435d917981260fd27cec07304d202fa7c8cf5d04363b1a7b0c6b90d76492a7a1c6b90d763c5279cc06725d105960be808702c93c7619982169e2b09dc9374023a45a008a5b5c6bd0d722dac79e4ecb836a0ca4142480d81221c6c41786e90e3220b43a38705010e019c35d8227045608b400f80310326068478a803f002e01e40da807d0196049c15883c507863b2c7a1880d1e71230603388c09df710cc2a4853498731c7440e87510e3220b43828f5d01222ac47a38335256a019c35d8c3904ce0654950822b03b2049c0138031058a0b2c08e8efa9d7f0b2c5b34eb79d6e4b947a94eb788460d0a67cc25704c23cba3bcc6b90d7609cc78e475380ce1aec79e8f53012209cc8cd4343a5ca3d52141c6bd0d72110429c4165819a057e16580a880471af435d80230506057c8db8fb102ca1de43bb8f9b06861d4c92b43439f860d0c12f842b010e019c0cc88c18b1e488a3bbc779010e05f418e87768ef3030496e47779f86097c35d86bd236e3ec4215809300ce02cc38c882d0e221ddc7b98731085e343476247778d761af48db87771f863ec4215825f00ce02cc38c882d0e0a1c7440e878d0ea207dc7e1825f1f6210ac033866f0cce3d142da81990b1e078446083b1058a0b2c0038ef900f6049c091416580460a0c7e186bb0d7a057c8db8fb10856024c0438f5b15623d14131858f19f205947cd817d0ef133e61418f5b02be031496782671ee51de63bb86bb0d7a46dc93a8fb08eef1aec35e91b71f620f0c8b68fa482bf0a0c0af80c5252e3dca1e7c58f1a05086e133925082bf0a0c7db815f04363e6a1a1cf45248e038210dc0230506002435c826b260e0d420b2c0670d721aec0488ab104e248dc7a2822b06a60d44116826303260b141aa81d90e9a20b43b182852601057e01182831f86109c043806702fa0994059871b105e1cfc3ad815f235a3d6c2e6831d04360874008816482bf008c1418fc3084e021c0be806704ca02cc38d882f0eb63d140af8f5b0b9a0c740cc821c82bf0a0c7a280231f86109c043817d00ce0994059871f10021de40af8f73068618f41e780bd089a0fdc18b8777084e02cc38d882f0f36180c30283d9002a488a1e7c09100ce1aec11592f5032610c4911858f1f610d0e13280b30e3220b43b183570515057e048871b105e1ba438c882d0e220a0c04380670d76099c928822704563b1411681930076234c04c83cf02be005a141c02305060d0c67c8ebf1d6e030498892bc9d6f0d0c011828319f23afc36a825f012645640bf808700ce1af435d80b30e3220b43888f6101c23d8c75b92bc9a1b08cc6864f61850633e413487649d7f0c743b2826904263afc36687310d721afc1258b2b03e207ec3048f609d7f07ec7c84eb7846610bc686d2d111a533e61a18283004633e46868eb701824af4135929a9d6f008c141834319f2343404986bd0d7602f41fa836d06c609448ac817f010e019c059871d103a1e348bc80230daa019c96b8f3525323e4a686c6bd0d7646dc1098335063a09ec333866f0b6a1ae435d872f0d9a342468686010526343a67cc2830ecb10bc978472f84163e421a1c02306861cbc8d693111e9d1cbe01183430daa0a0c049915902fe021c35e86bb0e5e1d9405e825104e2099c1fa92d71e6a3d8c1b6858f018a4be47c947658e5e0a0c35e86bb0126461236ac6d51f391cbe1a186bb0d7a0a0c8db802322b205fc04380671eba)) (q (ReplayFast.packedGroup 6 0x31c35e88bd0d7233d403392110de601e41628e33024e047496c427b8dde247c043806706864ad413280230d7a1aec13d8f95253a3cd47a78075236e3e5c1de809101661c6c417879b0d76161c9118193002a08a41eb822d07ee1b9c31e844c84f71bbc48f808700ce0d0c95a80b30e421f4c401871f10021f44011827b1e8e3cf45b5807508623b9c7a2427b8dde247c043806706864ad40598719105a1d8c13280230d7a1ae435d827b0122203444a80b9017a161c5818b7b1c6638ec30086e7045a0ee401a82289c671af435d86070c0a4b4c6784b7b8e3e20043e88719105a1d8c35e86730cce1ae435d922d1f621b3471d85250c0214ec14583551a8e0ba4170813f03212c0e1de8fb284f71bbc1a1816900461af435c827b1eba3d4c9598075245a4b147e14895812202cc38c882d0ec61aec4869223058a064c6a38229045a0a12406c09104ca1aec58146ef923e021c0338343256a02cc38e881d0ea21c6c417875b0e7e1c64416870504ca0ea4377880d063a3cd495686d4901b199c33785b50046021c35e86b90d7633c467a88bf02d633bc00880cb0c0e085c76f8fa9045a08cc02f80a11d8d1bbe33383430cde0ea42da92b5123e0994011808700ce1af435c86bb0dde3cd47a786d50122163c71892231c6a064c3018753845208b437346ef80460d0c333866f075216d448f808700ce4ad4059871f10021f4435e86b90dde3d1c7958753112a4b1c7a24753817a10bc40683691e7d1bbe01183430cce19bc1d485b5123e021c03392b501661c7440e87510e3220b43b182650d761d4c377809116f618f4373828b045a351c11482c5032607625bdc6670cde0ea42da80230d7a1ae435d8e330b1e2dec2d84e3380460ea4043806701661c6c417879b0e3220b438286bd1f5245b47dc83691d9d1bbe1d486bd0d723d74377858f19de0cf471a47538686199c33783a90b6a247c0438067256a02cc38d882f0f36099435d80b7017a10cc2178753160708ac71982268ea73d743bb858f255d0d0e48f8169010e1ae435d843506864a7c3a98f3503323ce497f4753810e019c059871b105e1d6c39f843504ca008c35e86b9063a33d445f816b0022085c1168233045e3ab403380b30e3a20743a88719105a1d8c35c86bb24223ce419d925e8687247c1a184350ea63e543bc8f4e8ea7247c1a1843504ca021c033825701661c7440e87510ea61f3c7958645010e019c059871b105e1e6c21a80230d721aec3188f39089a00545814343868605a494f82650046021c03386bd01661c6c417873f0eb63bec79a831d117e05ac0088217045a08cc1178ead9e4e3ab277dc71d103a1d4421a80670d721aec488d3050de50d0e1328023010e019c35e843525ca466c7a7817d0166244438d83c3105e3d4439f879b0c8a45b492583431d9f0f5c1fb844c9c67064c11692c084cb05a413280091f0209960b4808700ce3d8c0be8ecf1eee0994059871f0e4220043e987d1100638cc7b5843100ea3d8c7bb826502fa008c44a8f731dcf1b34292853b22e618f43088587077938ce0b48f6302fa021c0338ecf1eee0994059871b105e1e6c01186bd0d723b9c8d68f491c660f541e287771df63dc2773d22d1c793b3e35c86bb086a3c540b484351ec605f4011808700ce33e479780b30e3620bc39f875b1d9e3dac3bc8f49240e4af2767c1691ec605f4011808725ca3d249038e3302d60f141e180c7019603347b88f671d9e3b9c09d805f0906040296ac31d059630ca93cc6bd0d7649e2969c33905154b06043806701661c7440e8751004647c40ec82c51a8d4aae2c892a7902a1fb23a9c6b90d7609cc3bc863b0b0e1d4a5bdcb7b1c6138f61d486670cde16d435e86b91ec63cbc7bb8f731c6f1b342c78e349c67021c0338169253e02cc38d882f0e7e1c6441687050426008c35e9207117a05ac0638003019a01ec90d8ee69223021c03380b30e3a20743a8871b105e1cfc38c882d0ec61c1401186b90d763cac7a7927f00fa161c00180050c6205ac0ec863d066e0a2a2d8c6bd0d721aec71e8e370c0e38ca1eacf63250a3dda0b4c0230d7a1ae435d827d07aa01cc8d6826902d2108495385b125561b5405f89150c1a2442955d159004648b47e152a7884209a41d487651ec24a220b4c1692476247e916891e82d348ec0b483d504d246b4039827d00464acc2d892ab254e4b0496952ab8daa1d9495580bea5831af496052d38d7a1ae47ae8f4f258b1b3448a80bea56710cc21a88c718724a749428fc2a53b10c47ca52858d7a1ae418e86cd19e930e621a84311f65231e2188f5282d348ec1ea8269235a008c043806702d2231c94280b30e3620bc3cd92b3253a021c03383d5235a09a40b488c7250a02cc03980230d7a30e4960c31d117e02fa0b4c3d5235a021c0338169086a4a1405992c108663e6a960c71b105e1e6c21a83d5235a10cc3bb416987aa09a48d68023010e019c21a928501661c6c417879b02d24ace7a786d50eca48d47cb4169810e019c059871b105e1d6c39f802318720c740b44c3980461af435c927518714aae5b18f96a54f46b401186bd0d7214e47e1c6bd0d763ec47ad8fc3236e0c749558fb6a53b1c6c417879b07aa46b435e86b924e714e43bbc023010e3f0c7ad87771f6e48d61b492c89e3b48d47cb4b81a45a3d6a0b4c16902d6) (q (ReplayFast.packedGroup 6 0xf0c062807d0e0a20b43a68910807314843908521256a028436a921700263c4c3798f031e1a3c2c77f808b084e00e45bc802280730314048801302de019c35d80b30e321c74416881d0e0a1d8c3a880391dc20b2c48681d90c02064c3a94039818a024400986bb007200c406782291d9208b41438285024e04bc1aa8e2d1e1d00e603a80910026019c39792a100f23bf401c8041034200dc1b58f088e5f01d490d46d58a421b54390d1ad242e1bca36ac52101424ad490b83a92512004c35e86b91e263c3477f86d522e2008a36ac58f0116004c78180c500ce488c0ca8efd040a3c12290c4351e86028421a8521242e1b522d8cef10b623b5a36accf900261af435c8f0d1dfe14e40098f0b0ef23c040cc808b1e06031403386b90d76008c78892711e724c22290d2170a4116c6165812916cd148621a80131e1a3d0c05080131e061af435c853900263bfc77b82731e020664211808b04ae031403386b90d76008c985421ba53e4aec7a440a1802605bc35e86bb02ba086c78386d5011e05c401980a10b9a3b8c7cb40a1843602841338f4e8437057410d8721235a09a429085b08e43086c00986bd0d761c843978093236e0fd4785803302e11cbe390815d0436485c0098f0b0de601d494b472184361af435c85390cce057433783a90b6a4ad410d801300ce1af435c86bb00461c841e5809307ea00cc1b1836d16e23c247898f11063e0f0c21586cd0762249c3c6881d0e3a02cc06087311d511c860ae821b242e199c33783a90b6a004c35c8f131dfe3c4437986cd0b1e02441338925017d148635e85208de7004c966421b83ee086a306c089015116c6009816f1e261d948ad421b802610cc05e80b702de1af435d821b187216c40b880310456231c2e6876508623eaa2d8c4311e15086e05e87650026008c0ae92b5242e108405e80b7002605bc35d8f131dfe3c348ad808b043608ac754819301822302290c08f02e20f5601280be82d348f4382415d886a3d82050c0130d7a1aec7838f4f011e4a0c0b840238302061477c92011e21004e009802301422dcc98140a1a476008e00980c5004602840ae8169245a0f547b9416983ee057401180130182028435e86bb02d23ae436a87311e3905a635e802302ba0c7445f88bd014205a405f828d05222c741958ca682d31ae435e8cf50d7633c43378667086216d467786070e5d05760118013018a028435e86b902ba4c0c9168f631eee3d240468f7315621b3471e89131ed610c41de86bd0d72004c062815d1ec602847bb922d1ee61b340119303011a3d245588e3d1ed610c42de8451089a364c2aa84151ee20f1c7b3415d8026030492881f70026030492b922d01423e4401186bd0ce6199c35c815d02d24a6403a92cf0d9a245405f829125020a0a0b4c6bd0cde199c35c83a90b1e16d448592d11c69057601180a10d7a19bc33386b90d7610c42da92610b1e38c471a86030c9e16c2050c4351ec2004c0629303011a1af401180a11ec60c7445e80bf04ee3cbc0ae828318660d84390929282bb10d47b08013018a02847b1831d00461af4981808d117a02fc13b86f2802705a40ae8013001109ee03391ae8027004c0ae86bb0d72108413c8e3882bb004c01186bd0d721aec0ae827b22b2148418e8cf119ea183490e4521802609ec8ac922d1f3509ee13d801308421af435c8521257214e47cd45218d7a1ae48b885210d7a008c0ae831d117a05a47a286f318660a0c16583611df21c8618581228de719cc33382e105e62d92290c15d063a008c35e86b919ea004c2908cde868708cc58e42839a8e311a0aec01302ba4564917842b084e48b435e86bb24ed099617c82e082bb004c0ae82650f9e10941418f5a84cb10a45c0415d88424bac3bc8eb681434b8c7a4401382d2004c050800882b718f421a863681433e04009c26502d2008c04380670d7a1aec48f815d235a4aec059871b105e1cfc3ad879b0686056c00980a10daa3e548db8f9716c6173496483db002a0fdc10c822d0466029c75c40a1a5664aec48f80870d7a1aec18e8cf1117e05ac00880cb042e08b4119822f1c02028494285cd1f862de47d5401382b60d0c48f808700ce09940b4815d235a4aec059871b105e1e6c38c882d0e22008c35e86bb00261b5491a8f9701261cc42178d0d1d71004e0ad8343123e021c033826502d205748d692bb01661c6c417879b0eb61cfc01186bd0d720c7445f816b002600440658217045a08cc11786f301424a1493940a19dbe3b1c794805d01411bce35e8023063a22fc35c8cf5010e10cc217877725961b340508edf00ba3ca20adc15d235a008c7a6815b25663d4c377c07325c1056e377815d235a3d3c1a1891f010e019c1328169257602cc38f88010fa21c6c417873f00e6008c0ad86bd0d721bcc8b88f2312551bce8d686bd0d720b5c29c92de8ddf05748d68f4f06863d7448f808700ce09940b492bb01661c6c417879b00461af435c843324ea1dda1a1c15d04f709dc35c86bb086a49ba0aec91f04ca008c04380670d7a1aec1a192b501661c6438d871d105a20bc40e87050ec61cfc3ad879b0ea21bbc13d815d1f2a3cd436a91b71f2e1bcc964858706ce45dc7c9415d8046084c95992b5123e021c35e86bb063a33c40b58011042e08cc700872102ba3d1a390c91f010e008c18e816b0006) (ReplayFast.packedGroup 6 0x1cf61b991a28e5f01548c9472180e6452a38fc0131d3d1c760098e9a8e37004c74b471980263a4a384c0131d1d1be60098e828de7004c73846d5802639b2360c2791dd9197e2fb86c8823b01c409f811c8b6315bc01b4589819e04860388120850f03141434521883245ea28fc6c90bee0bfc0ea412380e2048a1fac5fb04910f4e934875a879f01c409e811d003a01c491943cd8a9a465a1dfc04f22dd0ee6012803307710d8e2aa84508687152c0c5431f80ea0efa141c6b509c509fe2a585368483152c0c642178bde092a104c6170dc5076e3e9877a82e31d143aa415d8efa1e8a0add23b0045047e416873c8047485c01140e1806600741d2403980263a1a011c013004600e473981f91e0900e6011801302b6008c0fe8171063a057401191ad0026038401c811f03de3a1a08fc0131d061af435f8e770492047a01cc0130072455a070c0130d7a1ae4751917101c105c601191ad249d057601181f5002607cc743415b9d1607e47bd4153812245a2011c0231e0a004c1078e72815f01548b740238046004c44840238d7a1ae48b88022810710f42da40238026020c01180af0026054c74f820f1f19054e339866709d2057414188d105d103860098e7f22ae4a1474f4023815e0d84011820f04820bcc070813f00ea048a08fc22f163902ce03581da81430c9452940839d2e083c7c240238d76008c04882730456009c7764023815e33e40be808700463cfc7aa806b03320c7404180131d2e013c8b781531f09020e7aa8f6d0d7a1ae435f824b1d8208cc0618b1d042e2cac3ad882f0e3602cc28f91711f6d008e05786bd0d7245c408f83cf02e2008c037804f0106013c1e7831d0d7a1ae48b88cf902fa021c35f84e91e8a01ac050882f0e361d3c3ba815b0166082413f8f8d06c64842104c06f0d7a1ae48b8817d254a48cc104415b809e464c35e86b922e23ef4360865f0d7619c41e983cd199e10548d48fa5091a3b742378cd88143021c39f875b063e0282011c6bd0d7245c40578cf902fa021c0098e7b02b6455c74f806b03320574011813f105e1d3c3ba83430b120a0a1a1c071063a05f4043801306aa4a94162811d018e05ac3a188010ebe085c11782051ced05c618e80af19f205f404386bd0d7e1aec125834302e208cc0618b1d11062c9427483d31e8a02cc0cc87608687004c35e9157068639a21e7c31d0d7a1ae48b880130d7e3a0c7b9806f09d205740a9820304923c6458e82370f123aca08fc6bd0d7245c467c817d002639fc7a48f2b1eb601bc035842509d205740a98789002639fc0a9806f0d7a1ae48b88f5b010e3abc06180b30e3e20043e8818b0a7615542918f59092a124c7728f53023e00cc8b5436386762cac1018248863f08b4574408382ba054c04141718d7e092c35e8eb31d8a13a458e860904060576339866705c20d8414140e180261af435c8e7b1ce23a8c8ab8e9f059605c2057c013015e038435d809104ce08ac01392ed01c21aec04882670456009c0ae820d048209ee21980be8483199c33785b500261af435c8e7b1d463a4c8ab8e371d3d086e921809c841313a477982cb1e8905c63668c8282b719cc33382e900261af473d8e711d16455c96a40e181c205740ad92cc82df0a4405f415b841a004c35e866f0cce1aec73d8e8b1d2e3a8c18e85cd19e2455c5bc85b5079e3a4a011c75b0e7e13a40098e8b063a008c95b40e1802639fc1048f4c815f083474540a1842e008e008819902d63cfc2748f448027008c91d80a10026038401140a1a42e008c00986b904ea0d4c16d91ad0436496c01c86f28027008c35e86bb0026024c050920102e200cc1fa80bd048102860b780138026028401183630011004e050821b015602bc011801300ce1ae435d8eff1e06056c048923704e208ac116835106a6064c37c415b8026086c05580af00461ae435d86f31e0209e41a8835306aa0b140ad827a8437008c10d831f0b62038629080e0863f086c04986bd0d761b540b8803307ea02f418f46d5843605be050802300263bfc781825502de002210dd217043516c691d80228437008c10d86b904ea0d4c16980131e09086e10d9217018a008c0098b128437008c10d82510b62480412045b180461ae4128835100263bfc12a88c91e050d8e011920104f2090210dc0230436464418fd2010482008a10dc0a100263c0c7868eff043610949168f108437004c786808b0046019c35c80b30e121c743798f01103a09e43a8858906a5028601180130ce6199c35c826b06a20d4c1ac875905c900e62208f428047004c01192171e0d008e05080130d7a1ae401c831f00e646b410d852100461aec35e91b70126004c1b18f0b02e200cc77143638b62485c00980670d7a1ae47818ee1234a3c4c062842b01661c7440e878d085e46141b1836d1e120f0c1d7849b0a723c422d8c01300ce480478191a51e26031421580b30e3220b4382842f230a00cc1b68f0900820f0c961452188763d0a18fc6bd0072004c35c831f004748fc011431f814233e435d86bd007246dc04983cb00260c7c93c8f0b1e7a0314900817101a216c218fc0a10072485c67c816f0796004c0338f131e063bfc18f842b018a10bc8c2836d1e120f0c93f924d001a076a0b7c6bb0d7a46dc00980670d7210ec975918500660db45b88f091e063c2c77f8f010082))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec41e4c3786460c9c51747ad895248c423987ad10711ece34e8f030d3a1ecc07d8cd68f6719b43d9830705791ece7828ce308ae1a7c61b869b1a121a1407184730f520b8c8aa91df0fb21ecc24f91f7021e0cec4c88cad030e14fc67b47b399c61a6c684866b0a2a147428d8cef19ee141c68684fe8e771ecc39d81309e0b298c7828d070cda0cb41998cad16460c0c7834f059e0a335c2618cc09e0f070c15d4f059e06298c336832d195a3c044c884cf19813c0e5d4833114c53c0607d830105793bfe28686c8821314342434103821200740814efd8c061b42754c7c71d513bee23084869df317a43644ef7861e1ada779c373063d3bc62bb83a78f861fda1cfc39f00420e9a773c30705853b9633b85849dc71aec3644ee18a3214fa76fc50908c2122276ec6a90b913b5e17187e30aee19542384ecf8cfe1b22764c46109193b1e0e882c09d8b0c041614eb98a161a1c2b283e709fa3ae42ef4ec183960b0a75cc5ff0a2a1b3a75bc3970b093ace34186c89d5f15942ef4ead8a160f9c27e4ea98fb214f2751c54523921aba74fc8290d5d3a6e2f786c89d2f20843574e938ad2159c01b4e8f88c213f2461c621017d21de43b832711853a2e04580891cfd3a1e41187f69d070a541b04e7f8ab6174a278c45909e139ee13883528f2301ac3c89259244e49ec00680b29cef023405f4e738a16140a738d2a70b2539b602d80a29cd30ec40b4807c8fa701a424d87d3234e046271ec56b0bbd011e06183f9008e086a71dce3922360f1c88b4e3987860f1488c4e37809e028a719c02516dd38c62fd841e9c0303740b64d4783020b2c08847f1818a096c0cc87f09a1b03440b648d38bd6234a67cc16d2426037c27e4cf5810e01ac130817d244133c6340917a99bf153c36446498c9211422d8c5710b61333e27385308b5b10cc29b45a78b4e16b433d4245a39e015c122824301462ba4641c511188f1a043644c3986ee0dd433d4c338c3e1b725c0c2a705752dee1b5874296f3309c04d4b738bda17925b8c6290db90d661ac834c96d7185c2f14b67882e1b225b2c071017d193632686c896c7030401d8078963b17cc3644b1382ae155435a84e4960709ac13d4ae98202042406982ba956318e431b892b8ad61792493c365075d249630c80be923f4a1c48ac033076d244e1b883a4904b11044124911887a0c7a486c2792331242e21e83bc91a715942f248c9912a1142463c43d076d209636d88249183144424448bf827e048a378c1130b461bc2173c89505cd22f6218844a912b192c36447ef827e1fba448c4170145223e1b583b6906b00d41d148318cfa1b22417c1130e561c92416c49b0231209613c8638903b11bc076480f901e0d3240dc19924920764162834c8fe308cc01d87f0903314443644817887e45d2409c05322dd203e13c86dc901b15340c748058bda1b22401c03101b20af40ea48018f4e196a3e2c7c509d91fee2c680788ff316043f9c36b07491fc610c8f1700f11fbe16a81228ebf143c0c7437186e20dbc33d452184aa030c022823b0fdd0b9e228852108990b7e16f866d05cd0cfe3af9295067d1fbe042926c8437021410d47eb80d6488a3f3c06b1219166e03a859a8fcb01448b747df80da49323eec0f723051f5604592348a4f10b4293416584c2059237bc06d0ded1f4e212927c8fa30214469407d80ce01f203cc06700f101fe033807e80f7019c03d41d980d6076204ec08501390866044821882cf021c0b3416b810e05aa1d9c06d07650ec603683b08133021404c43d981160f621d7c06d075d0ed603683b483bb01ac0ee41e180d607820efc06b03bd04660348118822701a4089411580d2045208bc069022d0446034811087af022c1eb43db81160f6a04dc08501350876044821c87bb022c1ee42098d7208223e7c825102d1f3641287ee8f7320943dc4771904a1dc239bc8250e6d1f0e41287e48f4b20c43d246ed903a1bb23a5c81d0e951f0641692be8f3320b43fd477f905a1e6239dc77f0e751eee3ef87dc8f631f7c3e647a78fbe1eea3d1c7df0f611e6e3ef87a68f2f1f7c3cb4795901e1fe23c6c80f0fe11e2640787948f0f203c3f346f5906a1bd23c1c8350fe51df641a87ea8ef71df440247798efa1f523bbc77d0f851dd63be87868ee71f4c401476590021f423b1c8010f811ba641786e88ec320bc3c14749905e1d2232dc81b0cb51d6e40c865a8deb204c32d40178dea005a378c6f1002d1bb637680168dd31ba400b4759863a05f412e833e8eab01ac4474753819a01a492946ef88621bba3a8c6b90ee51d3604891d28e8b01748dc474380ea45aa1f6c09307d9029604680a4857f1a0c15f42c18d060b021f7c09307dd0fce04983f28bc31aec2f041eb80e607aa115c0910455088e0488222844b024411242278122089a39fc09122cd08a604882288dcb1ae437246e38d721b8a36fc6b90dbd1b7635c86dc8dc31ae437044898d02122227fc6bd09fd179635d85e48a031af428045038d7a140a27ec6bd09f9049603881248147023405140a7811a029a2c2c67f0b09123e340848e89171a0424544878d02121a246c6810919178e35d85e28bcf1aec2f345df8d76177a15ec68305790b0e34182c285771a0c15d46b78cfa1ada0b6c08f02d9141635e8504877701d41dd43bd80ea0ef20adc3cb02b5) (ReplayFast.packedGroup 6 0x1e543e5484b98fe38741a391730dbe18bc2968907120a02fa422c845109624f40748aac9097039407589c4908b25bc51680e717d52106420884b01d6211242cc89f10b203a4436489f81ce039444f51a190421f8c2bb519b8c3a466635086dc85f71a7c17d86b6856f195c15b5197870e460e2ad8576a2e71a8c1a386e0a2cf0e142bb47b38a321ecc32a86530b9e489436747b38a321ecc8b3516b870e3b5a1fdc3fb0f371e6c3f44ef18ab63bc42e75169855603d416051678a3213b28adc6010abe173a8acc4d71dbd24ae04980911255455e07182c2a2970d8413e8640a237449480783c3225544667fa90ed078643ba88bd0e721e2173487b4fc38f86202a7b9c8571ee6070c44e833110c13dce42b808d01223dca7dccfb910ad3ef604680910bf207441264fb9811a024414a81c3048d3ede0e182c29f67136435b485790ae221419988609f6305241614fab8c0e43027d4c0e7119d1d4635087509f4b08ec8284f938a163e4a7cdc64508a13e4e05b8093011a00bc00d8f93074a107c7cbc64b08a13e4e05b85c108a1215e19288569ecf17fc3714b6b8bd22daa455c65b114f1e8c23848a58a0e3e4a42bc32710ad226618688ab1f2e3d9c44c82ff064621fa44cc295011a024412582470bde17e40d582ff11321ab441087e30646229c7b588a491331a3444c4f679ece21827b8c08d01220a647b84f6785fe3d9a7cbc32505fe0cbc44e4f95867a1ef27c9c093011e14ac2804f9188b211ca7bbc093011e14247bb4f858d3247aa467c457095e11ca455c8ab119d3e0634c810f095e039c24f91e108e53dee2ad821507a2174a455c2ff11553dde23085029ee70a5412345998b3219ea7b8c5f504953db6048808d1ed92dae049809116d53db614a824a9ed7156c2bc482b83860932380c2cf0e0220aa44cc323113122ae19188aa9ecf0cc444e4f63a10e43440b990589ec3016c05241a5834a069c33d4f5d88460da41da92b107b93d6e21383690b1e0ed27acc08b084a1f027aac261030a49ea7a9c19503693d461808f4f81ee0b0a7a6c5cb04493d2634786d09e8f10fc1de4f458c9e3d0e218844c9e7f099c11e8f3d8342088a419c833103d3ce62ad916489df11642774f35a2c61ab25a9cd3306562d4a743ce870ba13cbe3208f2b8dfa209a794d039025a408a793c129025e42d2791c4e907ad3c762e683d88ff71fec38a481d8096207278cc09104e202fa78bc46f09a11c9e1e3846f00f61c9c0764f1580d2491a1e9c061006d094e129828507a62cc2789c253032e08bc10c4f1181ae0492779c4371de53c3e138834c9e1b1a7c17886b68f671ec441e87cb0f2a180c2e786510d9d1eb619e91fe8a0b19b428287b30f5a0c9c1918f0d1e1e0c8c19383210cda1ecc50f4f0d8d361a7c282866d0f661eb41938323146e289c50d851b067a48c441e87bb0a7e12c451047ad8d361eb41988f111e1a29aa3d6c69b0a0a1eb40c3866d0f662ec47868ba49e231eb4198818714bd3c367868331065e280478683310f5a0c3c52d851b052a0d8419a9231107a1eec29f84b114a93c363d6830f0a0a19b43d98ba1143a0ccc5798e830a360cd4918883d0f7614fc2588b9a8f5b141433687b30f5a0cb41948a1c8f5b19b428287b30f5a2e623d9c30905791eb61988a528a0b14143d687b31e1a2e641968a1c9e1b1eb43d983310652294a3d9c30f0f5a1ecc071869b0d0a19743338f0d06620cbc52d8a6b1402061c52f851b10e2296426c8a5509623c4453385f50d9214248d0912e9e1b1eb428280e30d362ec45d08a1d06662bcc7868b9f10e2061c5d24f0d8a0a1eb45d0869b17621ecc342865d0cce13640c38ba50a363c3436485f51e222eb2786cba10d362ec45d2851b0a12144424291a1173a3c345d38b9b09620e1489e4f118c0a4742786c5c108a51eb628287b30d3e1a6c3428669064e0c8c1928f0d0f5a13644fe8a37144e286c19e82a5030e28ac28d9231106e1f8c3e38f110d8e14242888a291446116c8a4881507960f442ac8a31145a177c2e085ff23a228ca788c65d0cce19ac36484870bde17e41bf8a31145a157c2bb47ad8a0a3c34191832701c61a7c34d8a37144e286c512833d0f5a3c3e0c38a2a9e1b0c8c1938321143d14163368309057614147868321064e0c940e18a029e1b3c34529832b03862802786c32d0666070c58a4f0594b20cb46514f03895247e2282c66d06120aec07d80e30d36141419983271e063c147868b2b10e22c6a786c3090cda3c1a785c5590af13c2622b84a908e53c160e18b189e07141419383330cda0c2415d81c3030e2c7a61bc77d0fc11eb622b87ac8a0b03ec3d980e30d36061c686850514b629ac52c8a5f10e3115c254851b23e611ca282c66d06120aec0d580fb0d3e1a6c1928505156e2a9c5208a0915560cf40e89231155a1f7641b85590fc615e2282c3250cda0c2415d81ab0d3e1a6c342866b1e0621bc4388a43158e282c3ee833d054a074455e8559186e15e422c87e11572455436986d10a2a181c28283eb15813c0e19281ab08ae3c0c50c8a5103a20a9461b8ae29e07115c19281ab1e0a27fc52281d11e06291c18a8c369e0b115c19281ab067a0a947818c37141a07445684c378ab249523d9c69d0cda1ecc1938325186e0c2415d81c314213c0e2548d098a3648c467bc53f19df)) (q (ReplayFast.packedGroup 6 0x1c6e09988a302b61c6a5b4c7190d911c6e05d806f0052311c322814b0e3622548c2802316d21be2623c0bb017201d4038806f0032009c2268c470e323a448008fe5092a1b242fd85ed0832222c482822511523f42623c0bb089a01bc24983c10c123f547ff806f0e1202e400c80270d9217ec2f68419111624141128fcf1153147c6234609817602e4037891911ee081420a824f11161b2497a86090df1228e03a806f0daa3f6c7358fdd078223cc7ec464d8176114447e863d099248bc484415b82b602ec03a806f0416228c803900b1d0a0f0432690050a8e1142451c15b017601d432784510e3f1c7c8938f7f078e151c890471f87860f1489d91230a8f23dc8bd419d9f5a0f1c7cf4133833a04cc451871f11520f0c1e2854721b1420610591228a8f42042a3913ca1b31c7c4548133114643628dbc1990fd543661e183c521b244ee48c8fa0a1b30f141e180130d9223dc2a6913ca133096c4945097802623ca454c133033a228c38f854d1151413e930844c91ef02ec20992430899210e140884291af235c14088f691f312dc25588f88ff7031403a807321b2413c01f823b0ff61f42454c013017601d48a18faf078e44ec48b88a8a127060475f508f90661bea840c02900321214837c50f07411c7e0ce81331146153438f5017803202947efc5f50d910eae12a81950476086c04e83ab0e2a1bac0594fd580ea01bc74c8e9107823a32769c0b900de009c1168223188e3f1c1178fc8988f08cc11d8fee920b241446c82811115248e31186de923300a400c86810cfe0e9238fc07500de407c80d83c1202e1c7c48bc0290032104424283a08e3f01bc03a901b203e0f0480b871f1d3a23ce05d88a9912a1b24209844c91471554099471b804a0064341871a91273acc0128019188e041238dc6810209056e05d806f005246140ad871a90fb1ad40a884e0909f176c11544818176192c202844c82671204099884f123221ce2de921a909f0eb447e4789878602ec03990fd115221f422844818266485c48d80bb00ea1e2424088f30986494489c8387109e245a240c19d026612040c547898266067403a887309061e24934912690e7485c48d807511e6130c26e912702964202427c5c308a11e26099921712360674267884f090303ec43983311145067603a819d212e1534099819d0176485c48d84510896170c2de89171232120425b88fc8903485c48d86890d56209c40f878923be0f241bf838711e614442468455240a23f20cec19d07861204373ced300de1b54373487d8b1e16f448c4481833a0f142a68555213106760378fdf0902153490b884909c63f720cdc19d03361bd240cc6ab0e6f1bd440f448180de3f7c0388fd51fae04cc0ab8fdd092e153447e413380de14ec4499217248e1cdc0998fd71fba055c05d844b1f2e01bc735906e82671cdc29d9247242e224c03a806f0266401c7cb848120311cde29d926e8267224c90b887d0a861f6c39b813310462064358814d10a92066449921710fa491c05d806f1d3211442258f9724222064491448182a213943408480a103009400c81009247248c26484bd11f1248e039806f20423fdc2c785bd124541f63cb88289da34a6c3a748a9a42244fa43ec4c9097a132c47c885501f622a4198887c91273b449348892a0eb3e5c364506f90321392491d06f1245224e7689247242e02ec83e845108963e5c92a80750c9e420483a81ab20de423c20b9035049e08ec449508f80ea3b5444a507580ea41d283ed24707863b4c373506fa3961ac2769c02900321a0433f83a51da51b9e05d844b08a2193c9089271212641fc06286e724da423a373c07320f2163c131842b00e241ac05d844b07ee114431e80b900ca0094013808b06d246dc2e585cd20fa089411686e723de05ec5b7906ea4db100c44a4ed1a48e02ec03a926d210a3b44228844b0786420c938c411112949b6938814d24d949c692380bb00ea49bc7c391270786112c7cb8859224549be90b9254a4db491c90b84e50d0246ea903d207001e0ed283ac20520e949a60a5818aa4c3170c1d1525f8a1638ca92dc6870d9d495e1f385dea4ab1324258890883230d6c0c85253832a4802928d21709b9493e0ab8190a49b0da41eb524b8a121b22923c0bb00de1ae435e85350e3d490e01480190be615fc1d1523f8be617a41f7464784c6095480786471ff939a600a80051cd148ee2ac8576a46f0b0c1008360a46b142c7595233824e062a917c5c7120948b601480190afe0e92473d22d095212f4473522d91d612ac47e4849909248b447e84cb11cd48b625a84b911d52126427884909622132912c1e1170604628f7c6bd0176112c7cb91ee890312043644f9781763e5a8ddc0bb08a2112c8dd8894a44733dc36947d78fae475a910c5f31031216620886c890832164420521d8bf2074477282baa43702ec22852178176171c22848018d2a200490247d7a3be1f5a908c0bb1f35481e12a8790a40309543f547df8fbe02ca8ffc36507820eba8fcc19523e7098c05951eb887e0c7a8f0c56b0bcd474e1b683eca3931a8c36f51b984b2030c93d44f989f22dba8dbc3d90c1e1dcc3d051af82f6033408c51a5826a4a1a8d1c25b03c1271602f83a2920f036c092489f8d064632436c43b0bb20dec1f7484b8d161a1434686891096350c1908ce68f97) (q (ReplayFast.packedGroup 6 0x1bc38c882f20ae030401e83f701361c1c03c409b818201d401e80250e26026c0b9816d219d1fee076819d0006010c03a806f0e3220bc3fd4889880245b476f83a08ff7228c05d80290032413c208840107ee04a40628919007a01d4037871900f21c14383872b0e2608143fd8255111222a444a9188911301d4013809d10e608b411988890e9a4372454c07500ca419c83181831eb1228e062803d00ea01bc38c8071219204bc03c87070e1a1c4c3b4882f208e228c1fb809d0476081485148a380e201d403990ab04aa02ec0148019089a0e8c31e8581051208ec851482f923220ba449c89105cd222603a80712146438c0648d46908f0d6c1a6419d80860674001441986260814160419d841601d4037871901c602ec05c8027033a03b471d88930aa6123c45184190c9611342fb85fb0bda08944208905108e22344448387095644e2423c07511ae12ac42390649083061c17f88409147224c2a9807500de1c640ce86c8912701d40ce820b1f2e224c1ad88a2833b1a04589819c914701d40378719017601cc03886c922f6112c288818b233e049c71d80c511520f1c86190fb114644ca454c0c500ea01cc03890c921fe44d4451c2552125224e03a806f0e32224c0ce80bb1146112c3af86c8914701d4037871922f5224e2aa924e8f4f12743d38e9e90fb497c44a4849882e2252023c4951099010e03a806f0006401c0238042826702240cc86e8808701d40378043203203b60ab928e808701bc03a80290032010c23684bd08de130c80a83a101da143c0c7818b061e246a076d22d00de01d4099404380de01d40388fe50256038c07680431fa23a4438c882f8032028c5ac85fb16cd010e037807500e23f940648e331fd605ec417804281db129c76f88ee8087010c0b980ec8a9f00a400c850d20dd0a0e2878b1c808f011c037807500e23f942a685552036125480c415b8cea1232099ce9116d1011e0378075200e011c03b8157203101de25884b7242e246a023c06f00ea212414190188007011c0ad88a90176056c228800300ee04cc03a807300e201bc032801900723a148038ff51fc24014214818309360d94908864f22363ff42c783b50f26153c7e688911129153e042825501861c8a20cc0bb0832405c22641519e5618fa001c0030026011c03a887d1146153c0a88f7f0d9105462a7801300ea054476a86c882a3004c0a888929147011c45188a982ae062a451c0030026011c03a90851efe05348dd48a18e0a01e243ec851008d21ce11d809c90a315547cb46e7904e1ac2001c00302b71554023400380060f0c03b815b24d21b9a0adc12700263df48dd400382b60f0c099842900ee011c05d807500e601bc03288510306126c43990ed0aaa1144908864f2236443c2c780c5240e000a439c133008e01dc1e1815b10a201cc439815120f2082c41f907e90e704cc02380770786056c428885389362132428c0bb00e242dc835836302a201c403990a908921914863858f10e6214236ac2c50fcd18262aa84e282b7011c05d928c80ef00640148077074615fc023806f0742120c36a847f02b501de03b80470c12120c43e460980de1b543044843832a076238fc6050b211c6e302833b1e910f2683e83c88c1310443044077923201dc47b806f00721b22304c8f702b72464364407780520064023847f08220e82023c0bb00520064023807702b6182420883a10a1a112a304c07500de151e1d59007078e44821d5c3c5078240120adc077008e01d403790872016449c48b83c3224501de0238029004a006403b850f0a1a0e841d592a902b5120634586ae8757009400c83ab020e040418488f911de130c48443ab80ea01bc1d58fdb078e42321d5c3c507823f6203bc0470176112c208851124d2056c4248077061e063a0adc07500de3f7484a83c3212101de47388f911dd011e038871b00261c7c451804707860f1489d80770a8e431203bc133008e056c38d80130e3e0f0c1e284810936060c1e283c32276004c05d8065112a11341fb86091c72031441f8077040a439417383ab20bd120689d80bb00e601c485690fd09361202023c13302b61c6c38f8013017601d40398071008e43fc8558f3b078e125487d8481912a1202023c71b0e3e228c009807500e2011c77790c9078e151c861404782b61c6c0098075008e38ec7b488f28903182422640478266060c38d871f1146004c05d80b900ea01940138255108604b47d6917b11ee44e444a82e7090211347189065228217b42128225008e211e119910c9087095438d80c50266060c38f8ebf10861254426830b060a236419488a09087004c03a90951f5a44d4364814b06b6211c32580bb089a17ec42188529147004c05d807508a2228c4548fad112922a645180bb08a2004c1e1913b112920fe21480650306126c41f8003818a09543e08f150e0a000c03c48a39092193425884b70622246a38fc71b026602ec03a80710e3e114490888a3078a42e424a864c914701d40398071224e42f487991310936163c2de89028e3f1c6c03a80130e3d1c6e099807500de1c6c01c900720163a1424983c1200a23dc8bd864c91173a6438e90748e37056c09980bb017201d4038806f0032009c38d871d1d32400c80c8fe70936225422688a30bf617b420c8905111608944548fd2914701bc74c871d0d91) (ReplayFast.packedGroup 6 0xe1c8e348d791fa235a71cc3b70b6938ce14a824e8a3f147c6d84e318c062d826a3c4bd095236025e0ca33065a2f025e2ca37065a2f120e9c39b03a61612667c8230df5311e3028f48874f0e9c2bc4bbf838e093a477c8f911dd21a60018868975b0cb45164a71975a0cc41948a70975b28941968bb6946328c41968bbe975737242588d6c974b12c46e64b99834609bc1154b69975a0c9c5194b138d361b824b0c4bd097e12a46c24929897a12a44d4491b864624ca48bc917066224661918a5e922f2e941938a2a9213240c482c32306622962481ca25064e2e7a47ec3310646299247cc32906620c8c52948f786520cc453d463784e618da479cba7064e28b2477c8c911cf0cb41908a1c91b312f425f8bd691af2eac1938a309193287c1938b98915f2ecc1908b9a915328841938b9a8f5b1a4c3d648a38bda3ae2401c0cf10051c7e347871e912f3ddc7c94891810a46e2445c06b1ea91f4e0c187d28c671a2c3194873808a21ca3d9c6030f65220601f8f5290fb09ac05f47d588ae3e0237bc4230fa9149e0c2852684bf097c37b486f861e3eca42ec2ff1d811f4606087d090ab17ac757485380ae224239fc26f0e7d214602c81d4909b16f418f48418282062a41fc58f0e3120be22087fb84e602fa37fc6ff22a51f7e07488ce8f330dfc0844789868e47223bcc8090c811d7e33c82e487670d941d94737887609cc2ed86348e3339a43ef47178332468a379c32306422582326cf0506420c9c538464786420c9c5394633895a115c250463186620ccc580457f927224dc26189448a9f143424445438d2a1a2c3488e5e8a47147c6d786011b69147e30286031b5113e606f84f8822f2e0c08b441d832a09840ec42e788c213fa0cec59f23d502ee2f6856f07ca177a03bc631017a18ca038c4af096a12ec6ef40478d1215648d086ac80871cdc35640138b1e47ca001c0bb00e601c403780030086011c00986f305ce01dc1e2803d078642b4862882f0416412485a80c1033a112c90883f72196163c10290a510e61c5c8fc419d85ce004c0218077078a01c41e190c511ee3bd403786f322f501de038806f0de639bc7f383c11fc623dc0ce80770c990eae288848c86bf17dc33f83118a1e46aa009c01305cf03b4023428788b211c211ec7d90a8904ce3a781d8813b152466740198cfa1372009c09d0026153400180190252010c1e183c500e643f489e9081107e38e204ec0130aa6010c00c83c5078644ec84b4013802600640018129008e485c42a830b031d004e0218019078a0f0c89d80130176112c228809d24e21e2204ec04300320f1435888290f76027424d8542813b006402183c511fa0196358802790521eec2a24019800600640958043092e011c4268027030e2364196886e804f23f4264831112110066013806f1d3201cc7fb871d008e010c00180bb0032112c7cb806506b6404c0c586c905960bd41808511115e2174075889680cb01bc0218003004e006405d844b0ebe222a00cc0c900de009400c853b0a9a407c0c184290936026c39a877910de148c2738b6f1fda05cc2748fd3203a00a620380a2804f011c0018127004e0624071818b0aa6123c4204027824e062c00180e3008e01bc74c80731fee1c7403880290032009c2a7806506be0d6c80190130d920b2c916857f09120e8c335867922c21074174851f1da62202032c1270311011e001806f008e019404e81290256402a04ec065008601c40378fe1078a42f2032c06f0072010c038809d1fc23ba41e18065216d02760018047025201bc7428047024e00e42aa91ba80cb02ec428855510b2112a023c06f008e010c09983ab201602ec2aa844b008601bc09980470756402c2aa80bb08a23a1401c809d1f9a49b4032409d882e02ec1734065808601bc02390090846022c1fb80030266401402583650756402c0388fe1019201cc7fa8e85007202ec032809d0aaa1144323864f10fa3ff47f480c302f64862099c06f008e3a1401c80bb0e32104414388c8813b0214039806f1fea02e4032802725361c4c374813307b206547fd85cb1fe60894116823d013a030c7fe4287808e010c00180e300e201bc1434719808e010c00180e3017601c4037844b050f15542a6900b02b24034249884c833b153c3644047808e03140608043078601bc01c819d221e20bc82a419d808e030402183c3078a02ec327844d08a2067420a8555224506762aa9058808f000c01e8079008e1c1c38987050f32000c01e8043078a01bc01c80bb017201cc0388027105e067485390bd208a1554225845124220fdc200863d0c9e430404e90bb216610ac2c782590c1e173411685cb044a42c20cec91900860f140378039017606742aa844b24e211420cec06f0072010c00180e300e205648dd854d10a644ba04dc1830936044a023c04307860f14891855500860f0c03990ed0e1a1da43828799249202ec05c807500de009c22892110c7a193c88d910f0856163c12c82891252183c1168f4d2209010e00180bb00ea01cc038806f0e32010c04d8f7f21de42e409480470aaa112c22892110c7a193c895911104b20314143870d0ed20a2c1aa875f1129011e021800300e201d404d90b902523dfc037871901c6449c0ac91bb0a9a011c894409b8086000c05d807100520064105819d01da1fec793904f00ea)))) (q (q (ReplayFast.packedGroup 6 0x186c111513585520aac01b50e596922db425e8b549d7f10cc22544718ca611c2628ccb3067a3142701c51b1c05277e75f89de9c1b145c6e94ddda2d20b0415480369bab145466749df9b8e14746ea49d3a26a277c28e89d2925324a487249e393c6145c4ee4d9b9bba38342558d9a9947328c19e8c42987b0cec19c8c3c85c3034c06a867a855f0abc170525b8d12387a667cccf24b5491e9239279098a12ac4ee52479ba6273c25c8d769b8b491c2569247098e266a4e8cdc5095a131c4e852799b0e12bc4db527788ce0fba93ac51d20cd3bf619a8efca4e7373c25b8d72a4df129c17d526d8976272a923cd2d097626626e2c9c109763712921d247248613142578d8492cf259c2678bc8a4ab495426184c7136149a626184cf137d49869308b3b099e2542930c4b70976253292fd25f095a131c4a8525f969e12ec4a752559b9a12ec4e45251a4a2130c2568d80a4a335c425b8dcca49f345425b8d2c880b101436452479ba2273425c8d74a48726d425589daa46331344d1810f1a8148be22d8818a45b156c8b3521b8d0e1a3464d52178ab6173a8eac51d23a9425e84b86aaa423043c85e520ba33e0aea903c6031e5e47ea8eac45b23a947ce1c591f29cd318047345205a2760aea900d2391e1547ce1c38d64a3df0e2c1c38d5ca38f1804118495592aa133c59f51bb8f5211ca832c37f20c9384670884b71b3d46e61c8848ca0cf333c83351a38c0608c28d0c5ff0db920ce34388328dcf1b9c2bc4c778d161a3463b519f8376072401b51638a2a0f2c27651538d161a3463c46e78f0e1b9a11ac1c9058108c611888090fc61fd47b5823522651f0e3e19132a2830cbc58648198d1a2062890c6ab22c63daa865c7e305c63dac8a0847292b30cac4ac47c58f8a1f82726d1210a61391e72390cb1c991e5e3cb87e8a283038c0d582c0a27707c417243a783560aea118c55b0c8208c411c83a7226544d628c851b13a144ce2ad85d0a21b115c8865121a3ce110458947cb8f96173a888c0e308ed443e1b883a2a21b12f47ee50fb8a2e14fa7f2c38b1fc9041602b8104a1cb43946b384b5134d26ae87d8d7b095e26aa851c68b21452d6e6a0832b16b544162ff85151fd12046408853ca1ff1f5c29e50638c06418a87dc4ab098a274a872c4b1099626fa871c51b1de9437625484bd1b0520463dd8810a1b3116c28b91d6a19f0f448ad4281850219023bec77d100d432e3008e488d9f180c34986cea18f10e41f7505f8706471a795d05f1e564822862c68d24160a1a861c01f006a0e8285dc3930b093a1e74386ac98271a343448c6c91b323645eb8c13097a2fca46cd0bb11b213245e450bb979e130c5f450ab8b1e4802854c0b708a1428e2af86010d5d3abe299912e92c342a44b08eaf214501c6854896120fa27340388dd0a15342ec85590a8a177371c6ef84b71ad542ae25684c31af542a66ce84ab1c1d428e6e884b11ae9425e343868d0d123252849d28705bd423e2b481bd0b0942362598bca97df2fbc28b8ea8a10310e421d8fe8a0ff157c30085d0981b1a343458b8c97ef2fdc606851718052fde28d851917ed25b683f896d09762fe283fc4cd096625a25aec95b096a2d7283ec4cd096613244d45079a0f212ec2678d7aa0f326ac25b89d2a0eb1a343458c44844b099c112506f817a14c2835c36d07dd419e301925a8f670f443d942658d4a0992832c455090d418e79786faa0bf181431f5057875a1c7a82ac36d07e5413e25984c91b010a4e14982109bfb14646fe5049867648c2823c51d0a32383a80ec7f710463f8a7ffcfff15f9406e1388224a03313246be50178a3a381a318c631146940563e68590a013458c35549c58a1211842438edf06da271279acf3523053f9645391829fbb0e1c8cb88a7914e1fa250fca1f06520cc47f24af586623f7250fcaf5143d13c61c584f0a00b181c34786ce90330a8440c500387163b5a4bcc0e712f13f4e7e987e8a003146c3674fff866628ba7fec33314591abe1d684b70d5e209c3c685909ff7157c3038e689fef0a6c1b04ff3897e2a2a7f6c6a505c93fae074893684cb07a41324fe98d361b727f2c32f1405287e4fe832b143d3f8e34486ac95eb0cb457a4fdd865e283a7edc66b09fd2bd61998af49fb301640514fd588ae29ca7e9c7a308ed3f461bd8572976b288c1968bb49f9f390c2548e1691d70e2c8e2489b838e092242fc00311d5216e42d83310646217a42dc85b064e226a7d9c69d0b693cee1938a2097873cec5e149e59f66365426789e49f67132426689ac9bfb146c6fe48af9f6622ba7e6c2f305bd1f0e3fb87c323053ece1948323193d3e5e07488b49f2714745fc4f81864e28a2021c55f0d12010a23ac4751eb31e8c3f44f558d4216d27a9c4c315153d3628d8ab8977b28bc1968bbc999f333c41c4f498c0a2d8279dc331065229fa5e1ca35065a2f0a53eca7d17812f1641086ac950320843584a3195022f1247bc8f714613c9e1988ada9e0b202431f4bbf852a2efa77ac68f0c0a1b3a769c331152d29f6198832914f92a06198832915013b0630186071b55391e30186071c8d37b630186071bd93afe28c851b1b893ae607580e9128d24a626089289d5f12cc2648d6689e3116427891e508e1382628e8e089d3f14648474def8c0237ba419c8330d5d39a61d685909c77) (ReplayFast.packedGroup 6 0x4732987c6871e691f1622c855b071615dc1e887c4a61b465c2619008a617017c24351e3a38a115c8f145d18c061742765c74f0dd61d243b38ecaa613034406a84fea60f0bb45c053058c0a1a3c8e846158c2a38f2981c26103bd20fe215883ea60301dc31a84410dc14bfe139822aa5fb10c41de52fba5521b8297cc511091d4bde32c84a0a5eb048c29c83452391044e01880fe813300bc1d1403b80760262066c0cd02254bce0d28222a5e310e48e952ed8b0228aa975c03b00f54ba6346868b18ad41ae217906aa5b705b48a5c01d22954b26019801d0bda17ac1d151b395fe45fe1918b2684a7065c1178252a29700cc1d1511fa1de0b2c88f511b952e2a2c28c8a88a0a3035c943501580a246ca007c00f002a1faa7e1c36d218d34162f592da885b10b43094c47877e0842598c5f504912b56283852b09fd1f7e17187de95a314a421784fc953b03ec1614a2b80c20752506d135006e03c415e47dd8d7617b441847798c0a1f722f8c63f1f8615da16fca7505be28ac2f88ad90b8e2b5c5698605188e09f414a8a0d16622a742fb85ed15a22b54682877896632b4c623827d0c0a405456a85eb15a2156432088090fc62cc42bb501587ee2b4c62382950c7a172c2e285fc988f0c341b08335100f311c403883a8be328ac56982df0be22b5c7f1c60502a23f8a2f8c5f50be217a45068ad115aa181c68288210df528ae2de8a7514560b7a682c7f52266085452f4a2b95ae16fc56c8d0505fe28ac37d832f104e283437e85ef15aa3bf6301863e9a0b2b5c2df8ad90d0e1bec40f91551a0a283414a85ef06c23bf456a4d05864a297a598c3851515186621786190bbd2aee3c6883a87930f2435548078c0a414216fca75100e209c40f86fd22aa0b7c2df830d15a6171c56b86051233311c43a864085bf297c16f8ad115b224643de85c315762b5a48cc2df15a229d419e8a4510be246255dc6050b722b4a42fc1cb06350b7e16f885e90eb0cd4964485f94be0c9450642df94ea2aec56b8ad90d0e201c40f91f522aa209c43a885f052a2cc47198249202a2b541108a5f05be1ef462383230bfe2b4c515856b1c7a0bfc7838b8105860a7c33682ab148a015c166803703ae0dcc2da42df94ea0cd419e8a4505e605443028ad303d2084468282dea0a31bf431f50158c064b32598c1c312312aee365880710421f8c54585bd15a615648b38a9d157628345988919923228aa598c29b05fe070c1fa8361170239ea55dc80710421f8c5458ad90b7a2b4c2ac9167153a0cbc0238f0b14560e1c0d58aab236a14443398eb2900f2cc456b86cb0df62b642df830d0b8a2b4c5688a8b0ab21814403827d041a1904404880b0fc61f342bb871f06fe0ea488d843522fd201e5988ad70df62b642df8ad30c0a1714568830d1576452c4038641202a28340d8823b045e28ac8da82c306c20aa48e7874d20a1201e4039155188e0cd41b04b318b8e2cc28a5cabb25d22b4c8a58ad725d63f8c56c52eb853606ac506901525d9452e9748ad303562aec50686050df62b6418692eb15a21f7678587dd0fc60cd4404914aa5db2b44975c1cb065e28aa974c5bf166140562df830d15a60d8419a87dd0b8e2b5a3eec7dd188d2aee9748ad1052a1bec56c85bf061a2b4c1b0868f0ab20cd455d85c715ae2a2c6238605075a405441c52e98b8a2cc637d8ad8867f0bac901431b85d62e020cfc31b033e0cfc59852cd8ab61e1c3ca92cd0af148d635e9234a5cf018494b5265811e4992972c183092a4a12971c42923fd4b86048826f017d089e2118369075d069e1138223034e177a393c03d0e4d20b60c1882ca5bf0d941e0846f071918de2ed8636a5bb10bc20380a300420fb296dc5650bc14b6630b85e085cf142417352d78d52138a96ac45709394b4e877849b21e94b4614f86f4a59f1f8c3fa8f0b259b44cc0d5821304914b2e051824ea59309f41b052bb834a08aa177c2ef0579074e2fd81d29d6f17dc75b48e78652239a439c0c310e53bee2848efaa34b033c8d242fd8d3e0bf495d525d80d2497240dc25b10354b1e03c800501654b1602f91c302014b0e34d86dd04f22c4a960c681257f13847c3462f8d4218bc36f52bd8d364aee26d86b6a573017c1d052b7824a4ad615582bc9fbf1ae47ef52b389ae153a461c61f11854ac6525832d18994abe95486df06c24ab613680bea5530d2405f4b9397260cc45254129a10e402c09490bca3ef14648fb52a78bc21cfc2da4521a226437c82c852121e54a960468093083d4a7e04780930a05496e7128db9095637ea0d4c1e30351411e4df84cf1acd38ae26384c3135116be2d7867a9c0710bc2254d57a08e380c7154c9d993a355a2a1c54324b5493e5f4828718093f06126824f051e08aa5b6d24f095a130c68b4b5d96ba2db237ccfc10df1440e1d68e24a1b70e54231848c9f4b440c7d290daa53b441c889823320b14a5e0499296a53314dc280529786da00da94ac36d252710bc1f6527fa4fe32f42618cd4a4ff12fc93f528987e6159c1b68584a50b032408952838532093a940c271045546168c2802286f30de41f64d11a50e0b9231dc2790c753276688833719393146863850287e310bc1f847018d0e1c048fd4c3d987a314283ec36b226941e683e9078a4ff132465b527d85ca036c33d4c25975e085461252798bca)) (q (ReplayFast.packedGroup 6 0xb4e8f59034800f050c00341e18056009475541478dae19ea0a1c02500563bb2003c0d7204a05f40f0902904b600940158031207a001c05f8431086610bc81a903b206e163c36684e90286124c81c81470ffe1e7c21686f70b9608ac8154147886640ec217903709d202b43b285250a7621020a1cf5b26be149a003d03d05ae035c812808704b605f40f0902900d60f543d587730066001c81d81430b1e0eec81a41438d9a096c21685cb05a5001e1ea8033122240d481781e12052163c03580d7204a021c12d817d24f6163492c85ab0246049c0a18147000e3f122d5c1e12052163c06b9025010e096c0be86d487ab10ac213929885af40f40f0902900d6035c019858705ae19a416981f90b96161c81e902502fa021c12d80310f561dcc30986cd20760f5421c93150bce17bc11142d381ae40940be81e12052096c01882d285af161c81e80d7204a05f40f0902901b6036412d80311d4e3a9433d856b05a708ac8159043006607e621587432069078616b80db01b200c47538ea503d6078481a85ab0b6619ea0f0c0db01b200c40f580d7204a096c1ea81e11f8a07e4169817f086640ea2d4d1e107b90b4e7528ea70b5207847e2903d085601b404382d3244a47721eac02b07a90b4e093812284b709442d7903d0062096c16985a103d50b4e12d9359205a095c16945afa6b6096a2d4c5a90b5d096e8148255205a00ac12d82612062009443e425ba05209548168261206209449148263207a096c8158251006218a411553658dba19a42ef51af84c6126c2c791aea60709b47764e2d828238b208bc2cb022e4c0a1d8d2270e2d001e03d800707614d8e0629361987a3f12169c2d320610ece1d99032a6bf1d943c7535d8a1a123275cc42b084e3ae20fcc0c503f14d6e12c81f8a6b307cc8175225807e07ba0fcc1f7205907860fc902e802340b4006c20b205d002e0c080690596002c93d80a90dd600440f0400b80160034912535784a209a413590292062066416591af83c22e0c8d75299a06e3bcc81a435986b240ba0f7d02f03de409a8f0c5cb0455080e1019026a36f0f142a49038a14304fc8174eb99d7240d2835cc390e850f4e0a0928686e30dc41e95053824a408a825c155068533d60cc8cf485af0b5c81742d385a640ba821c089236d00060ef87e724920004450503f8b1e10ac92c86eb076200540094faf880241aa777cfc50407080c8174ed58e7a40d275cc73d206d22fe45f902e9a0307ec8174cdd824640bc0a3c143028e3f141e29038993b004c81a4c3d841e40ba2cec58f06ca10ac1da45998b3a1662619c0bf086630ca5dfc2bb240601740804b35966a0c845944af98bea0a5c9a249cf9922354419b8d0086730ce4624833d19550ce619d8339186908de61e8c9c845f273c11b822f2085273e81f82332141253e46e89ce929325244a78a0901d227f24a7c0e501ce2be24a4c94f125a03ac4a446f38de6261c194895e93c7015c083497980be041a47fceef1f5a3b544f18bd691eb016c7d748f18aa6112a470c93f155e03a451748dd9d7225e451b48d598ea337419b8d36893b116c24e4887865a0c8452a44f386560cb450242bfa33e0afa204c40909e64bc22a0ccef0a81219e43388869197232c25684bf11fd232e47884b311e911ce22b84ad08e522762fb889c916f1164073847290cf219c47088dd11aa22dc10a88ca90570234048882a9197024c0468091011e025c829904b07a20584465489d8a220e5c95248858bf22efa43fc88510fe0c9444e488586460cbc4424217811a024410b47cb87a21f2c2765073816e024c047929891db12f44764ff1846e08cc8394fef812602448f04ab19562178a7e5c0b71eee13542984fc9868e0d827e3cfc91fde3f1c1178fca9fdf08cc11b8ff0913322647f75355803645ba9a9c5070a053fe610a8fa49fdf3a0c42b489985e622627e4cfc91fde08ec7fc53518bea20c20adc511072e056c75b534f8d164d2a9a6c03308ce05b4739534ba012460a1efc3df0a5213f2767c5f91d9d4d26048809311a54d1e051824ca68b070c12453438716460a9a0c67f0cc2197433e85c9267f07dc2da4c27984e1f4299ec3e10bbd4cee0f485c8a66f16d42e452a39ee2215a823c4fb0a610a2e951828a822b032408a4e2b8fc615ea3cdc3ff0f3615ea3dfd23d0f7d30060b08b9e97af411c6008bd701d238ac99b533982d2089a99bc67d13b54cd6203842f08992f5e5eb86832667130c2638962a08f300433e8681208e374291cd2390aed2b6e16f8adaa663061c4b0532f832a4cb612a80b2a6571054736532983d6084296fc1812509300687281870cfa1a0c99492df18014ca6340868311ce2db2993d3271f3e3df41e2820f1d194c9e1e083c71efe083c74852df8cfa1a046e880eb1589439633e868112c13f3e341867d0d02236433f90e503623f3c6f34faf8cfe1a043f94bd78cfa1a0c4bb84c517ad26fe55a80e9146925a64b4893b01d626fa4f4c04b25bd278e24b84951f5d274e4e989e313d11f7628887dc9d0f157c3008e86a64b0bfc7fb53238c0218fa990c27d259949f6172927d250d4c7e1a38e82a63b3b5c74b4835803e20d2950c0c525414c6e3118788a63314441cb8486a55b110495653178c463fa298ac441087238f2989c34711864722925c6810d7a492a988c68b0a2e) (q (ReplayFast.packedGroup 6 0x1c811825b018e13ec81b808b011202a481e8279206206040af40a981120054812809d207613ec81b84e7004a050c81481f9206a001c811825b0b1e002c7ae90310b9a09c48154089817a009404e903b000e408c06380ab26c640b4129826d04ce046481e902b0e5a4a6c0ae4025828640a404e903b03f240d40039023092e40e4012936301b240b405e854904a609b41338531207a40ac2c787171da20572012c1f9206a001c81184972072027481d8025005602240c0903104f6152c05e827f0692063a044c143205207e481a80a920620594135827104f240b4815903d01120664855416583fe001c8118165021e0b14054903103f240d4034825b24f616340b881432052001c811806904b600c482187eb205606543a68f0f204e3cfc116835523e240b20b8c3ad01024d820b2c0a9206207e481a80072046125c81c809d2076080c0b2903c815307e481a80072046050c814806904b60b2c0b88203207a02a493d858d0dd609041d6841d03de3bbc813424184b6050c3f39028840705c40a1902903f240d412d858f0fce07fe04e903b004a00ac045903703c310e405f4171828640a404e903b002a40940fc9035006602f40b88089011640ac81b827309f645e481e85390bba163c7aa887682e3050c8148007204601a412d927b0dd605c481e82730eaa40aa0b8c1f9206a096c2c781de82bb005481281f9206a139c27d86f7206d050e0a1826f2056022412d8269205a4d8c003902300d209d481881810e46057413b903d017a027481d8015204a07e481a8171092e40e42a5816b0a6240dc27386f682e330f47e2814304d240b49b18007204609d4818818104de40ac044809d2076096c0638f15024e0d0c794416b8872411a0a1c09d20760366012802b04f5027604e8d012051027604e902d03f240d40a1903d0b1e05ac003902301b20ee20b5c1f9206a001c81180c704ce09ac8159031059605c44164143813a40b4136814281b30b140ff40a980620224045902b109e40da04ec09d26c1003e2c7800e813b4d8c0039023030607e481a849b04b600c4007858f207a0274044808b205640dc139884e813b001c811825b030640bc0fc90350936005481280dd018e3c5405481271e520b1416586b520620d6c20c400f8f22003c1da4015813a005481e8025005609b405f8015086a40f204ed02d000e408c6809029013a40bc1659031058a0364423409da05a0364012802b1d5640b404e903126c6005481e8007204605ec04381f9206a096c06380a90936125c81d903902cb110436d827e813b03649b18015207a34048148007204605ec04381f9206a01a412d803103c248640b282412536126c24b902b207640e41ea822b0b96176c81b8369013a0f7206cd363002a40f46809029000e408c0bd81f9206a096c0638033017a09e4139903120560b2c18e80d9048205ac214842309ce40ec81b91790c5614e200acd012052001c811817b03f240d412d858f08560054101902d26c6149416582d72061080e00a80bd03f240d468090290b1e001c811817b018e099c135902b206206649ab831d059646bc24b825f207640e43a79245013a05aa00ac1f9206a3404814858f000e408c216801526c60ee481681ff85960d64818401583f240d42158d012052163c003902302f6021c034825b0f561c8c91387930a4a07fc816820300263f1400a8005076a043c8ee41ff800e408c6809029205e07e481a842b02f6096c04380690f56489c2c781ff23f2409a292c1f9206a10ac003902302f6096c0438d012052163c3f3442d83f240d468090290b1e0b141dcc1f9206a001c81180c7004a00ac05f8433085e40ec3e99036848307e481a80072046021c0bd80c704b602a424b9039093640ec92e812700d21eac0ed875906aa090216bc26b04e240b4815936320850b4e8188f192055094e0039023004a00ac58190311f3a0b2c81441f9886224520f7c07d000a07620b8cb830e2d03663a086eb03320b2c0ec4007806607bc81e80d905a640bc09f800703de40f413b902902e209cc8158755058a048a0b8c00703de40f413b902900d6035c8128279206209cc815831d033209b48169363085a02f4043825b018e00cc3a786eb2362491493d821d02d6108c2e581f881b3001c0f7903d04ee40a4139902b033209b4816936304f240c405e80d7204a036c06c825b1d4e3a942c385a7206a0b5c0b880b283df001c0f7902d04ce09a4815902904a61d3c1dc858721310ee6129874f000e07bc81682692052099c8158199193a001c05e83b884a7035c812800703de40b4135903104ce40ac18e82692052066421680bd04b6031c01991b1248a08740b585cb0b9a07e62739179206d07be0fc902901ae40940038275206209bc815831d03de0d54468902e83df4d8c12981ee84074d8c2c79253040507e601981f926c610b403580d7204a021c12d927b000e02f401983b7206a163c81f87e7058a3372216c007017a035c81280db01b2096c0198025005602ac0bf817d207640c44868c3d04ea40f47e29029085a40d441f83c5078646dc81c90331d7e050471684011ce64bd2216cea71d4a166a003c00720621fbc81743d5884200c421f8441087640d481d903709d20da42d442d782fa096c063803303320c74821909902d6108c3a784e7206e46c48bc85cb0439) (ReplayFast.packedGroup 6 0x364c28d8d888ff7177c2f2843f0ff508ce07f810300be3bea066c17b019900ee119803a815310bc054475f8cd61d7a1acc6690cee19bc1ac47738ab212b43b9481b871612fc98e47978f2e451a19bc3370ff9203e17985da8fff043c0984481a39612023b9c77323891ff61528f848fdf135424447eb8ee638ea3f3cf2f0d591f4e1bf91108f8307a47e643a383f20e8a3d5c69d1ded1e4625d92108ef70e2c47587739eb215da37fc0e70dfe11ca3b5c5590b211d962fc829511351d56884905b046644523a8c7511cba181c73047518c06181472d47419cbe39943008e628c9310d43244739832a08ec06180451d951cde67c85008e4f02fc2978b708e47188c71e85e70bde1cfa38cc6a31a211c5e0e18f070586093c33988531d651c062ac8ef515761c7a31cc5e50bbe09cc31c46f78c0a057a36bc6d7096e49a236bc6d70976131c6b346d7934e12b44d446d5925226ac6b589c30972371a2d3c511090d08be2d3822f20810bb617c82ed02051b3e1918af68d6b084430dc27503d50bc61788b808c270c9c50246118606183e15d866d0d6d183634d886e8be30d1c0f645db8b521b822d9c323165100562f580148b5f16bc2ed85b28bbb0a9440a45db89522cea2d9cb390b5f12f42588b4e8b5707e42b991d9003e03fa296c6a10a5a18b436e45a986c24ab436f40a18142280c1908a0081430cac050407580ea41f2006c4270019169e04a822f213e08ec857459d98720eda2cbc01f006204022c5c275069914e602f89128a63238429880e701d625c2298c9c701ca2fb2293c6cf0b16460a292c6170f1110b618082ba875f203c37040ad8f161c1c1d780ad00f5107606587268833109479143fb842a41fa15fc3050a1a03ec244867908c6119415f43e18bde20c21eec3071e0d0f6e2fa924a87ab3a4c0e88142877307446ee43b381a22dba1d8c05701450dde3dc87db21f50d8e178920286b330e41dd415d83a205721a8c3850ab60fec8b3415d8d8e057477282c0863b355c72742d78bda495a169c65d0cce463215bd0090af509fe0a787e484df1a4467b900084d71f8c3b582b70af109a630b86de84cf1aec77c425f8c36249212dd1350581094e1c5857684830e641d541318d6204c439c8828843b070c98341ed854e0c6c17581ed06c1080e196832114b907fe1908d1883f300cc01080fe83df07bc07380e9146507be55980e517e107860f08aa901ca2f9a0f0c0e701d228a20cec09303c106667938c14832337fc28d8e28825304a40c89069025e3f820c8c12d02563f5a0b8c3ad0b2d058e0b1909282d70a641b04169a03e4084366901282cb15ac2b285c882c707dc1b0415f8ab217c20aec395073a12146ee41578d7246441a841438bf2161208cc5ed0bbd03b619e82a5021e12ec38040df895a23aa06cc3e716e502c60e780fd0581020613c80be8023102c82a400d86ce3c72005c0770c7210ec2f2400787c217b471e40058a9605aa000c00d000240d404080d9206e40f40009035086201d400280df1e3240ac2e68d0120520664058801104aa001c84c874f0eae46c494d877b043a183c31e844d07ee0f6c27381630015001606c90370116000481a8431016201d40088d01205209549b180ed2086001416940ed800240d4040c58725f9001605880111a0240a412a8c3d1f8a4d8c03380070fd61f9c00282c505964774040902281bf40c421881852076242c8c4854d0ea214da06cc0011da902c675c80de801f167c7a34001800e0004058800f21424a1a000c00702320b148298001023203648188c3d1f8a0044680902904aa03b49b18719078a40e40c1903b205e46dc0ab81908233340481480ed187a3f14008825503be1d5c3bd800126c6003481e8719078a40e400383d32046060c81d8433231209fc31e86cb0c210006680902901da004412a8c3d1f8a4d8c003800f024a4a1c1628127000103b62c780de801f003c06fc00d2079003e06f8587187a3f140088d012052408c12a9363107e10ac00783c50006410c24d9039205640ec2a48433230e14dc78c875081bf408c0088d012052095461e8fc526c6019c006903d0b1e10ac00788770fd61f9c3e08005021e228206cc18120460b1445f40a988021132044c7730c2102060938120802b15942c2400d801a40b400a902e804b167c8ba819d0c6a17241bb85eb0b09005604e903926c6191421a8025010240ac38287fd011240a413b8014813b191421a8362810330f47e28435000e129c04e8081024e4a1c794409d878e0f1481990350b3e45d2044c00724921d54162811d20460b2c818827906b6206a012cc3d1f8a191421a809104e64bbc5b280750006408c81a80ed20723ca424b808102d2089c81b87370bb6161c7d783b2802b01cc2d092e103e218d481590270b963c4a005cb6f2049001e7538ea5006607e481a8015204a037406f8007084210ac2148423207a40ec81b84fb22f2176433d86d722e1001e04e903b01b200940a1902903f240d4003902304b6022408c80a9207a163c005903104e240ac84c87570f263d6c2ce903722da40ca08cc0bd004a050c814809d207607e481a80072046031c0559363205a094c1368267023240f481587330b1e0ec2054c025028640a4003902304b6031c13c8273206240ac0c082cb0c19022601281432052027481d8015204a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f422ebc6b90bae3f041f08faf0d720f847c98fb31eb63d74800c38b1fe23ff425382870f5e1e1c91d8cc1064a2d0a7fec69b23d13fc67f08b2d864a0c845964fe1962e0cac64f4fd78c523fa27e2c003255d3f062eb85c91f6715ac31185e69e473304491c7731971175e35c8f23124619f48f385d70d913ebe65a8f9d864a2cda491cf2312453e4e65d8f73864a2cf2491c5c90d42248a7aeccb7064a2ce27adcccb197d3cfe1908d149e5f0c8468e4f298bde46aa793c32719753c8e13886b91e461b0c2f7918125e53c8e35c8831235619842ef86230b913c4e22085369e0335d48f98da48bb3141c29586750cd213f42ec8e689ddf1a6c23086811fd20b9c46885d91c0219ea768ca2103622a322d8c0030b613b26001852b114a3b44734c52b0db9398e001920a9c87142c40247518ea2390a6c9cef7131133ce65c84ad196d33b6311919899d30e442d34ce18ad617bc2f3873f1f6533462af8e68907f098c41f438d86ca0e323ffc4bb0ffd22e60e8824e90d317b42878eb28007000c434832711712c7e29e863f15f714548d0488d911a0b02462c8c505812bd634089218a1a46aa3f5c3870ab21faa463c1ab22ad231633c854e9167142476442818c020a02446c679091921e634486010fcd12062598480815702ac03d479b8ab2115c34a838724710ade2ac83ad0aee30dc38f41518bea3aca05ccaf51ffa2bea04bc6a102ca188c8cc88c70b6901ce18586811e023b1404b8b1f1f72480c7db86790ce619b433b82ab0356129c26c82b7233e1d0c05c92f30f3602e4459807310f23fdc1a985bd1222223435588210fc64484785892080e722cc35580730c7a1724462815091671a2c34688b290f30c9c43c488d864a223215bc30b1f6e2c7c26c8097056e1e6a503c6c718290ade1858fb724060adc345868d161a0ccc52142b79d8a0c2c7db8f010cf2271c58f84a7012e06ac15b8325064e184c5038385141d0ade1928327056e283a58fc0fb1e020c04762920305562c7a666c1f1266d184e192861299970c945a04c158bbe179413992f2965309c46c94b1f840e21be09281588f4f02f4776479b864e398a04bc1871e0219b4437867901f63b141808b1f0f3612341d585091f6e072c0e480a50f4e33fc6638cd114d233a46798b29070a145c04b83cd20c11e9e07d8ec506023c043cd8b1f24063dcc60a87a696430ccc58b47a7835619e407d83ab0916129c246850903962c840e482ab199619e424584a719721e9c7914b2199762c8467647a78d161aac41087c70cee19e43d3914907520f2c1be4ccb964233b49888ce096432c846188ccb0d1a3bba590c68b26223bbc666479b860203ec7db80fb1d8a01847b98f01055630543cd8b21006e000c7914b21872a2336590833314c11e6e07d8ec500c20dfc58f8f731e0219b443781ab055619e460a8f131652233401b89c719a229a404b879a9e4722e401b4f13860203ec76292031e263c7658b833314a93c4e1bf81ab09920adc3468b05066628e258fcb1f01f63be61808fb69ddf0e1415b4b1f94be0ccc58f4c1585523c02602c0e708e52fde5fb8c1518093bb636e835289ef13dc21c837897071a2c5c14ee58a1a123a76ad14d091911f62348467006d11ae23e846a9da31b043704e87883639b26ffc6891d0d2ed65da83291bfd38e62b28e38946b0c9c1918a349d97133c25b89d89d73390470a851b1cad3aae1988c189d4f12b4936482f812220ba752c495019920fe060883e982b3e4c60a4e45a02e3912747c5190a2e361a16dc2db0c3525d639e85b4842f085c42b494383de250c075897496330c9c1998b189cc70c9450b4e61866624ea72ecff1000114a628385290a01396e36f92ad0dc126d68d380cc8ea341e46ce84b513691d063a887408b5345cc1a382eb0b51393e1c58fd304a5390e83c89db1b0a132c7074e39838e050a2b8c55922cd06a6110857103512e7e351852b0dc116762ce85b493834c6433a8eb6900312c422d8517100126fe34785190da525de439926b251525ae21a8450929f188c71e40998036026246ec8dd129e2adc0728bf48a4f149c46b47f980c21fe20f0c1e1138203ac4b54945928a38e44af494581ca039c5cf4181830226fc07380e517e506064e6894501d625da08bc181022d38fe70091db02d938e671c8a5901d224ca71cc0eb01ca262a714c1f71732091a6ffc33114dd377671b8210939f1c840f582771a0921b643684fc86730ce44e74dc799560cb45304d938cda1994339867925752da65b483230662299a6c4ccbf1ad70c9c5464d0182da140a67bc32319c1327664e8cdd97420c9c5134c9d86620c8c52d4c3d8b72390a5c1c68d0d0e32025b2c68124411e9e345845b0a2e1e9a598cd571c7d2c0e07980f9006d1c8e2b5872287c70f8c9a64ad18a0e2b4230cc5e90c312bde211924c8fdf14343f743598cc20d62169c50f05a528a635d83e080df01bc78c4a038bf648d24e3c51123710f7e28383de938704dc80a49ab85e64c7a4b8c0c125d524a614c8b308c6f10ec31b492582564b9248ac49325c524462f492d88a871aa42a148e18bea4a0a468c5091d1d18562f48614917f17a493c48a18bea3f0244dc68b0d5d21de34e8e3890a71a448ea4803803a200a2a1c6870a85213e36b9242908f0dac1ba848c908310c4946482d9af2) (ReplayFast.packedGroup 6 0x33b46614773a4fe331a3adc22b25fe09c436f47178ad64a9a04bc0971fc11b3e66283271525196e19286ce812f025c3098f1c88b30cbc5cd417599862c5c8e385bf1981025e2768459012e05d432d86e586463cea32dc09708b213b4181918b0c3a0c0c2fd81c31f6e38cc04f8ae882eb29540ba84ef86622e6a0bac67d0bf60c4465e8cbb14aa0c0c8c584a71972145c78181751d5213ba30ec14d1f6d17c66d893171b55116622c8fe08baf0cd4741455780060d1c407445989da025c6c4855708b2174e1938a9488b3025c2768d890aae0c9c54483270646025c51084590b9f1a8c2f844598d06116419385cf147a184c34683270bf60c445488a8b0ab612fc3ca45cf8d06116419385ed062228f4545868d097e1aac41087c70bba1564547894f22c633b22abccc71976116427884f797360cc452a44f191760f84616868d09e2330c67982ff2242231c90644f191760f84616868d0d0617b41888a5524fe32f490686ab01c6039c4108989239a1f8c7628515035633b47858cc089db0a8c18c437b8dfa4c84320437986562c5a151c321064e29b204bc2a30b8e025a151c09706f6357465a8d5909da344c2de82a308b2357c6b28d610ab21a242788d6309ee17fc3c4837918a50a8e47182a50546314c1f08bc689ef1f3c37a87f70fc244cc7b58213042a06ac4948b3689e335946b086891abe156422c852518a617744108d5b095a4822276c32119690dee04b85d70dca16f42768faf09da13c41bd8d711aea35bc34485570f12315415284f70ab60f443e7875b0fee1e1c2e98f7b1e16084c59c81ab1251155e6b8855b07a217fc90b87f709ee1ec43e5437b8aae36cc2ad84590716460c1bd87e10d0a1a8c37a82a518bd155e22c85571fca0dec25686a30b9e35fa2abc38b1b521dcc6c044f189e213dc2928c551aea35bc2ac8c130bba20849048961030e213a278c525071611642788dad18be15641528f9289e314942f4861708b20e2c2e78c5b054a1a3491c85570bbe0f2c6bf84ad09e2058454745cf87161564344877324720a9462b44ed9b1635b46d284590e2e368c1e885cf1b4218748cd87890cb6145462c84ed0f92208c8a845cf88b236942af86890b9e17fc3c4865b18b21e562ee8e968b9f0f443e585cf0a2a1fdc8b987cf054a316238bc5e9064a0c8c5a08bd105320bfc38b46e58bae3cfc04b85bd0dca0e2c3ca8d231a3e1dcc68b47958642175a372cf2f0bad196e6d284ad1af9175e04b8cbf196e32ec663838b08b20c6432d8cc307a2175c660919b19e6145414391e509d9196e65b852519e643146164319910e327a04bc0030cb6025c18c8d5d196a358c1908d131ab211646af855b11c61a6c19283232026176c59b8bc723160d1c2538c53054a16fc6b086971f6e1bd407191ba8cb7025c18c86e50f2a196c6b48d8f0ab60c941908323167a34645e683032316129c72780e31f6d1ec63e78515054a45cc62a465b86321e543d8865b012e3ecc37247b1812e0c64372832715211e5604b83191ad61b966618cbf196e32ec32dc38b07a21f148828ef08633025c18c8d5d1aca32d46b18d591abe11642ad88e306420c8c6898bc707c2314c34685dd17890f8600186a30b510de615280428633025c1bc8cb7000635a46b88d6d1aea0f441f08d6f0d420c8468a88e506462f242d48c55054a1a3418c84f788b6359a18cc55b07a21d6c32d87950f6239fc18c915c87c335cc80e915a86f70f441c5837a86f3025c1bc8d6b07160f846c88d8f23061fa43d180df1af10f8604b85c906f235ac193838b0d422a441e8837b8f8a2bec7784379998632fc65d8cc708b233cc7f241ff86063d6a04bc6b906f6198c33586750cf2025c49181ff262e188c4a7872319c230e421e887683ff405404b83791f660dec33a809712460f8436385e50122177c31483791ad6332c1bc8f9d03fd0f8604b83791eba025c1bc837b08aa1ae427b838b07c21b948008ffd1b1a129c453923a8dcb1ae41f0900103fd13de1bd809706f2198c5b84379997e3dcc65b409786f619e433a866b0cc61ae42e4862306f21c8c2da8c39012d0de633a866b06f245f427b80bd1eaa1b940f48eec96e30c947948b409503400c54049238cd60de427b8b708baf0e2c491437b8bae16fc1bd9015a01232d2809c3210646344c1818bc6a0130c9c541437b86f63f8665b8fb3864e2a121bdc5d71b123dcc1c5837b1b1a48ec19087e91a321e8c7fe84a7238a35e21bdc37b0bae36247ced0011ee60c8422c838b1f3a3ff42a885129f3b347c457855907ba087414f8c3f1f271a5c91c4f73871632ec660901324760a7c3f487a3050e129c7fe8fe107ba22ba665c0030d360c3495745d786f61b1c2e4856b0c463fbc4a7917d1eaa07a47d9851286f71ae42eb90090cfa1a6c84083ed06f619ec14f85bf199632d41f08f9c99973e4c35c8ccb19760f847b94ccb8796404c665838b0d720f847f88ffd094e13c414381610f5e1e1c91d8a8e99971ae41f08ccaa027116465f8cc10716156491d92390fd21a5c3d18c2d24de0a1a804c5d70b9215ac8be86231eaa07a40fd86a1012633b421c86df1f8a162a7e0ccbf198e30b465e868d10353ece00186a10a5a1b7c954858a9f5f35a46c88d8d23de1dcc6bc4f93996e3d761928f5d0bde2ce27aec6b906463acc5e44f5b8646)) (q (ReplayFast.packedGroup 6 0x180c88d87c515222a0c35d87d78a1e227a3e7c7710d1a1aac41082e309da32dc52a8cbb066622dc7c88b171312038c77c47b799920c9c54b47718f6e30b232dc1871311189e3e78a848ba7189431380be83ff25d471e409783fe171c04b430989b20c248c54097812e0f862e98cc6812f0f8432d8097064e2c8204bc1ff012e0f6c793465b87c207fc04b8a551512173e1ed861287c313b43b883e11356173c32d43e187c21b943b846599d7e24449b243e18ee21edc19384ed012e196403987711b122a2c49b83e1150d1ede1938a3c8ee329542778659197a13b404b8073131213349888cb88cb3196404b868103fe14347ef86128cb3025c34081ff0a1a3f7c78e44598cb6116215fc4d7057d18361918c2c85ef0cd43fe41ff83fe0bdc37284ee85ef07fc619422f845e04b47e341ff8f6e0c9c5ea84ed06060bdc04b860d23161354253869b131222ec65e8cb90bb60cd43eb81ff0a2a14fc3ed87710f72475c32c8f848faf32e45a28cbb0a7e116c3eb47b79b122f54276830305ee025c306918b09aa2a2c49b8a8714aa0f8454486131406114a1f0c6990a2e116c8eb87b70f8e17748a486130ab615641e58a9116062a3a0ffc4610d361a0435c8fe91dde0b9c5b881fe85ef0f8404b84ed17aa1a6c4358c5f05ee47f41a391731f96176a62fc331170d21ae34d886b147a0bdc1a385da87c3025c2768bd518be0f841938c2c87c30c0c8c591731f960f8262fc86b07c228f262bc6e509ed314e1858e8285eb1a8c17a85da9827202c1234bd598260c9c1988b9b18260c9c5ea8cc698734c0436f4bd598260c9c19984ed162e22ec1f08c2d0d1a1ab440f91f50b921a840e191b5053e2f52609cc1318671b9452a4c13952a21ac27683e1147a1a34356881f23ea295430982a50b921a845eac2ff052a070c7db85db23520cd490a821080e703ec0394bd18fd212225e3c6c7049d2f1654a8937099a2a2a119d30904652dc67008598968b32e428b8cba96833934246d06f0699073e246888d08ca118c0e781bf006d2cf614680be92c70d744b14b3b9b4a26b425d8d7c967312ec6ad4b2d8d360eba581c5ef129d116622c8b1695f742345e7459d8cea19e42ce4a6d8a523faa506cbc906622a122cbc59705811f3e3e78a948007000c76a482f800620ba23ec00308f9258e0018e5a9247000c58147fb80061fea360c0030d811c9e00187268bb7000c2ed42bf80060afa1dcc00307710576001815c84b7000c12d43d580060f520cec0030339097e001825e9223000c933437180060dc2486c00325cd23ae00193028103000c04048e9800630ca472c0031d2505be001816e91c7000c98948c780064bea461c0032551229e0019264910f000c506487d8006230a43bc003252d208e00191349037000c78c480f800621f2405c0031ced09ee001827a8fef000c48640bf800602fa01bc003006d1fa6001914c8fb30cb454547c98fea1fb22f8c32d150917662fd83108a5303ac073896289830e2c4d243199a460cb454a41ff82da11a471f41758a562b5493b8500812f07fc2e3809703fe130428585f30d723acc372817481bf037c68942098c2e14ac73485d904121a8c787891083ff025c0ff850b063205d435c87cb0c250c3e45285288547156434a920083ff1fa440582a3063205d418781ff061a462c2539009071617c46c188eb0f5e1e1c91d85bf1b5517c680187d9071614543e487f70f5e1e1c91d85bf1b2d0c3e18782a30632202c34d8175101e3bdc25390090be2360c3e48d7a8be30e2c22b88eb1fca1ebc3c385f124761f246cb93171b31203e26f8ffc861f0a8c18c880b02ea07fe0ff869b1dee0c3c1928323168218745e841ff89be07fc8c5480b85460c6404b852b0a0e1cdc001869b0a561b844529081255117c67f2923b0be11fde475853d1af50a8e1518174863305d418c85d28b5317ec8d54319898205d404b8319064a0c8c5a38a0317a90c66260831902ea025c40587f7103614544b085a88aaf1a8c2ab45a980060c94191880f10461a8c8e6868b11d216a45e54823a5d2473240dc96122e60c941918fb310361a345848a03170d206e19283270d56208437286b90d06280c51e8e43168a156c2ee84571675203e59f8a03179d202e0018319012e1304285852b114a1fdc221880f25f64aa4404880b0cd61a1437187f510463ab427e85ff0d560f2c90b9250901f000c221863f25523d9a3fbc097098205d45968a03115d130626087e99f6605d2260c31902ea0c9c54a84c10f9f12b454344c195022a0a1bccec9089a19ac56840df81be345a18ccd6b02eb05d42e3837882eb0de465b8cbf012e1ae46628319098232d4285817517361f2c1978b168f9717ec4184175996e130465a9235140617b40ba45298006142c34d852b25f6420467c852889831a6c3ca8cbd0f92129c2608d928f930e2c76b87d9101214f4882863e8f2b1a6c7644379812e0de43ca85f3246a13da3cac097197e0de46638cb7196a1e5465b838b198e14ac8cd8f228f2b32f493f84f18716206c3288653114e15da1bcccc7197e0de43ca84f7196e13c422b8cb88f2b0de465b8097196a1e548b9852b08a51f168018e9686f322bc64f80970f8a280c1bc47c5996e025c65a87950656087458b47b1898e2a023caccbf0716331c7e08c2d0a561a340238f351982) (ReplayFast.packedGroup 6 0x8745c181c30d5204c4160888d06fe4d2c1668095075104c610e8b830d5620843f185b901c6310409843a9954634a204ac6770cda1aac41386fd10421e941c2863f07920ffc2ff83a9012a38a42da4c41a29e16e4168821d0d52310491684ee98832a8c6958dad18812a8e196832114ad04c65c186ab103e47d441087e30d5204c427746578bea33c2098c65702624ac232bcadf065a3532098c657134648c40984657865a2a8c4a08aef1582459c19d86571f09393e1828fb703860a541fa8b991c9b05241084e4583ce0a341084e3f80ae0144714821097370a543e782ff038603f45cd80a31c5138c6146822a9c4f070c1fa8b99173538262fd8f070ce6320a700c5bd1c52169499a837c9737070c8b7821096c32d841f78d0d1735328e33c8e0115a926e637d8833104d266e1c38385137107ce0e18b9903e60fd2489c6830162443a46ac4b7133514e646a8ca306760c8461742358d0614e411a891284c3117c02682609bfb1aa49984dc79b8e361c2568d769b8f12dc2618dd29a7338c443a9206994f072402f82c2933b19e44e3824091b71a3469c8ca7133a236c15285dd1b7f117c1304db18a560eba120c2a90f5a09044114dad8d1a1aac6d5c8270dfa3bf26d4c10f25ee3e126d2cdcd021e27226d0c3051046368265ac2ff0cf211942318e62964f0ca45ca48cd919a0c9490742d185a2371a50ac1230f2115862b08a67064a28522b0c32706662c9a22eca9f065a349a168c321196909868fa810f1f0a0b440ca826101661d3c374856108ba1bd26d1c1c10b2d368644380311cc5090e12180a49b270bfc6c54d9182421624232854e9b1f00cc1f74d8b8d4214b47e24d7d886610d48cc43fd83923d420bbc17707f935ee7538dcf098e27626bac0e3116535be1988ac2955b2ab42398abc995b0cc45234bbd995a2ef25eacbd51a7d2eb66fe8bac995b0c8c1948cac9adb1a343448c8899570c8c1948caa9ad7007c0dc92ca997f17d465f89289ad3040c42290869acf2ee41908ba09ac31a246b04191832214647044d659aca28441938b229acb0ccc1928a6296570ccc5954d639c02343415e4b07960e0cac1908b04960f30ac1928b068b2f0aa42cb4d618d161a3463d486d8a0e21b26afccbf04913576198832314c521b6334886c9ab32d8476f4d238bf6320a425c84b243534661ca82a90f5930ee1918c3a9a27072c54e4cb19cc22542599cb3306420cac5934b3396660c946584d018bee48d2579c5071a0127f65798325064e0c8c4fe4af39a262bcc1988a009a270ccc1978a1c99f31aa41664cf3870636fa670c32b162121b633a852b10da39a2310c2e102010d2e1a586212391332e23281bc955f0c9c5574aff99962bfc1998a3299970cbc8bf41bd839a06f401b42ef854e03ec17748b98bf222e2663cf53155532fe7ec824a888b111405f48bb997622ea3b9c7730ee132f610e80a099770cb41958a0e996b0c9c53b4c5f86622982619cead1ca930b64c7832712792f561968abe978b141c3644bad9c8a389a5cdc2e708722d822f1c1a70bc52dc645992db05cd2d862308509168b3404068850285ab0b541724b378fd219ea597c32d14b52c8634086bd08c219ea58ac37f23890286050832d06660c9c58a42d5854e0b5494380cf05791eb607e87ac962f14445818489090e0e444914b038a22118c3f489230732123a547d30b09112a363438519239925d62678d8692cf4ccc4b348bb94ee0ccc597480385ca200c5df48b78206421a3dbc32314cd1e268b984410f111eb607a80368f330cc460e46e58dca28b41918a6085eb0d1c17a477386522eb23b8ccab06462eea372c32706622e9a349ceab15c1173e2e78c3e8cb72a3c1988bd28b9f0cb451e44ef859a0f8218cc319059b0b3427687710f6e196c2e786930dca0c9c65e84cd131201cc27746e58d260b3427687710f6e196c2e7868d064e129c65f850d0d020ccc1338b17198617d436486710f323cd2349c2cd09da1dc43db865b0b9e29543b98bc500e61b922e7c0970b9e0c9c04b85cf23f620a43dd8693197a0ccc58b83db15191a4e34983db16411a4e8fd881f23be32ec0c386928b9f29543d687730b9e446a3b9c187126e03b4543465b89da22dc45d8327196e1dcc263865a91772a1445d84c7030e15fa45bc7b70ee20b344ba8327059a13b43b887b712ea47ec41487bb10420b8c65f8cb706622e6c1998b170bea22dc65e8fc1196a48d4546cee1197522de0c3898901ce22dc23b8cbb0716280c65a49758d1a025c5428a8d14aa1eb430985f512ea2a2c88d84f1150648d4372497588921f1454147b7812e1eda488c123217922ee7f98a8490a720b428c851d1af50b3616683e089ef03ec8ac42cd98ae025c3db84ed0ee21a3427b807310a6184c19382a5067a2a4c7ca86fb0c06207c54891f50bde0b340eb82ff038621ae14a8c471c65214e3b884f709da01cc4c48a5506662c5c3e780e30ffe32e23edc6bb1d351f3e17f8fb68d2726244298cb889ef1a4c37284f70d270f8404b87b70ee21f3c4358327064a2a145498a8d0c4e0cf434987c51c622a0c548850b0fb521ae65f8cb714aa33cc5408333196a280c58b48338c060dea3edc6bd0d063acc72185ef166d1f3e1f087cf19e60c9c31347cf812e1edc3b8868d0f9e0cf4309832716c220cc5428a93151a))) (q (q (ReplayFast.packedGroup 6 0x220406287470e9649243b380b31bfe0a224e3c1350c99268663f8c7b05022c324cfc32917152066195832116351abe8a888270dfa4c8a2eed075026a1aac41087e30bba310c61f9197189216e461f8c4520ea1aac413878d1032312a2eec1350d5241d4355882109c21f8c2ee88d5062616e467c86af142a266669691971a791abe4cc9197133d177609a90750d56208441386fd0fc6177468b8d2d1a7e465c69e85c32646350a2eec13520ea1aac40f91df104e1e342ee89991342265c22b82c98abe010c1d68595059218ca2eec13520ea1aac40f882123be209c3c682e3021e1abc4e38457180a18cc53c90750d5620842af83ad0bba327a4e3cd311a6a098468a46af8b86043c355881f23be47d441087e30d5e18cc4e38d1f232e352a4e3c3ad19f11abe0878d2f1a6234542ad83ad0d5e36a425185ff0c0e0cd428a86e31a6d24d640f88211a6a17646a748f7903e20846988d4b0bb234fa434c32d064228e2432c3291721218e1dc8c5c903309842e18c4e8e63071c1dc46a78492093c3908c468b27386c4f883371a050cee8ef91f514f625045728ac1021e0eb425184a11b52145432a83350676226c7b38aee859b29345218261149104d605082cd0b8606342c982cd026a358435588210fc61aa427786a7172623e45c7922d08922e22353c6a9059a164c18981351ac21aac40f91f511ee1a9c0d5912119562e9c5fd8bbb066e25ba353c2970bea093c67883bf0071164e166818d08d717d40e18297049e1a042868cf123560d3c3988022859b1aa41668313103204d46b088f714fa071c35588270f1a2ef41dcc55f1bfe180443c82130b2609f412381d7188d0b3640c81c7026a1aa47de846b09c602c41ca839d0772208c24282bb041e1c7476740b1a2d20b340a18677016111ae0e38fbd0bf21a0428691ab0d4e218c1ca839d0afa0ee44118b21090611ac15d867b041e1c72431d169059a03f44464819826a3b72278cc8d1912322c1308c78848319e412044bf897e13c2401c6bd1c8500ee060803a8ee71aec434446b86de11aa39cc0971b4d157623189c6887f06843a6441d84aa1ce2012c43f00490f561538bbe87733ef41dc425d825e10720cfc25d033d05767de815c859b3ef41ea42618d2a3342101c3810aba15da09ac0ed026a040c354831309c2421c2dc884512e613bc35888210fc6465c538413581da287c07685870b7223dc457826104061ac441087e3104e16e4340850d0b7a04d2130c6b110421f8c40f8329066241d4539886310ca29dc51d8935269e156c7b582a104c2206209acbc10ee648b45da85fb235620cc51840ed91aa0bfc07682cd0d4a0a9c0f49203026a0b922b6ccc7097e12cc55342cd859a235407680731bf90b3607688d500e60b3407688d507fa3ee46d0856d00e60bfc2dc81c31f6e3c1c14a8e4f0cf20e7c7008e4c80e70bfc689807281db03b415386a511aa0bfc3c8c1e905ca4a4490140ed91aa03b42538a5f05fe1e42076ca5f11aa0bfc07685b914021a9415381e910064c1a500ca5f01da0b362dc88cd125a0b34441494b80be2ba2166c6a90aea194c166492d963229641928a0881db297c46a82ff0d52280407684e30f231e44090c589256a04823c8c92d06660c944998a390f22296a496c92d064e252c58d8791160924b64ff8a0b0f2224b2076c8d514023ee46c980ec94030bfc35282a703d2480c17280f5250d03b652f888317061aac41087e301da06ac0e58f6b119903b646a8a5f05fe0aec14f80ed0b722332076cb8314be220c46a82ff0b0e44840768333064a16f45358d390ac1220e53a8333064a2992076cb830d5620843fa881f14ea4d2c2ad8e8b009a20540768b05064e27fa076c0ed064e220c4a58dbf163503b65008a0b125a03b450c4a75964a0c9c5094a5f91aa261e14a82ff1f6e070c71f8ae911b70bfc7db80fd052a389c5cd48d5812a236c05083050d5216e40e1821d153a193426183188c8f191c59788d491b7028404a83050d5216e40e1821d153a0dec32682d10632194e98686531fb90f264c3832d064224ca04ac0a1012a41e41e445d98ab617621e4c587012a16e410e820307921aac41086a905a219348b582cc84070f24355881f23be20843fa87e305a20dec8c18f6b1d16156c1bf804d0406235452f898714de43643ff8d7511b529be61583271475261e49a8327130d297e53a8327195123563238ca484070cb41908a5f1472296c49990d9040635d43ff4095812a02822ecc45725a2432a1a8c3511fe2167626788d486a30cac196892d0976282a04ac683012a16742ec835093af275c25684c71319275e4c584bb19a516762ce89d7064e191c25d893493af261c25d8ca48b3b0cb419083ff926612ec52d43c98d161a3483a832118610d4604a86a1043a16e46d8837b05a213b41d4838506a24d2c1e88c7687532a8c650832714dd0dee1d481f3995e0c9c53d4095843a2e0c2dc86a905a20ffc04a864d261a0b3204ac21d0b721aa416683c90b720b440e185bd012a17ec8a7821d07fe2e0c355882706f617fc41087f526960dfc1a786831c1207cc10583f5042639fc1e580230886337c084866b0b390ffe1d489a31aaa32bc6a080ed189902562dc821d0d52025427783c9899e12dc323898c87530cb41908a648263133c25b89d6812b453c28685b905a2) (ReplayFast.packedGroup 6 0xa0c021868d0d5a20845b680a1060a0c4a166c6bd0d42328c33d42bf88e60dfc071835102850a0e02184d709ee143407d80b1091e0e5c43382be82ef1a0c2fa8fb703860a5c14180f72595037e2ad87e3102a3dac14f83a680fb01f469e81771a5e1a3425686ab10420b8c23980e301be010c19d88ba80fb028434686ad1042209c0bb80df0d06057403e85fb0622112467c930d1a6a20cc69b417781be057402184d701f61434244848f09ee1a341bf846308aa03ec3568f351042237c53b8d4502ee0e6458188bb037e096a0bbc7c70f4a349c1e8817722b9037e22e868d0d5a20843f187710ab60b9c16680df176d0b3634682cd0d590b9e171868d05ce2ee42398bb688bb057422e804288bf156c2bb90650de9117650f88af0d1a1ab441087e30a1a135c3b88f35245a0dfc5da84870bf619c4678431385c6074490e82c306fe038c23b864c82bb02843238313066e1a340ae81d11a761aac41082e308ba3b1c33b864d162a050a22ecd3b0d56208417180e308e619321a8c6771d8d057602180fb014202c60ae8fbd03a202c476390db073a208a189c68d066e34ec1a886ab10421f8c22e88270f1a0c4c67c893504c2235447b445d9332345a189c351066e1a3469d86ab103e477c413878d08ba352468e8d2f059212041898d4a88bb1aac40f88210bb219321a8c68d066e010c07d8d3b08ba0d4445d445d80860ee607d833a86a31aac41087e30ab63cd4373837f0356223428884ed245a0ea219dc3051f6d0cde47c88c88627145428d919b1aa10b9e1508331102a3f5453842cd90421f8c15a8f6a85030e4c41140dfa32e2eca03ecb6d05c601f46978d3d1a3a417c693407d85c61f8c03e865301bd077612082bc812b118462882e680870254021897b065a24c2021c043099e173c04ac09506a2010a0ecc939095a24ea04ac1d9012a010c19681ee83b30254021859d132d025604a8043098e133c2f880951b8a010a04ac2810086133c0ee86830d1a143416683210d5a207c8aa81d90bf246ac04a846b198a332438d8cc0859b010c26784bb1a2d0a0602184cd099e1f6402184cd099e346a101c9bb096e26920f7c93b096e24da0eec6f30086133c45741d98086133c67c41b7928607bc4e541b380ee44c20d6c4e51f0d066e3468151a61a025a09ac6b902a10436004802280fb34949168d14808f0a5c2fa86a6808704d4021804718de260c63e86ff1495011e021804716b6011c08680951ac2010c355881f23be04d45a9807d12b23584355881f23be47d408783370c66330c1d6859280fb02549188d530c660eb469040478086011c6a0832119c9011e09a8043021a02546b086ab103e47d402381cb035a1aa4270807d13460c844c9407d88ae08b4355881f23be0ac40878633142a082c10781fb02463f9c85290b5215a031401f8255033622043a3874924921c1c05983ad00f906b64e48d331b9a0cdc66c4047821a02540218135035a06cc70d8d811c260e1c02341b3826a010c0868095035a3584355882105c606cc4d88e3b13d906ce09a8043021a02540d68d610d56207c41082e3180a0cec54841ad9ac21aac40f91df23ea209c3c68de3139237346b88deb1b4a0eb43b58da9094617fc36683350a2a1b8c6fa410d91ae010e22e8b07021a06dc04a8d610d56209c3c688210fea0b8c22e81350bf2170c0d9874b008631fc0d68c7a8087010c4c08c050599010e82f84570bf21a0c2af889b04c2010c3038c65053e326c763831101c63c2464241b398b631740d6c87920fe09f41099344821b17740db80951ac21aac413878d10421f8c22e81350502077467c810d232e3382086cd610d56207c8ef88270f1a20843f1897d115a22c46348c6b18da2c2c890855b0406226c1d681b3035a182c2ca81d90e9e1ba422f810d09410a066b08cf909e24c343a541dd83860b8c3f186830d5213842fa82970d4e093c107871d03ba0a048cb897f18f23014523428198d648b44248c6283bb316c04b8c59259e181c63041b788ba04d435485dd06261ac441386fd0e6216e42e181b71342077459386b1104e1e34130886483bb316c584828118b906de2dc8d610b8615d435888270f1a071c2fc81b718fe0ee463d41b78d62209c3c68d610fa61aa427090df045a1a9c10681f7201643cc01f8195036e1d1c92481dd1086157c305889a8fa7218c62d474b98aa31a463690a318e11cc62ee86b110421f8c09a845d19f2267c8cb8b8f12fe1f7c63c46af8e42084222ec5dd08ba1cc404a874b0d5d0b2622b868d05911abe8a888270f1a0c8419586af10322ccc1308b228d5f2d0c3578b468e9717741968135138e1174398809513e2454441082e30fa617e40e586a909c2083c10581fb04921d2c1098a01158637fc5ea4a01821e0f223e9c1cb05861f4c90e49f18e62025422e8edc8e6311744e385dd22a2209c37e878d0d1a04d435484e1062627c42dc8103210e250c29882810e6225224f8c135138e1a3435484e1062627c222ec5c308ba271c3468cf9261a22ea22eca010d06271c2ee91510d1a04d435484e1038617d414b824f0b860efc38e845d0506063222ec82105c60cb467c930d157a417c22e4a01938e1a3409a86a909c20c4c2e189f1820635a4843930d0a5314a45368a208e970ac411685f9268a084c09190a5216a42b47f3819504aa)) (q (ReplayFast.packedGroup 6 0x8546e8810f18e507460e889cc82eb0bfc0ba42158462043c10a4231949e08d46474215958a08d470b41758316033c0ba8fb91b2505d627085c903962174574802100be01441dd80df8902448a067c5bf02ea085406f8303019e048403b85232182148c18185c507320a7c118810f0c2632e2118cb090462316214fc9af129a471c4d64175842a05d406f41d183a224ec193898c83a3115c7ee8c2c82eb16fc2e28303073205d40e8829f0b8a115c7ee88cc83a30b24658417586060e642df80cf024207440ba8503021e11ca0bac07702ea37bc8604215854a13dc18180df0b7e17141cc821519620a7e46691970fc21e0c11a8abf14160fec52d423581ce0c3a10ac69b0606033c7dc85db066a0e6490f85c50b7e13dc35c80df0242115c16482151fba13c461a8c8905ee2c4210ac457021e1a648588235053e3ea45308215141d0a7e3d787a90f1a47d43fe8336846b156c1c390b724720a7c11a42c988ae3f74164895713d60bdc4c7450399a60c9c55344f786060e64496447398da30bc585826105ef1f241fd41d193160c9c49c40df819e037c4d98a9318ba360c6b98fa901ce043c39d40df81be033c0e882f71586276407385c51c2a0c3e1c38fd3232d0bde06781d10606048417b830f149a043c2df8af100ee3eac573430f819e074417b8fa90f5e1e342df85c508ae3f7472b8e510d223fea17bc4570b8a3f744f740df81be0a962e2809683a3373c6fc89cb06060484638810f0b7e05d603b8ded2181037e0ba80df15860c9c67340df8606033c34d845703a20bdc526887b14ce043c34c85db054a0cd4167876f05c6037c82f8ae106be2a9217bc457019e3ea47ee87a923ea1a6c18185c51f7233f464682f70bb5074622b8995130a0a9434c8fdd13de16dc1af89f303a226f20bac303019e048455989cb18e2373c66d810f1ac642740b08dd70a0e14ac1878737210205d2145cec11b6d069e0c381a683a3157c1c188aa834f0c040e8896109ba069c145847309ee36e46c28d9d0c06146c8988f13225d13de4b084f71bbe383c22b8fdd187913de23984dd12c225ac89886030b7237ec712910d1cb111ce26e89611cca392c711851b230e44ba145cd7d08a1069e26e89610b920c0422984510bee0a0405e842f086a069c89691310b9a441a0e8c30108e63bdc308918b0f5619b40d58077057a05241458e472262403c6cd84a11b2e2a2c6cf87791b2a07441998b3e89430f1c1e2912522ee44aa145c30108e6184477b866d057a462c3d580770d0a199c14584a10a4644c407b8301038608045ac85af121e47043aa44a18c2206ac8c584a1097a12c46e58dd30c021de48e88bab08a634044ef44a1894213ce22984ed88261044418428b8602184477b866d057a052407b87ab23160a2c6db8d731d824374898428b8602049c14581c3040207c45ac8262851712f42588dce84c744c4805911321e6416413180c505162d8a239c473029a0cfa239c473060213b426b845089db053491b44d7817a0d4a239c5bf0d36461c96186dd086a18d2235c8110c8507ce0f988d687a30aec15e805d231d06ce3a081b283e707cc1e8847308d5128e6d98df309563882239c073030e11cc6c08d7109523662239c4731a8e12ac7054473974a376a235c46b07730ee4576446b88d611ca250d123040e4bf4240d00b0786449a239c3011dee19b415e80f70c22049c1ee820103e2081c0dd8b592226243c879900b20b21fc480d910688d7136c3598301029a0d8c161820106c211768c38451013a1e9a1e8c2d503e50ee61938d0a85ab261c44141ed8d3e0a9c18d830303da07c416a43a792960b0a1ccc2950f9e070c71f8ae886f7147c6da40cf86060c6c19f82a70d3e0f54067913a86e31a8c764433b899e12dc4ea433799fa098467d42c993de09844f5409588c202541b68502857f025c5ec40f981462282079c89d02b63adc07980f911c90a0603e8fbd03a2487415d80f70501010e021828390d229ba12dc4dd21e5010e021837a849b141c8d541bf8d1a1f12058c091011a093203ec1d10bf60b0403e8677217501f60e88fbd0582096c33b81d28087010c14182bf016201f425382c902bb1934256864680fb010c03e8283057e02c40ae832d064219342568a5a82bb0574253868d01f64be41bf8f351976129c2a784650cf219c433592f90d06231467c81bf06e212dc480415d894e1aa40ae8961059303ec1cb92f882bb0574196856c82bb129c34686ad103e455407d815d25f102c603e82bf01620cb419584f3096e282a058c04300fa0a0c15f833b01620c8446a8337065a0b22058c0fb01610cee14182bf094e1a3403e86ad10421f8c021833b07320cb41908a59095a0e9c54d439981f623141cc81ab1e710e9e9a18abc86770afc141807d00860cb41dc856c82ef0c140bb86731e0d0afe19d8283074e028434682be85931a34356881f23be209c3c68a5b14aa0b2453143a785a21a34356881f104219342ec8646857f1ab441082e303a2193432382bf23890e6607d92b30cf219c4335850d09ae123c4898cba86770a0c02180fb06760282173c2e7095a130c5e5435195f6132425b8bf8866f32dc25b8cd286271aa455384b70c4d0b9e5f284b7179105761bf8f3502ba4064703415d896e0572141c8e700f905766ca90490e7101f60ae807d066e) (q (ReplayFast.packedGroup 6 0x7066798de482cb1694108412d93de0e1c4e540b38afe13142678ab48103474c31c4075a4be2d54262895a80af0bfc02b4073a3f202cc12a911c80af015c039830f00ae01cc34181c100ea46f413340758382015c0f98ca703a2020418d82bb05863ee433682a900ea346409685c902ca0a2c10841658b9205940fb85d30b69020602b81c103e607440408165194e1aec34181c303763ee40968cb506da07b415e84890cda281a0f6c1f3194e070c02b81c103a2072c7dc81bb025a0db465a85c90402059435d868305721664281408182ca1aec03984e3090611fc3b98eb305860cfc3e7885d01324b240dd8201121a17246c5808106c107460f9805703a20b0c241861083a307cc65385c500ae07043ee914b013216c441a8877038608040e8836103da462c040c4d701010a2e0fb84f683e707cc02b8fb9196a0a2c164810908a50a2e02b80730c1107ce0e080570fba07cc0f6861083e7015c0e087dd00e6070c0e481bb10ae1fa40f68109031507b626a845283bb1cf47a3885483a301cc0f641c180ae07cc0e8850d03820c6c15d82c310ae19cc15480fd1d6604b40ee83911a320ee42fe41dd8382074402b82bb0cf207720e0c05703a2143434181c1264a0a6c37c889483bb155408441c183e6015c145806110ae07040f9885700ae0744145806103ba14340dd82c9025a17f41b68eb300460d7437c41dd8a1a120c15e88570ce6208c0ee8eb3072a17f2145c05703a207cc145810910ae32d2145c55503a108562d3845283a3074402b412182421d420e0c1c1072a04b20f9c05700e6236a0bac28b06f504b64118174824341e417b405780ae0bfc181820700ad033e04983e51b41029622880b7086a02ec6d040818e9a02042f34057819e07cc265842d03e60bfc0678057014a0c6c2cb83a709e200542e440a583e611cc06781cb0392070c02b845d014a114c2269189086a172421682ff06c2072c06781f3039206ec0e1843f042a025c02b8353024207b48f4861b0cd62b441ea812d1fea401c807900d0b1e0ff2096c4ed0a4604b485c9045107e4302291d059224e20fc89844eda1e604b4853445d8ee6062a21fc39f074a0db42f680bb0ade098c2f243538e7a3d1c1ac85e7087e0d8210ac4ed05fe155402b81e7a5fa037e2a380de80af10b40f982ff019e1aec2b5821508ba0aec16182110cda2ba42d281e70b42008402b851f0e7e1c5c2f385ed06c24a4c2298ca306a5147e2f78e328a07179c3a6836088bb070c0f980cf0ad61aec10a85b90b7e213c27082ff09da1dcc1cf844d0862037c22e44ed83e6062a216c2ff03e6033c14d8201074e0aec16180150cda19dc5748021085a172430884738aaa137a216cfb903ee11ca1fecdaf1afe14746c641f385fe07cc18d842d05520ee41fe81f306363ee4216882305520bfc06784ed042213c427b89cf0b9113de0f380bf06c20fa439184d689e316fc1cc44ed819e0ff40f9842d1f72208c0c384ec866f005443b88d283e7033c19b818707fa0bfc2e384dd03e603c47dc8da104be16c405d8619089513b6229864901750cde0c38337039617241fe80cf08a617b44958da10ba602ea19bc2ff066d132e2f486bb0d060c0203ec07d1cda22e2251c989064e24da240c5ef0c6e0f949a3445d99f21172005c00b0bc1098e1398222819f098c06782ff06050ee614d85bd07310bae02f83a484c7098c40980cf85d6098c06785c7109e1c74341864b060345ec0c542eb84c6033c2e384e084c70c0413182071f61098e18080cf053616f4131831b05760aa41cc4263819e0ff40e18b5903e2171c0c384dd12c20a6c180812706aa098a0f9d20303e5098e31e864504c50b567a3837c81db494425140cf819e0b5407682ff0586033c0a6861105d6220c17f829507f50bae24083b881db0d5406781cb01d90856175821483e74adc0ac40ed890207ca067c6830996033c17f8207236a0b0c339866d0cee014431040cf819e1aa4265884f0902368c07682ff0396217c5bb8fb90cda0e644b19097104e1bf427844cb89960c047d8820709970c0426582bb0cda2e0406786a9030e258427680ed1f72176c84b88270dfa0d84278c27d052a35942b086010c8113b618084cb05760aa45c080cf06ba03b41cc44cb8396120406744a1818a095414287670b1a1bac96344818d5203b42e440cf86aa033a090c121054e0f42239c8eb0e8616d222eca9506662d221fdc2c301ee0a0405188b8842b1a0c10a43e190a620b47478d9e87ab24dc199894c8517148c14543378b7e4bf40c383fd066e114c22886b7016e10bc33586670cd23684276837c87331ad41b04337866e08040a682c2866f1acc1b0814d06c61172187c81322de03f41614303a3520b0a0eec4830722077217bc2f7099612c44ed42f793ce12e470742c98a2232d42d38489072203d41208e62854b065420e932c853f104c6414235950e0c9c65c4231957e0c9c67141d180e6062a0d3c67706f905d63d682bc8203242c7a38fe8819f069c06784a7109e3c34308830302421adc8c5866d0d3a491c15e807700ba040401983bb040e05d476090c12256403c24b812d135105d60ba84a1201d05d63018ded0c0e12ac70e40cf8316033c1f082ff02ea062c06784e103a206ca10ac33f07aa1a9417041d18b72074415386a50f21074609090bd03a2) (ReplayFast.packedGroup 6 0x1444141818d02be11e407e81bb057207944b5829681fb0d3c03e8057060e462c0c6815f01fa009435c8511113e0c2414185c705760aa412083e3052e45bc0e8418d8d363f2c1d7415f804a01f4183899d0579033e02b8cbd019d040634f830701420632067c0250bda1aec03e83070b8a015c1a785c723160404253826307ba20ac6918a031f6e1f5c15482ab09be03dc0678037034e0dfc16882970bfe025c8a7863f02be20248b58aaf03e9098e03e834f060e462c2e380250d060c4413684df04c60b0a10ed1031b7107d63f1916b2476335a050c1f1260d00961958057014232f401241e58d7a2d147e8867a83870eb40fa41b584ee452c579418d804a0a9c1e882e4826b04d4178417787063c0209ac69f054e0f4489d4081801602f404040f983c6079400540a1831a0cac05092bd01e3171c22940a181e2063405080f706560dec0e18f07036a0aa407c85c881e3063405080f101f603dc195805706f608740e18f070bde19b4154882b268e00dc10f8269026a171495e817684d30d3413441358b920dec2f7832b1e0e06340508677055203c407b882b006e04d410e81c3268e1c8423f42979fd212348f341cb8bca177c3158f3c831b0a5c195805700fa462c34d81cb03190a5e10e837a81430cac02b8fb701410a0e26a918a839f363c0b641cb8a960eba0a9c153243e1b7a03ec07d00ae0c820aec021003e18ac314822307da179203ec37b00ae087402185ef069e01f42b586a10c4605740fb81fe82bb0dec0e18057043a010c2f7807d069e16f44a79335049d01f603e81cb06f6015c10e80430bde0d3c35c81c30d060a5c424824e80fb0dec03e8297039501f603e837b00ae087402185ef0386093c27883b8826b0fa431485de80fb015c1bd821d060a01f4071828307921ffc323407d80ae01f409a815d074d04d602b830506f6087402185ef105604d40e781c3058219e496b848a826b0dec0e182c10cee015c10e80430bde0d3c0e581350c2e142494a85de83971aa42e4807d86f6015c10e80430bde20ac1a786b9039601f41c9839b10463c1c10588b908363b3a03ec37b0386015c10e80430bde072c415834f00fa017c23b82bb05520aac4e7887710aa18a423fcb3d0386377445c447780ae0dec10e8043039617bc415830504160ee41108477258901f61bd8057043a010c0e58fb7041601f223bc3950f5911d672e907086a70fb4978835288e71a8c35c871923b249f21d2c02f074a4a9222ec6a906762cea216d273095a130c6c143fd888218e21fdc57119f10c462f6831087d727146ac41eb808607aa129c38b08ea094a190c3eb06420c9c53f43eb94d20cb465943d59de6205c2ef41cf8a1a073a1dcc5ef26890ea62f683d4874f19341d482d086fb1f5c050432b80ae0caa1a7c057004a0cae1828188863b104c8bd431993ee27e430189fa84db144422e41eb84da2cd201acef307fa00d40f5429d934e13044d6428d875a0a0625c912684ef41547e18b7083a307441d38277042109b6192832b196507d62ac8591186e15e20d3c679034d072e0e5801483e7167c2e441eb8ade0ee20e8c26d053906460c881f2804b10b4239837b1e0e19dc01285c30b7217e47de921d1b420db40da8855086a18e20dac47303860a042fc93471e0e0aa471883fa804b0dec0e180250c1e10b430e837a82ef0e7c2f78f070cee19cc33c8eb30a260fac16a85de814b37dc3018dfa804b0dec0528f070ce61f5c052837b085a05dc1bd8fb701c610b40e18a9d00ae0d3c1cf831908fe009402183830b923c1c154866d0ce619e47db81c308e6049c34182b10b0e07440da90e083a307ac1d881d083d7052472241b5845a0a34051822b20ba442c0228197036a1d1c3a492490e0e42645b190f903ea4042012c42d06f6070c54e8fb71e0e11cc2f7882b1b4217242f780250762093a012c5ef0cee19b433c80251c7a0dcc99f40258bde4d1c10f839f09020092052c37b1f6e038c21681c3153a3c1c1548057069e11cc1be831d014a0c6423b84f715f2070c14b84731e0e0aa47db80cf043e18540f58e4c88ef015c19c82370a72132c0218387019e11dc30a87a31052425a052c37b1e0e0df402b842d08e60aa418e81c3153a3edc071834f063211fc05284f7808613744b0853303da44da052c42d08e602941be447f867208dc29c84cb070e11dc3d787a30f0e20a435586510aed0df6216837b03863c1c154847306fa03e4229438388fe0e0c6f3437d86f6070c2f7837d052e2be412785bd09e338dc357437d885a11cc1bd85ef105636840e18a9d1e0e19dc2f786731d66144c1f585e5043e177c33c81c3073e0096012837c899708dc261853888e707247a742c38d760b0c15d80f70cf219b433b8472863b0c741f1802b110d098e0e481bb019e098c2b790a9110d098e2f68b7304c6177a1c1c383070e370223fc385070e36f2239c683019e17b460a43a995020ea222ec6bb100910fe35e8bc4885b015c0c443fd863e47ac77980bd0bc50f5635d8c82877317a445f85de874f0a74994437b80ae02821a9c6290dc50c761f1850b20e600da187cb7f1c5d0c0e46588fb11da2472005c22300150bfe1f58af285ef060c86942c98a6607b4897428b9f222b3a0c8c1911c6a145c70f41f3832239220f6cd57063a2cc428b8e2483a3091c12785ef2575))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c01282ff0662212c57f8aa50d5a0a9c410830515d50aee00581bf004a303435688210fc60a4415388d705760aa2182c7e3057748b467c41bf830e06fa147c81b182506fe012800b0dca0a3c191833104c60c1448281bf14ad0a3e01282a905561ec44814241852a17bc28f8d6b1c6e0e62059c2410522061c012800b051e0c7c15380b31ac21ab441087f506120cc415d8adf15ba2a7c8678aca85770cc46b086ad10421f8c40f850d094e0aec1838f6a86130a3c18f8d610d5a20843fa800b004a0a440c382a70166235c1848c1717be433c6034309863e0a3c6b086ad104e1bf441087e306110c7e12081870dad0c464b38305920a131c161428f804a011c005884b0d5a2084147869284830a4401280470016090415383051ada1aac41386fd0d260c441988add26462b7a188c6ab104e1bf460b932311ad0c16023800b0522090415380250d62208441387e30dfa0a3c184833111ae0c1467c430985220a9c012800b11ae33e4991922d17c10c1e159845e860b4c8c9168aa085ff079477e88fc851f1f8c147833115ce0fec552428f983e0fec5f14241830e009400586b110420b8c1208845051e0cc4556428f908a25bc5f588cf17f5090601281870d622084171824106620c8c482828f14ad09061718903051e2594171828f14463ea45ee40478b7a011a08ec899017d011e148892911c2061c023811d1ee217d414d825f1ad64bfa08ec187077e17d414d80250d52111c1d880a3003a008418f8555023a0bfc004824085ff111c2fa9185048333c4427411d8e421c74678854d023a45ec7df8ed91e82090447f42fd89122a3c1d18486812b142404a42fb88c633a2178c299197d08ce28482331dbd0b461e18fa0859b3f6c36e41e586620c8c53541b586463352059c461016606d40f242c38662246a160c32318bd0a9e34082a68577250425d8ac085730aa448184bf122d0aae497832712bd0aa6511832717390a9e35d85ef1dfd0a3e1c584710f8907be3cc8ae282bb0cc452b406580ca12ec25b89b680cb25d44ee400b8392002c14a815c8017002c032828f02bb05741539079004a07bc0ae42a782ba00940c3826c852f384425984c91b0d05760ae8295052300944fe41e5816622ca0aec5b90016019414781e500ca3f242e1802502b90a3e2fc8249049e38dc179822397320842101c2af21250796179806482bb2da40f28f2b1ac903e609e8fcc8017002c12640818406133c59c400b8bd6002c33f850d1dc5002e2f5801500160a54736824e801717ac2b28015269201942e185b900160d1c5cf815c8017430c17980f90102002c111829100aa0842145c3470d46176a143c32f24c10a0e14a800884e30cf48fb426386620c8c51c40b383f22d82032c5c308a601940e482630bf238cc71b82950b721d9439085c304220c2c012867f087e02cc0db8d7b10961aac41082e304e20cc41458ab284e32fc47c88c0a816700940e482630bf238cc3b285b9052a38dc39080650506084418582130d5209c492a8dff050e0cc4059865a850f4ccc5f64271804a098c2dc81c90eca084c14a85f91c6638dc39082110616019433f843f05061ac441082e304e2235c6ff853117da3e44604406580ca170c13bc02516d101960e482630b721d942e18277004a0a1c1098065042609c6191833111fa37fc531406591ae37fc138806518210a1e0e482630bf238cc141ce6d002909de14a85b90bf219fc77f843f12421aec94480770219098e2e18263039200940f7826c84e32f4c2648c1083df09c422c8187099e07ba138c333030e4982131c02515fe16e413180251ac21aac413878d0dfa11641388277065e282c5088261142509de46b9323145d09c6199833111ae4c8c57e42638b86114c2f5867f087e170c2f5856504c6005413890c30b720202138c67f0d7617ac77f426d922e132422c42699d96360c25d89b284c7170c13183790499098e0ae867f0bd62484126c5c308a508867b18520828f0f9c16b850b0c72110439b40dd8d760f9c16b80d9044200dc23e8e731d5a03740a34243984e2d8a120c58f0a61088e8e190c3074211f417f41ff8cfe09320e4c02511dd05762f580150aca430c8e181c90c56057411183368027065420e801283eb130c14341e583ca2cac53541e5864a0c9c50c41d18a0e13fa0e4cd0510aa088c05e91d2837711ec33d40a181422d7209ad3490269069e21a84330dc506960bb9122831b1ae458e415f8ad607fa09ac62b0c5202fa080c059048503f635c81a50eb503ee1a4862e81ef17d414782711abe105c12540f588c221b416640cf8d161a346188327148502864aa84cd0966254203ecad9156a12a45624025804a16fc03e4025804a03dc06780a100fa1a7c153830705ca04ec78640cf804a03dc07a80cf020201f207ac07d0d3e0a9c18380f501f604d468840f780fa0d8c01240cf81ee033c03e8307004a1a7c153918b01fa057c26f813b2409057e03e8307054e1714341830908e604d60f882f081fb0d8c03e40f780fa0c1c01282fb09aa0bf409a4025819e01f4183802500ae0d3c35c918b0d3603f40af84df031a0f8c44b81bb034e03dc6d041bb80fa171434181bb039211f42b988230cf5069e773807c831b2d04596415f869e015c35c837d004903f603e834f0d360c1c8c585c7019e171401280570d06) (ReplayFast.packedGroup 6 0x1d7c9ae84e1109e088206dc26d068a062c05f835d05e60a14352822303d2161c19b835504220754116928f01b63fb43af87450a9e04a4427900b2226128487940db85e641448d2928701b62b442a7884f21a2421c0ef894502c207820eac2f316fa0754976801d00ba4a1c0b6875f26ba13844278f6303bd069642781a4850b09b41a2818b017e0cdc22385c884db0bcc1368284869343bc21490f4850b0cdc8f6829b0b91077e17990f3068a0d54162835d222609540ef86eb0ece0a141df88130a410a16879911304aa402c10880c5050a08b479e885125390cde94791fc866706dc46e86050a61074e28c8f4c81bb19fc2b281d301b9073628d81cc865717e40e3867f0eca21ac8d686c8864b081c2c242638b8a0b5a0e6c691200a2aec7fd40f38aca0e5c28880f3211e07343f4800304c6248a17dc2fb1382332c98c431b8a320c6a18fc51b063714f46778ef486132b8c60e80eb1bd100060008e5d047641ea0d8c1b10ef10c1e78586050fc63c12182c55114510bfe50b80e512b50ab60fc855c83530ab40d441c38362070a17bc6750cf249f2168c38705a10b9e34a9197186e3fea16fc3850f2e15c216dca35175e0cc453442d78c620cbc2d9424b9016092a130c26126450b5628d870085a312f434783ad0a36478a161c73d16f6107a130c77d04c106a60dc81a8843b087472f41bf8bda3ab41f381be857707a47f642af80ba0752147c091011a092a136c1e90d4a1f0415792868037006c1d24263872202ec1f282d4823b1fb441b811c8483143c94f83df017d088e01882ad03c634420f7c223049106fe1fe85de8347068c17b909c834705ec0bf90be833717b429a8eeb267905461688fac821b0d2446188e90cd21862023c02511de009402381510a221a0408689fd0bf646ac0f2829c83330cc4520415182a20664086857504c624140cd81e482a306642ba81ef12061a340a8810d0539066646b819913fa06fc46b81a30d1a07ba0d1c26d008e15d4356882105c6068c19883230482025a138c8030cc6198406ccead05ae20bc06c426d821a07920fac33114a1068e2fd83e710063db432e86610bca087c39341998752011a086c02503460a4437d8827008e17ec4198b6903321bec41087e303463dac0d58291008e17ec3fa88270aea0a6449492cd042617fc73f83cb19f2465c0fa810d16c907d619889028333068c14886fb104e011c2fd8833103e45540fa826d03321edc51941998bf60a641ed92cd0c0e16f40cc426d8df6068c41087e30aea33e48cb8905144907d60d182910df6209c02385fb106611245b441a3804a235c01281a303ea011c2f686bb19061bec41082e3051e0cc4191826d04e249fc546428f8df6208417186a911b20a3c546924f179e0e1c5f4428f979a45ac5f342719556033c545426d95922a2455484c922d5068e0d1804683eb011c35d85ed1906068c2ba8cf9030e07d2120ca5d019e29620fac6fb104207d4191890312ce45aa0fac68703ea0cc44a28903055622d45d141f58d0e287452e8a591f2e24ca0f7c2630481068e40186630cc20b5c75685ff1ba9011e2ba804683332b4c5248acd04e2298a023c025008d033e1c381f4808f033c023815c819f0aa4023c0470662033a07ac8351455033e06780270356303435688210fc615ec1c282be808f009c0d580f504c61a3402340f594361a3401381ab008f011c35640cf804e06ac37d804790421f8c2bd838519f1009e01288ef001606640138025008e002c07a81a301f607bc48b89fd052a314c14780970c5a466428a80cf0ed909065c28327143503d601280f48347009c00586a903460a4418582951d06172412083490bea24a46b5822a8347009402381a3122e1334123c2c30555068e01380470346009448b82470d0a3a8a123cb690d62209c41486fd0f762c7a0d1c291004e0094023800b1252025c0d186b111ae20842ad87e322ce0aa40aec32302b9068e2fa8617043e19620ccc0250dc9009e01382470332132476982ba8333009c02380250331009e12382db099212cc6ad82e7048e0b6c25984c904da0a540d184a7004e002c16f830b19f207a410883eb1c6e147c6c18d790f66413a173c00b0d52068c2e442df848e0b6c26682c305750b6e15d804706aa0cc416f42bb848e011c012835085730cc44a341a3848e09b402384a703460c2c83c41a391c238dc494829b02d6062c10883b10b7a068c16d815884db091c012804704d9091e12381e5048e009414eca37064e2ec2123d1fb10521eec01280470a8a245a0f7c0470315009e00580270582011c013835506460cc456d8905097e295a013c047004a1aa446c800b03de303c60e802723f507be0128047057106fe66e868b11520b9c355882122d6240a08ecef509261c7a05cc55920ad02ce4cd829c808f061c059804700161aa405c8047063627f207ac9ab13f902e617982951d0602e499d821081730a5471b916f0a3e091c00f92808167011c18d89fd05e624a474184471035011e0c381bf004a02cc023800b01ea02e43499153054e1ab4413881f0dfa47d415d8331127a291c55e8adf05423e1477e8335023a07ba15dc02511e5047629680fb023903d615d8331064602cc0df868105220a9c17f80f511fa098c52e83ff14b6156c91742ff801606fc5c186ad104e1bf402382bb0522)) (q (ReplayFast.packedGroup 6 0x203c01d4137917a3afc969412f86da0154444410789ce45b206ac73d21dd034e7ec802680f704bc03d80d501a600cc09d90ef1e623ccc126407b827643bc09b90ed048a43cc03d8143078e3fd40288025020e143424384630e85050e03d82391a1a433412290f300f614ec09584951d4a1cd42d187770e161344236814300f604ac7998971209a473c1d887d713c504ee12290f3026e43b41e0813a826f0914879807b02562dec877932b209a052487881371fea082c110c493047104de1108b7b21de09148798137214e125c11a422196f643bc122822121e50526122836d080245b495c89c50b8602a20a1cff50292050a126c4310b3509162aa807a8077439c01d90e8848343dc12c90e88473153487a423792e203045bc414d8c7a193c32290e921ee0964945407b80f6053403d90f312c2090487a90f3046e43b48d491a51fea429c1e38495046908de11b90ef047243cc12290f5092608d4110c3c50441091611c807b21e62584120c5c7230d08e603d814d829a137a11bc05f00f63cc479987f3046e45dc2b182e10d3a258412d4237804a25e2110d1a91fe904ee11a8497025f4694853407b80f604bc8768221117a112c75f90ef086a43d4468823704fe446411a83e109363fa4853813b09c508de87a90ef21e60f042498234844301ec70141a38f7e134a097c07b090a068a03dcf3300f604bc877829f0441088e11d824284433cc479985a70cd619e48354137826e02ba105c3c5041504be03d8f33053e04ba10bc3c5092e082e99c8970825f43cc09590ed1df60f341d991a521ea43348538495136a245203dc3f708da04ac799827f09063fd48768041029a04bc8779119071a1dd4387897100f64134062824521d104be2188216825704ac7fa820b025d085e5b284508417049c9474203804a018c091412b824e4a3c095419b8b8e138a095d0f3024e1f948b79077003a04ac0cd41e3a2de007494341e19e623ccc36441a39e623ccc44a845283374a1c8534143804a040a097d0f3024e13b4097814282eb13a40b4d2132199050e948907681b714a44d38a8501ca2f2203bc011028601dc0f180da80ef01dc2e2832081b715a42b287652502314c0c540778022348c2e280110cfe01dc06d84dc80ef16e40a185670776159433486770b8a170c00885f90cfe05d40d1807716ce221203bc54300ee010c3568827103e1bf48aa81e1199e1b440b491310c7e10b20b4c3350a2a0b14012820f03f6082c17c82ed05d2213c828909b228a05a4880911d21aa066c21480c519e9078601281e122620be417688dd2135068e0ba85b90286159c1dd857d0ad2159433481c70b86068c101827d041a082c06f86cf046a1a2c3f342038086080c8e48c3904e60fd20d1c5650cd219d433f821682eb050c2b485650cd2071c2ff81750dbe068c101421781fa1d92101d28107e9068e01281a1852a23ba0bac5b90286159c1dd857d0aca170c0ba81a1041a082c06f41a1838e17e412780110bf219fc5b3419b836e06042988dff12e5050e33f85f90022071c42c814281e7078c008c5f90ce21aec35c86670cde19cc35e85b90b86071c03b80f302ae008c008824f041a082c01c41578506055a0a9c5110005044e68383230225046e1a587890eb6054c0d0880b11c1044e0128c2082230bcc74140f38cfe161435f867a81bb08dc0238338813f14ac331865d1cd21b8413c82408003000423a405b803e044a01bc0250d764d2403182911c72221402d81c7035226ac2e2934902c60bcc06e803706de0e4c1ca84dd0016258404f40dd8522049c71c85650bd616e41ea85c30eca087c44289ab0b8a4d240b182f3058a031c08d820307ee0374079819b0816484c4b084dd017e44b40d1912721a242f4897842109d20da41eb81110b461e7a101c2911c7239b44424163804a1aec0c3806302c6085c1a3922a82c7061c17980250d76018c015816283e3171415f41e991e21b2203ec56d00f906ce0d98bad1c31051e254851b04dd037671c83930b7215942fb80dd028d078e33f80da83c3371c92d41df825e2d8a0d9cbad061d056e201840481b717dc8af40d9936e27d41d689dc80c70bcc03180d901b617140ad85c30b7206cc270884f0206078429888dd036e3d2419a822083670bcc0d980db0a1a0cac4fe41b381b6018c2e1845305e617dc4fe81c710d5056e17980db0cfe018c0ea80d9036617140ad84e1109e040c0c090868367171417984e30242027e2dc85c3013e114a06cc6a3068e080a04fc2c90366159406c406383fa018c08180db013e17140ef850d0cfe07c432f800a83bf138c17d8222813f036c179809f02b714341958262813f171427182fb0499018e06d85c505e6018c270884f210e056c06d81f1001617dc33f915f03d214c434482f30b861aac40f915503e2002c0fb81e304720a2c442809f066623740ef847d2262228c03b4239a1be444c11c894882b717140c0406385e6036c136850d0656078c0fb91ed05b20b74286867f03e2056c05380630afa0e7459b406380c6000a136c5c505e6138c09082fb1dbe155c164822383e2002a110ce8313f90786188908683bf14cc89789d317ee03a44ef8dd91c1a37820eac66b05ed074e19881d28107110404140db850a07a4136818b066e0bcc1aa835d01b60efc40991a922de02bc00e928702da) (q (ReplayFast.packedGroup 6 0x109402c8049009e0edc019804b21da0d9c382877f07ae10642738b6f21990166024804f076e008402590ed000a43c41fb83f90145013e218804880972dec024401780b201245bd80490862005c853813d123d005e87990ed009210c47988f33040e435c00b904d009e224a00bc07b20ee0324034800521e20d9c025808b00f2005c37487690e5a019a03cc00521e20d9c1fc807b20ee11bc025807d071e032409581af01de1c9403c872880fb01ec83b87850f0201e63b4872b00cf249487a814d23110126033804921de0014878807b20ee04ac03e853b0aaa43cc03c8123027a3fd410583c5209a089c995878f21da1d8c78b407980fa15540248f311e6601e403e855521e6019c02490ef027a3fd41e2823480fb019c024800521e243bc1b4807b20ee04ac8ca818b1fea050401e90f304160f148268227015a4cac3c7876121da1d8c4f4846f07ee034c2694067809243bc03d806721e6124c87a8085031e062c1e685ad1dbe462c181807d05ea001403d9077120e0494788801d219a39cc0b980a2810b43bc033822121e501e60ea807b0a9e43cc002907702560624091905123fa0cfc8669353030207644e8816113ad019e0248f3307a6050401582030311012687790a700ce012424d849721ea412c879404980f2001487890ef010a1cb494d8af709ce01240ba90f4809343bc00290f106d2108c8538079010e0ed4042872d25360f642af85cb15ee139c39981db0b0e012441790e7101a0224875816906aa17fc00290f109d61d6434b82c71ce1022622086db0c750126877800521e20da421190a700f2021c1da80850e5a4a6c1ec85cb0e66076c033807b20ee0324036808b21ee445c3058607040e435c02486e903260224866817b101a4a041aa90eb062e0d02044c00521e24a6c57b84e72425021600290f121de429c03c83690846019c03d9077019201b4045812b022a026c06692df058a43d486690eb040e435c024808507b21e74376819721ce206c73d852f2425021604787f7000a3cc42e58084810f01ec83b80c9000a43c41b4842302563cc43c5878f2536168c1ec81150136033496f85cb058a43d486690eb011e1fdc042d11709f239ec36c80fc80cf429c877800521e201ec83b812b1fea00f40428067010e089a033c08500ce01ec83b8ff5007a01e485380c9000a43c48778369084601b4045812b078a43cc04e90f7011243d40c1809b0de21cb439a819325361e4c1ec83b50b96445c3058f15018a0304874904d047e0892044cf311e66029c9389188810b019c7fa8079214e001487890ef0846126c24b90f521e6152c04683ad23120f342d6863d09ce1b2c04e808515ee43dc04487a0811b43bc00290f102560f3405384e7082a2bdc826879d0b1a25c2033c07b20ee3fd401e8079214e032400290f121de108c09590ed2232019c87a83cd09ce2bdc3ce858d00fd01e603d9077214e032400290f121de108c09583f700f243b41fc904d011a38dc88c806721ea10cc2a6827b089e3f6414940878f1e1e4c2d1870f01564a1203cd0a707ee43bc995904d010e3fd405390f5030602640618078814f153475f4099810e3fd439790f3092e01ec83b80c9000a43c4211806d011604ac9428f1524c6083404290e9089a224421a90f6810f0014878812b010e085c8794087818201ec83b80c9000a43c4211808b025615542298ebf026e43d40c18f15010b193c3228240807710f42a4844b08a20edc48591bf0a16211c014c5bb09b900160148005209a10bc203928c800b00ec0148059000a1cf488c400580f600a401d9077000a43340b980591fea43b4025812b046e0fdc09d405982aa4a3a002c085005201ec83b812b00b2429c064800521ea060c45382510e7a43bc1a4849b1e2a03040618ff500f3083487440678136126c39a8793124d016606b83d28077047c014c03b209a0164027802880b3016487a803b209a43cc1e58ff500f2031487484070132040487783c5092601ec83b812b2656009c876846f0346245202cc05900764134207840d03c1016601d904d014e01ec83b810721da012c06a90cd0196021c01d904d045a04bc010804f00b2431c7fa90d70b96019c0ce8251043e439c0cb82190eba1bb41b2809921dd04be01d80a381464132083c03b209a3cc47b084090fb63f0a06ac03b209a3cc4799842f080e035427a80a3014e008474d83ee81ab00ec96e904c807743cc049807b20ee04ac0978ff501821cf487783c512e20354866817304ba00ec08390ec81ab04bc1e580d521ea13ec1e6412f8e7a01ec0a4812f21d9052687790f302ce429c24b807b20ee0324095814902b643d48ff91890856191487b4167827a078a0adc78b16a205e440e4149924a469c48a40d59fea030403c40999e62101c8be8373086e4cd4225923f087d01e6878842f00f2112c7988f3302b501e6879807b20ee3fd401e812b00f21c1491e809921da245406a409981523fd404c90d7025618f432784490c8a43a487b80c504b24a84386876925160a24826822d1ec102662c0806100f605241cf8099106a14343f48555091105267988f330639050e286839e823f10bc200928c807701ec83b817301961c14383811f0e2600ec0b3413b80f641dc86681731fea0304876825d21e610bc946403b80f641dc0b9817f02fa43d487584391036) (ReplayFast.packedGroup 6 0xf602585bf01c61adc33682bd007a28bc1938ba8807b038c35b866b009616fc8c587ef1dbe064402c803d0112025c07283271321025e5698acd127e116c04c40898a0a1ada02cc04b0d6e19b407182bd0b7e2ff41988abe8097171c02c804b0d6e19b407182bd0cd6462c04387ef1182114a043cbe51ba61714033cdcf1b92201c19a8e8303622d3a02cc04b0d6e19b407182bd0b8e171402c806703e22f243678edf010e2f32033c6b70cda0af433585bf23160eb403387ef1dbe122c03d853317ee45dc258914280cf2fd45f8807917d501662e285c7009600f407186b70cd219ac2df918b0542016403388c10052022404ac0951bf237a413085591bea20040df8dd8812b026c0e68df11bca06fc2ac88011bad02266bb86cf1b120ad418340678b8e0164229405d9b760b7c6f240598b8a171c35b866d01c60af4335918b0a9e01640c381b701b6211404482b711b9016607186b70cd6153c2e285c70cda0af434285bf23160b4c0c3833301b621140e18948809f12d4488404b8096013c075805923162b1a02cc04f01d6012c35b866d01c60af48c585c508da2a5c3f58308809f012c35b866d01c60af48c58c030b8a07c43f58c1c8097013c02e804b0d6e19b407182bd0b8e171402c8a33144228b41c382b6809f017422b804b08da00f435b866d01c60af434285bf23160a8407580e90b8e17140c3893d0666013c2ac92aa80bb012c02e80eb01d2061c49d405d80961adc33680e3057a289c02cc0e7030e0aaa025c6b70cda038c15e804b00ba171c2e28bff046a01645fd405d809603ac2e385c5046a2af45618059870e1bda025c04b00b203ac2e385c50d9e2b5c1688ae080b300f435b866d01c60af48fe807b09520164155810f1221016628d84a908ae00f435b80e30d0a01643da849e80b3042c0ac9223059607f4879404b80b201ea01ed1fd00ba171c04a80a1012e03ac5218a4d007a0164522403d80ba171c8fe8095012e03ac5268a430b7e00f405086b70cda038c15e80670b8a012a033c68500ce28fc1698a3d038627fa04bc097012a47f40cc40a1812e02542df91fd18da03ac5244097812a16fc8fe80970662292204bc6b70cd6038c8fe8edf0fde02542e3805d0d0a01ec61d860503a6474204ac5c700ba1adc33680e3057a1a1433585bf231647f45c88b950c0a02543f78edf17ee474204ad1fd0d6e19b407182bd171647f42df86b70cda0af45c88b8d170e1fac040c5c5171d01961c3912280bb462c35b866d01c60af48fe81f5172d0166302814680972e3c0758a468017012c00581870016016402182ef11dd016602c84b7095a0c4c02e80571419016602c8aa700ba015c4828be480bb0cb45b64059898608d2025c025122e12cc64e400b801602ac0258065014636ac37d400b80961b5c253805908ba2bd4012800b0b060424772846500ba03fa02cc025094e1aa44f2896d00160cbc0e380a0809702ac36b80810096009402c868b1939016635c8d230ab601648b24081809608b436b90790a1a02042ad8047058a129c03286870df6180c83190671042207c3de87e30fea117c0c28357033e1742025c0950102012c8d180648097012c36b808120f2025428684a7012e12ec4a9927512b9025e5af86870df6180c410881f0f7a2c6c3f1831508bd025614380250aea0aac2678096810341e413b86d70a1a1a040408025235617d44fe408181023cd434380648103112405383850101012e36b80ab015a129c3548f771dbe3bec1bf809501a20484053803300ca1a1c79a833b0096002a056c0ab0d521b5c0908033094e118477d931906fe029c032930f067502ae09880a7894612ec11a40a384d2170c22e409f99260eb463f409b89620c7a04cc4b521fd023e7b588d6811b00c40158b1701c1022e0128246801727040054089908a0e141c380b3153203945ed40878a3a4c12003c625000d01ce0ca8072810b0d4c1f940358bd200d2041c1c700ee002a03fc19d0e46020a03ec9ef098a379203dc025122d01660d5802680670094295803319da01ec03e8059008501f63ca802500f62f0a019c37100fa00cc042807f0065021603d82090a56141c734866b09fa2b541a680bd0892073a03fc07b010900ce03d807d041214ac28386e10dc619ac32e861f09fa2b540b68033031a0fba03ec07f0a562c4c03e407f80f601fc042c279069901fe2958fe900fb172403d852b0a0e01f427e866b075d01f603d852b00fa39a4371866b15aa3c3c68288a7017a05b4019835f07dd01f62e1843b00fa18d42ea81fe80fb141c35e8ecf0a564b0c31581eb00f70a4403d807d15a2141c29588a5010a01fc3ed865d118d0216283809f0b5101fe283852b00f601f40e784fc80fb11a40b6407b8a56141c56a8501059a198c233916108761f6c1f740798c0a02e43be863e80d338ec7ac857080cf0e2c2ac923b0ef61f8c08e4059a2e623ba027c0db0a620eb44b4404b872a06f2024c34b088900f65268605149100ee64d8c950c023262017c2990bea1e24351834b0a4a046c1254029804a06d45f44017824e1b52002c017009201ec02783b7005e00cc014800521ea15348c4803b0b5a063c0c588e310dd00a6024804f076e0dd41de804b21da005c7fa807b078e43cc2aa884108a20eac014400580f641dc00b8ff5007a04ac03f800521e2)))) (q (q (ReplayFast.packedGroup 6 0x45808b4d16ea0bfc1c2908280033e9400080e5184901665768a171ff229a202ac127088e062a004c6451fee4d5414d800900c5013e0488093016a02dc558404b808e1b9201ec63b050500ee247805517a1003e18685c7004a003c8fe803d010200ec007918b23fa00f45cb804b171a01e45c3403d801e00f404482aa807b003c025803d0b7e462c8fe804f1806017c5ec404fa3fa16fc01e804b00760174030810f00be00ec8fe804f00f615d4093804b007a1adc33587790356116402c81230212040c834404f824e013a030c04b001e201c19e8ba080bb049c007804b007a16fc8fe85c517f601746c4405f824e0176087805e8077009402e803b001e012c01e85bf23fa2e54155810f0d9e017e1d684b925fa43242c4909480bb0094007805d11ae462c614803b00961b3c0e6818700f50176007805d004a171460c405d804a00ec007803d231630a40c3807b00be01745f1405f8fba21c45f8405d807601ec02582df0d9d00ee007802517fd003e00785c71ade018402f85c7001e1b3c01d84ab0962019a01dc00f0b8e1b3c2e280650542018402f804b0d6e19a433585bf231600ec0c38029012a0172033c187005100ee025800f0b8e1b3c1d685c500ca0a84030879b00760704893800f0b8e17148c58e570d9e017c02585bf07763d1c0c380bb1c820734729403b80be171c01d800f0b7e462c89c890b030e3ae489e406580c2171c01d800f00961adc33485bf231647f464d8c7f18e217143678c8d013e12ac1c3806905ce44e46328c971de63d1c08c40618b8e00ec35b866b00c1017e2e3803b0d6e19ac02f80618212085202fc00f0b8e171401d82b1009600f48c5805f248e040c84186cf00fa04b41c384b900cd017e158803d116d00ee2e3803b001e012c2df918b0b8a45dc6c48e15075a0a044f7805f030e3ae48c3914280bf385425881871c8100ee007803b23fa171c61d40598d6e199c02c87cb0bf6106c7194059852a1adc33585bf23fa0e7c41a8399235212247438bc680770dfc19782a10096156400786b70d0a462c191923924761f848aa91f500760cd416780590b8e343a02cc335001e1adc34286d30932171c673403b801e0ac42e38e832365003e025800f06fe00ec302805f0b8a33dc8c582b1001e016403085c500ca18f46c485bf22ee145401d804b0d6e19ac28e83ad0502278405484fc80cb145403281b30a1e050a032c2330a160e7a030c0610b8a33da030c04b00763bd441c87cd0f720184302800f0c7a1adc34285bf0b8a45dc6c48171075a075c38f8655094a447c89588252251018601d800f06fe012c37b85bf001e45dc02c804b23fa18342e2897f051a31e202fd23b0fc21f8c8aa88091231016601d804b0c0a1adc3428059041a0d8419a870280b3171400782b123fa016443781870d6e199c33e805e807718f4007803b0d6e199c279405f92f2121431e86c90826114a02cc08d229500ee02c85bf001e45dc01d863d056200f435b866b231647f40c3908700be162407f80d1224e036485e90d1021e153405481d1225e44b42748e0480b3003c15886b70cd6462c02c858100c2061c923850d0fde0bf407f82d300624bb202cc1870d6e19ac15885c50b7e462c8fe92470a1a01643f78a8f05fa0b4c8e782b101fe00ac8d480650e4207dc15c822f16be12e45a540658422110c0b7403ba3fa462c0fa400f80961adc335918b23fa003c0328c81007632446308087190e04243f58c74810f0b7c63387eb0b4e31d201dc00f231647f40328c810c7a012c35b866b0b7e18341d6803b096212ac643810918e900ee8938f4703ba00ec89840658b8a012c00791fd00ca201c19a8e83228101968fe800f195a183402583ad0c0a003c35b868523fa201c15b81c30e020cd41c3851d1d062c3c77d8b0a801f012c04b85c50d6e003c34280990136019419788070bae2d5a032c097001e012c35b86850b8a026404d863d0562462c03293050662021c28c8efb157102661508d89046a156416a851b21c620dc41e88150f76124429f4097a3163b4c2e2800f054218f4158804b0d6e19a433585bf231602641308096813314ec02586b70cd6462c70c8065042a021a032c4bd00c9025e1d684b10a764bf422991390b5a169c8a180950a2e0e1c6198e2e801f16fc00781e70b8a0a8403d82350562012c01e86b70cd604245068d890ab20ac422b825306620a8c5418ed105a62812007c6b70cd600f4050800f0132025a007c03d23fa003c8d49083210e42141e08235092e0f3c83440a1a352122a04cc04b0c0a17148c58331156e2a5c57187eb158d025e8d4908a8097012c2df8d5c809700940254059a3fa061c6c8404b8b7e171402c804b17da1adc335850d030e0bf41698ffe80b301642df918b004a308c03d851b012e305c2e08bd3183e12c4684887508d5025e2df802500f6016404b84b117a5025e01285bf00b2462c611804b17da01ec28d8fff012e14247574097804a01ec02c918b0b7e308c28d804b17da47f45c886b70cce19ac243935114520dfc2938c1e80b316fc02c404b8b7e012c02cc02517f9012e012803d0b7e462c611804b10e201ea025d1fd0b7e1adc335803d2316308c0c38a2f172211b41558103021e1f54257906d0a2a146c28e8f1100f60744604403d811200f402586b70cda038c15e85bf0a61) (ReplayFast.packedGroup 6 0x13f44b08fad1f6a3b0c21483690c8a1b7403381b303da002402d87d110421c443f1877f23060f6201fd32702a1005e00685bd25f9004e0098029001a018c33f867d0d0202047dd83c700da2582009c00d0052010c00980211ebe19fc3408e2d1f0e018c1e383c51efa3dfc1cf87f907ee112403f8f1b002e088a009c67f0cfa1a040318073002611242aa839f007e3e1a039c187028243947c3406d88920e7c7d140438052003433e8681008625840068029008619f434084dd1f0d010e33e868100da010c0c392be808719fc3408449073e018c223865d0cca19f47be83c302ee3dfc1de873d0dde1854172804280db19fc3408449073e018c01fc3c71ef900a674e803f1cde011474c8495009a2f5c0148e6a807f19f4340803f009a138474c404d8cfa1a04427403f827e3a12016c67d0d023a640268e848053052c742400d805a01f4010867f0cfa018c02285c90b0e00fc7408e991cea00a474683c11d2210c42cf85a51d4239e499782a50e9e399c94d9335089a3a541fb800d103639f2014ce751d32008474086c50cfe1a04361839f082a0fdc00d824f1cce00a443984430e2a1bac05f932f04ea39e201fc67f0cfa01f402285c90b0e018c0368431007e19fc33e807d008a17242c3806d0862223c031802d008a19fc33e807d0b92161c036859f0b4a01cc1e386610d021b0c0438f37010a4cbc99a92490bbe1c1404192a10066131425c8dd080e710c40108f6f1f7e3d0403982a50e9e3b0c94d933511ea11347da8fa107ee003440d8f5680db018c010867f0d02022403a806c805b011401640818cfa1a04026c5552339011633e8681010100b6016804d0b0e01f4010867f0d02018c04480451d3201b67b78fad07863e841cf84151d863e1c15281fb1e810116031807d004219fc34080751d023a24748825700da0f04746839f080210541fb8e951cce108c02280c30476086c0c291891d3901d603180210cfe19f434086c3078e0f147cf8f69073e10541fb824f1d7a08ec121812700e9022673a8f21078a3c92016c07d0862018c0168e75007f3c941e3888f1e3d00b602685a50b3e10c4016803f0899021e0108e81078e3d9201fc063009a161c010867f0d0200fc7408f751e5a0f1c8fc8f65249210541b582eb0e0a3ac40ef8ecc807f0fdc02686c50d8600fc16140859e6e0a9475d403f804201f40b28063266a23d401f80851e6e0f1c73c40858d8619842ef865d0dbe161c33286810d0601ac0ca932d0e9e492494d87610e0a020c7468e891d423a541b38427009e0f640638085098612dc1c78bd7008e39ac1328104810b19f434080a508de13142558e6b0632045c09c8e6e810719f434083c725423e9c26784c5014a37ca016c021009a19742cf86df0b4a161c74c8f6f1f323efc7a080c523f20a943a786eb1d864a6c99a88f51e863ed47d083f706ce109c1eb802d09ce45c47dd402980c61a040148fce809b19fc33e85c8807f00fc746804d1ce901f610280831efa3a1434087f900fa018c7bf83c5013a3e1a041ce850cfa1a0403183c71f0e02062aa84dc80fb19fc330865d0cfa333203cc67f0cfa07ca010c07d004201e42188b3c80cb1b74032407f9efa105475a40418cfa4b02010c07d0e86008436286c31e8a2d64161403f808200fc78f407d80f2193c475934080f301e4341887e80f31b0c10080b080d33e2c24d8ee880cf19fc33e81ed008e06ca032c0dd1ef1018e0128c56806f1cf43fd856b06b100a626180288067012c0e44015802a1a8431186df06b63fbc676856b01f601fc7e24015802a0c34025802505b5005600a8037004a00cc031403781e21a6c00783050a96215c7eb88c68067061c0788015030e172403381a7089500562e18015030e114a00ac08b006e170c0328453006604d4682801510aa1c842c0836d04220d7404240159a0a00dc09185650bd6009471c8015211e072c79e874d017a1b8c1f6834303f204a2032c565015e0192033cb6b021901962f5832480c71724000808a80c3230c36f404b80be009414889ab0095017e041829080bb15044df405b80b61ac400586ad0d121a2c02e83230652329498d8ce280bb1ab402d80250d62002c344868b17fa4c6c0128d6680b71ac437d8dc7004a1bec356868b18060cbc5af86b100160a9c14b4029899200a202cc04f02650156330867f266d00b6016888a809f00b4374403589aa003a016c02510b5007e7b8804e801308b41484001a466171c2238449000205ac40d82f08003000491985c302c613bc09384470892002410380af0fca009c9468ee50349002614d80010bd216f491985c3006a191422384490012084407a928d01bd00260b186bb0e42178433081e880034a8c09380010012007c0168555025100b601c8202803f4a8c0938001001200e400f82030251007e093819a801300e42de85c30012007c7fb40138d02004a00fc29b00b6040c1cc928116ca0bc41574009803e00247fb401f8d02040a009c9610359002601c85c30012004c36485f5055e00b403140138d8e0c02004c0390b7a170c14d821105ba0b6400485ab0376040a004c0391129000602a81fd000a049c1df82070b8e0a6c8b78021109a000422481210c8a138c82c90df224e444c00991308003081c09383bf11c245bc00f8229015e46a42e385c3001213bc14d802700b2)) (q (ReplayFast.packedGroup 6 0x5a004c00b005a009403d82910012008c00f8027145e08c45d481610009009e005800f005a009403d8009094e001c03b8bfa800f145c34a80070f6a4b52011c00b0522007c0128019144a2f945f5801101e61f2c03d801b18020012010c5c5001500760058019003a003a00fc00b004a007c155800d00f6004c01280191211004e005800f094e004c76b823c803f002c00c800f024e007600a84de8033002c00784d9006a062a00bc0070939002600d8008800b00145f7401580161554007400d89b6003a005c0250055001e1d68062800b12c403140018b8e0002001c5c7004a00f401880018006112400180010b8617d4013839f000a05ac2a98021041e1c22002c003053217d4223881b1abd000e02b8007000201c427285c30bea00740818edb0042000c8488411073d000e02b806300060e1c00583310009001e00385bd0086314c0008f710b8617d43608157004203dc05f844508620bc4013839f0e42258426e913921fa163c89f40078bea170c000830b1ee2155c4b084dd1f1200ec010850b004e0e7c891400180c63dc414c85f507b600340008007005e007c29982f3022216f47c683350086348c1788d6b250200dc8948041075a017400b400780020f6c02b82990bea143432b8029030e005492083bf05e600e2000c3db00ae001c28686570052061c045800106b6005601183f1085e0ab48c2400780660a642fa800702ae008469188f101ee0bc46b5822b002a135a003c045061616f40218033066a0f6c00680630b86000c7b882990bea17fc12f887d007e0064966807b05e220ec4df8213000e0e143e140458066015c045835b000100ce0b5830b0315000e00180328087000c08940418006087201ec003178500ee00182c88063000c16b402b80060b6a013c00302ed007e00181ec803b000c0c040178006383a005c00317e5001e0018dc2800b2ad4001c05f004a1b940018027008e00140d5805b10421f8c00b857a800b000c0ae80250552000e02083310006296c191804080070104002800306520c8c535804b14a5000e002804700b6208417180631c76000c0038041104e1bf4148832314ca3bf453383db120900161988040800701041918041008e016c410800b01c609ac0d580070522000c2fd8329000a32941798042800b001400580e3008e010402d88210ab609ac006881f0d16116c015400b808e016c4108041000e0ac43f1801f00820074005800705620eac46b855b00820ac464e84550082011c02d881f0d1600ae15986f4803b011c02d88210082001c15887e3011d000e003804700b62084020800300160ac43f1801d003f0dfc8c188d6803b270c288805122de0be40a7848703fa1d7a001c0030017011c02d882105c6018c00680cf120a0102001c003003a00ac0188511232600ea001c04700b620843f1800306fe460c002c041000e23f2001c04700b620841718063001a033c00380410fc60a442fd80050356014c0dc8f6b0646000c66c400585220104003800d008e17ec354801f077e2dbc17c803d008a012c0c38249173203e40058533066a4a04594832300f6064c0028e9f19d64222022c8f90081001617c800500c60b142ba8045028a1d7c15d83ab0b92112426e4045a2464344065806b024e0e041c4804f00b21cb412a875322260514859403d8562068200fc29100820ac42fd8e3311dd000e28892a50005001e0038291038a011c0d481ab00c6011c02d8821008238ac1c3837f04d6038c1918331120a21840a94007808223e435d8291000e238420b803c800f0a4414a83f5043e17ec025801f017e001c02082b116d235747f181e480870a540f74041804a23bc0128291008e012c08883350082235c0b1827100f6003474f829c8083011c148802500822da402585fb13720a72020c5fb052a0a3c1798ff7068a111201fc02511ad00f62f98020806733fc1918025183500b62aa800f0391002600485a880530024133402180121b2200dc50b0019006600485110bf605ac2de82671906135c01e4017870a018a009c38700c50036012800d06463e02006ca5d06622e8a004c01300c600640068009004219fc3408f8f1ebe096400d8f7f07823df400b8207073e18f478d83f712ee01fa00dc009001a3e3c00d80190cfe1974332867d0d021b0c21881fd25fa1cf40af89611f0603b40c385bd0b9a3d2c09e918900de0aec032401b809a006200bc00d002d0066004820f0082002410781551f0d005e004865d0cfa07f402a400d801a004e1078008801b003421a8f9a801b10d4004864500423d7c33f867d00c6113410380790b923c6c7bf81fd0b0e0014152932f1d6a01fc3ab83bf266a0d941e087931f063e1c2118549028a01a41da4009802e004c004800d08920062009d0e50025002600980630012003433f865d0cfa1a04361801b1d1a0f04748864512162584377815f0892002c1c1401b8026003433f867d0d020e7c2248960802700b400b80130033018c33f8681073e006401f401380263eb434080198cfa13742a58008802719fc34086c30d8a006c00480130a961a0433f86c30d8a006c00c80138012003421984490a6e00343228fbf001210cc32e867d0066018402486df0b1616f47a0858f0225002600686c50cfe197433e86810cc600a40318013008a005c01f837f073e100420a83f70892) (q (ReplayFast.packedGroup 2 0x8c0048001002e004407987cb00f6006c0028c03063608c2002c00b001e129c0128007000a28bc0b08ba8802f002c0008009003e003c253802517f6305c60e831f002b005403d40018522007c01280170002306200bc00b00120a4400784a7004a170400880f317fe307c61487cb00f61a5428d801b06ee) (ReplayFast.packedGroup 1 0x1c90042005400c8001004a0b0400989088003000c005801d001a114c00585bf0016003c25380250522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34175 : (runProg 6 (evenMask 217) (s34175,get4 s34175 0) p34175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h79 h80 h84 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z6832,(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4923 u78 78) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 Z1951 104),(R Z5388 u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2826,(R Z5792 u107 107),Z2826,Z2826⟩⟩,⟨⟨(R Z166 u20 20),Z4194,Z7121,(R Z166 u20 20)⟩,⟨Z1197,(R Z4990 u78 78),Z1197,Z1197⟩,⟨Z2175,(R Z5480 u107 107),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5986,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4600 u107 107),Z7629,(R Z488 u78 78)⟩,⟨Z1432,Z5206,Z1432,Z1432⟩,⟨Z2345,(R Z5576 u93 93),Z2345,Z2345⟩,⟨Z3339,Z6248,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),Z4808,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,Z5310,Z1715,Z1715⟩,⟨(R u116 Z2602 116),(R (R Z5676 u100 100) u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3632,(R Z6544 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z6880,(R u65 Z23 65)⟩,⟨Z1056,(R (R Z4940 u78 78) u100 100),Z1056,Z1056⟩,⟨Z1977,Z5410,Z1977,Z1977⟩,⟨Z2860,(R Z5812 u107 107),Z2860,Z2860⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4278 u107 107),Z7204,(R (R Z294 u72 72) u78 78)⟩,⟨(R u57 Z1239 57),(R Z5007 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R Z5510 u93 93),Z2213,Z2213⟩,⟨(R u121 Z3055 121),Z6026,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4694,(R Z7741 u28 28),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5229 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2418,(R Z5594 u100 100),Z2418,Z2418⟩,⟨Z3388,Z6374,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4833,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R (R Z5331 u93 93) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2646 116),(R Z5693 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3668,Z6614,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u78 78),Z6905,(R u1 Z39 1)⟩,⟨Z1108,(R Z4956 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5432,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5840,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4402 u93 93),(R Z7256 u28 28),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),(R (R Z5025 u78 78) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,(R (R Z5527 u93 93) u100 100),Z2255,Z2255⟩,⟨(R u126 Z3198 126),Z6080,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4747 u78 78),Z7819,(R u80 Z579 80)⟩,⟨Z1577,(R Z5252 u100 100),Z1577,Z1577⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R Z5621 u107 107),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3445,Z6434,Z3445,Z3445⟩⟩,⟨⟨Z899,Z4860,Z899,Z899⟩,⟨Z1820,Z5349,Z1820,Z1820⟩,⟨(R u116 Z2703 116),Z5741,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3729,Z6700,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4068 u78 78) u93 93),Z7013,(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R Z4973 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z5453 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),Z5869,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4456,Z7531,Z436⟩,⟨Z1389,(R Z5044 u78 78),Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5553 u93 93) u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R Z3260 u128 128),Z6172,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z609,Z4786,Z609,Z609⟩,⟨(R (R Z1654 u94 94) u128 128),Z5286,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2524 57),(R Z5658 u100 100),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,(R Z6496 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z943,Z4877,Z943,Z943⟩,⟨Z1900,Z5368,Z1900,Z1900⟩,⟨Z2767,Z5773,Z2767,Z2767⟩,⟨Z3775,(R Z6754 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3827,(R Z6842 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z1013 84),(R Z4927 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1955,Z5392,Z1955,Z1955⟩,⟨Z2837,(R Z5797 u107 107),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4214,(R Z7134 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z4994 u78 78) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2185,Z5494,Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z5994,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4614 u107 107),(R Z7651 u28 28),(R Z492 u78 78)⟩,⟨Z1436,(R Z5210 u100 100),Z1436,Z1436⟩,⟨(R u126 Z2380 126),(R Z5580 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,Z6264,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),(R (R Z4814 u93 93) u100 100),(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80)⟩,⟨Z1728,Z5316,Z1728,Z1728⟩,⟨Z2625,(R Z5680 u100 100),Z2625,Z2625⟩,⟨Z3642,(R Z6556 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z6888,(R u65 Z27 65)⟩,⟨(R Z1074 u93 93),(R Z4944 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1995 7),Z5416,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z5818,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z302 7),Z4306,Z7219,(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R Z5013 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z5514 u93 93),Z2243,Z2243⟩,⟨Z3071,Z6040,Z3071,Z3071⟩⟩,⟨⟨Z548,Z4709,(R Z7751 u28 28),Z548⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5233 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2429,Z5604,Z2429,Z2429⟩,⟨Z3418,Z6400,Z3418,Z3418⟩⟩,⟨⟨Z859,(R (R Z4840 u100 100) u107 107),Z859,Z859⟩,⟨Z1765,(R Z5335 u93 93),Z1765,Z1765⟩,⟨Z2652,(R Z5698 u100 100),Z2652,Z2652⟩,⟨Z3707,Z6628,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u100 100),Z6913,(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R Z4961 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2070 104),Z5437,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2914 104),Z5846,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4407 u93 93),Z7274,(R u1 Z389 1)⟩,⟨Z1355,(R Z5029 u78 78),Z1355,Z1355⟩,⟨Z2259,(R (R Z5531 u93 93) u100 100),Z2259,Z2259⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6108,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 Z583 80),Z4768,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1588,(R Z5256 u100 100),Z1588,Z1588⟩,⟨(R u104 Z2485 104),Z5632,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3489,Z6452,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z904 84),Z4864,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5353 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5755 u107 107),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3737,Z6719,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4074 u78 78) u100 100),(R Z7043 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5464 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z5956,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,(R (R Z4480 u100 100) u107 107),(R Z7578 u28 28),Z456⟩,⟨Z1393,(R Z5050 u78 78),Z1393,Z1393⟩,⟨Z2310,(R (R Z5557 u93 93) u107 107),Z2310,Z2310⟩,⟨Z3319,(R Z6194 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z623,(R Z4790 u107 107),Z623,Z623⟩,⟨(R u1 Z1672 1),Z5291,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z5664 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z6506,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z952 84),Z4888,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1909,Z5375,Z1909,Z1909⟩,⟨(R u126 Z2800 126),Z5778,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3782,(R Z6769 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,Z6848,(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R Z4932 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1961 104),Z5398,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2850,(R Z5801 u107 107),Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4240,Z7148,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),(R (R Z4998 u78 78) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2191,Z5498,Z2191,Z2191⟩,⟨(R u57 Z3030 57),Z6002,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z514,Z4636,(R Z7690 u28 28),Z514⟩,⟨(R u84 Z1440 84),Z5216,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2391 126),(R Z5586 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z6284,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),(R Z4821 u93 93),(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1743,Z5322,Z1743,Z1743⟩,⟨(R Z2634 u52 52),(R Z5685 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,(R Z6568 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z6892,(R u65 Z31 65)⟩,⟨(R u30 Z1078 30),(R Z4948 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5422 u93 93) u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2872,Z5828,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z315 7),Z4331,(R Z7228 u28 28),(R u7 Z315 7)⟩,⟨Z1288,(R Z5017 u78 78),Z1288,Z1288⟩,⟨Z2247,(R Z5518 u93 93),Z2247,Z2247⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6058,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4736 u78 78),(R Z7765 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5243,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2449 u79 79) u107 107),Z5612,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3427,(R Z6410 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z4845 u100 100),Z882,Z882⟩,⟨Z1788,(R Z5339 u93 93),Z1788,Z1788⟩,⟨Z2658,(R Z5702 u100 100),Z2658,Z2658⟩,⟨Z3713,Z6644,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R Z6972 u28 28),(R u65 Z63 65)⟩,⟨Z1129,(R Z4965 u78 78),Z1129,Z1129⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z5441,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u57 Z2939 57),Z5854,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4418 u93 93),(R Z7358 u28 28),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5036 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2264,(R Z5540 u93 93),Z2264,Z2264⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6130 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z588,(R Z4775 u107 107),Z588,Z588⟩,⟨(R (R Z1603 u79 79) u93 93),Z5271,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u80 Z2493 80),Z5642,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3501,Z6464,Z3501,Z3501⟩⟩,⟨⟨Z908,(R Z4868 u107 107),Z908,Z908⟩,⟨Z1879,(R Z5357 u100 100),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5759 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,Z6724,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4088 u78 78) u107 107),Z7083,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4981 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5470,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z5964,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,(R Z4556 u107 107),(R Z7591 u28 28),Z469⟩,⟨Z1424,(R Z5055 u78 78),Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5562 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z6208,Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4794,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1695 65),Z5299,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z5668 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,Z6520,Z3575,Z3575⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z4894,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1921,Z5379,Z1921,Z1921⟩,⟨(R u126 Z2809 126),Z5783,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3789,Z6795,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,Z6865,(R u65 Z19 65)⟩,⟨Z1046,(R Z4936 u78 78),Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5405,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2854,(R Z5806 u107 107),Z2854,Z2854⟩⟩,⟨⟨Z268,Z4256,Z7167,Z268⟩,⟨Z1223,(R Z5002 u78 78),Z1223,Z1223⟩,⟨Z2202,Z5505,Z2202,Z2202⟩,⟨(R u57 Z3034 57),Z6014,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4654,Z7708,Z519⟩,⟨(R u30 Z1455 30),(R Z5225 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2404,(R Z5590 u100 100),Z2404,Z2404⟩,⟨Z3382,Z6360,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5327 u93 93),Z1756,Z1756⟩,⟨(R u116 Z2640 116),(R Z5689 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3661,Z6586,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z6897,Z35⟩,⟨(R u30 Z1087 30),(R (R Z4952 u78 78) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2018 71),(R Z5427 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z5833,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4374 u93 93) u100 100),(R Z7250 u28 28),(R u71 Z328 71)⟩,⟨Z1322,(R (R Z5021 u78 78) u107 107),Z1322,Z1322⟩,⟨Z2251,(R (R (R Z5523 u93 93) u100 100) u107 107),Z2251,Z2251⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6068,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z575,(R Z4741 u78 78),Z7799,Z575⟩,⟨Z1557,(R Z5248 u100 100),Z1557,Z1557⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z5617 u107 107),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3437,Z6420,Z3437,Z3437⟩⟩,⟨⟨(R u84 Z891 84),Z4849,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R Z5343 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5707 u100 100),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3719,Z6672,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u78 78),(R Z6997 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z4969 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5448 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z5862,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u107 107),Z7494,(R u65 Z427 65)⟩,⟨Z1378,(R Z5040 u78 78),Z1378,Z1378⟩,⟨Z2284,(R Z5547 u93 93),Z2284,Z2284⟩,⟨Z3256,Z6154,Z3256,Z3256⟩⟩,⟨⟨Z596,Z4780,Z596,Z596⟩,⟨Z1637,(R Z5280 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z5653 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6480,Z3517,Z3517⟩⟩,⟨⟨(R Z938 u20 20),(R Z4873 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z5362 u100 100),Z1894,Z1894⟩,⟨Z2757,Z5767,Z2757,Z2757⟩,⟨Z3759,Z6740,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4110 u78 78),Z7099,(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R Z4986 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z5475 u107 107),Z2166,Z2166⟩,⟨(R u121 Z2963 121),Z5978,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4582,Z7597,Z481⟩,⟨(R u84 Z1428 84),Z5198,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,(R Z5571 u93 93),Z2334,Z2334⟩,⟨Z3331,Z6224,Z3331,Z3331⟩⟩,⟨⟨(R u30 Z669 30),Z4798,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1703 65),Z5303,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5672 u100 100) u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R Z6534 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z1004 84),Z4901,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z5383 u107 107),Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z5787,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,Z6818,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z6835,(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R Z4924 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1952 104),(R Z5389 u107 107),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2827,(R Z5794 u107 107),Z2827,Z2827⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4197 u93 93),(R Z7129 u28 28),(R (R Z189 u72 72) u100 100)⟩,⟨Z1198,(R (R Z4991 u78 78) u100 100),Z1198,Z1198⟩,⟨Z2177,Z5487,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5988,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4602 u107 107),(R Z7633 u28 28),(R Z489 u78 78)⟩,⟨Z1433,Z5207,Z1433,Z1433⟩,⟨Z2346,(R Z5577 u93 93),Z2346,Z2346⟩,⟨Z3341,Z6252,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),Z4809,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨Z2605,(R (R Z5677 u100 100) u107 107),Z2605,Z2605⟩,⟨Z3633,(R Z6546 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,Z6884,(R u65 Z24 65)⟩,⟨(R Z1070 u93 93),(R Z4941 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5411,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,(R Z5814 u107 107),Z2862,Z2862⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4286,Z7208,(R (R Z295 u72 72) u78 78)⟩,⟨(R u57 Z1242 57),(R Z5008 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,(R Z5511 u93 93),Z2214,Z2214⟩,⟨(R u121 Z3057 121),Z6028,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4702,(R Z7744 u28 28),(R (R Z544 u79 79) u107 107)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5230 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2423,(R Z5596 u100 100),Z2423,Z2423⟩,⟨Z3390,Z6380,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4834,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),(R Z5332 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2647 116),(R Z5694 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3670,Z6618,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,Z6906,(R u1 Z40 1)⟩,⟨Z1114,(R (R Z4957 u78 78) u107 107),Z1114,Z1114⟩,⟨(R u104 Z2058 104),Z5433,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5841,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4403 u93 93),Z7265,(R u7 Z337 7)⟩,⟨(R Z1340 u94 94),(R (R Z5026 u78 78) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2256,(R (R Z5528 u93 93) u100 100),Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6086,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z580,(R Z4748 u78 78),Z7827,Z580⟩,⟨Z1579,(R Z5253 u100 100),Z1579,Z1579⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5622 u107 107),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3446,Z6436,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z901 84),Z4861,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,Z5350,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5752,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3732,Z6708,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z87,(R Z4069 u78 78),Z7016,Z87⟩,⟨(R u7 Z1148 7),(R (R Z4974 u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5454,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z5871,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4472 u100 100),Z7532,Z440⟩,⟨Z1390,(R Z5046 u78 78),Z1390,Z1390⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z5554 u93 93) u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R Z3261 u128 128),Z6184,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z615,(R Z4787 u100 100),Z615,Z615⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5659 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,Z6500,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z945 84),Z4882,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,Z5370,Z1902,Z1902⟩,⟨Z2769,Z5775,Z2769,Z2769⟩,⟨Z3776,Z6756,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z6844 u28 28),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4928 u78 78) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1957,Z5394,Z1957,Z1957⟩,⟨Z2838,(R Z5798 u107 107),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4218 u107 107),(R Z7136 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z4995 u78 78) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2186,Z5495,Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z5996,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4630,Z7652,Z493⟩,⟨(R u84 Z1437 84),Z5212,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2382 126),(R Z5582 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z6268,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),(R Z4816 u93 93),(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80)⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨Z2626,(R Z5681 u100 100),Z2626,Z2626⟩,⟨Z3644,(R Z6558 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z6889,(R u65 Z28 65)⟩,⟨(R Z1075 u93 93),(R Z4945 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5418 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,Z5821,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z304 7),Z4308,Z7220,(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R Z5014 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z5515 u93 93),Z2244,Z2244⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6048,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4718,(R Z7753 u28 28),Z550⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5234 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2430,Z5607,Z2430,Z2430⟩,⟨Z3422,Z6404,Z3422,Z3422⟩⟩,⟨⟨Z864,(R Z4842 u100 100),Z864,Z864⟩,⟨Z1771,(R Z5336 u93 93),Z1771,Z1771⟩,⟨Z2655,(R Z5699 u100 100),Z2655,Z2655⟩,⟨Z3708,Z6632,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,Z6920,(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z4962 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z5438,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z5850,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u93 93),Z7289,(R u1 Z392 1)⟩,⟨Z1358,(R Z5030 u78 78),Z1358,Z1358⟩,⟨Z2260,(R (R Z5533 u93 93) u107 107),Z2260,Z2260⟩,⟨Z3211,Z6120,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z584 80),(R Z4770 u93 93),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1597,(R Z5257 u100 100),Z1597,Z1597⟩,⟨(R u80 Z2487 80),Z5638,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3491,(R Z6454 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z905 84),Z4865,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R (R Z5354 u100 100) u107 107),Z1871,Z1871⟩,⟨Z2719,(R Z5756 u107 107),Z2719,Z2719⟩,⟨Z3738,Z6720,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4076 u78 78) u100 100),Z7045,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4978 u78 78) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z5467,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),Z5958,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4486 u100 100),(R Z7588 u28 28),Z459⟩,⟨Z1421,(R Z5051 u78 78),Z1421,Z1421⟩,⟨Z2313,(R (R Z5558 u93 93) u107 107),Z2313,Z2313⟩,⟨Z3320,(R Z6196 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z625,Z4791,Z625,Z625⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z5665 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z6508,Z3564,Z3564⟩⟩,⟨⟨Z969,Z4889,Z969,Z969⟩,⟨Z1914,Z5376,Z1914,Z1914⟩,⟨(R u126 Z2803 126),Z5779,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3784,Z6772,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z6852,(R u1 Z16 1)⟩,⟨Z1023,(R Z4933 u78 78),Z1023,Z1023⟩,⟨(R u104 Z1962 104),Z5401,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2851,(R Z5803 u107 107),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4246,Z7151,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1215 84),(R (R Z4999 u78 78) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2194,Z5500,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z6004,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z515,Z4646,(R Z7693 u28 28),Z515⟩,⟨Z1443,Z5218,Z1443,Z1443⟩,⟨(R Z2396 u78 78),(R Z5587 u100 100),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3373,Z6292,Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z4822 u93 93),Z811,Z811⟩,⟨Z1744,Z5323,Z1744,Z1744⟩,⟨(R Z2635 u52 52),(R Z5686 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,Z6572,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z6893,(R u65 Z32 65)⟩,⟨Z1079,(R Z4949 u78 78),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5423 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2873,Z5829,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z317 7),(R Z4334 u107 107),(R Z7238 u28 28),(R u7 Z317 7)⟩,⟨(R u30 Z1293 30),(R Z5018 u78 78),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2248,(R Z5519 u93 93),Z2248,Z2248⟩,⟨(R u116 Z3105 116),Z6060,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4737 u78 78) u93 93),Z7769,(R (R Z572 u16 16) u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5244,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2450 u79 79) u107 107),Z5613,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3428,(R Z6412 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z883,(R Z4846 u100 100),Z883,Z883⟩,⟨Z1789,(R Z5340 u100 100),Z1789,Z1789⟩,⟨Z2659,(R Z5703 u100 100),Z2659,Z2659⟩,⟨Z3715,Z6652,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,Z6976,(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R Z4966 u78 78) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z5443 u100 100),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u57 Z2940 57),Z5857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4420 u93 93),(R Z7359 u28 28),(R u65 Z421 65)⟩,⟨Z1372,(R Z5037 u78 78),Z1372,Z1372⟩,⟨Z2266,(R (R Z5542 u93 93) u107 107),Z2266,Z2266⟩,⟨(R (R Z3234 u61 61) u64 64),Z6138,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z589 80),Z4776,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5273,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5643,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3503,Z6468,Z3503,Z3503⟩⟩,⟨⟨Z909,(R Z4869 u107 107),Z909,Z909⟩,⟨Z1885,(R Z5358 u100 100),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5760 u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3756,Z6727,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4094 u78 78),Z7084,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4982 u78 78) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5471,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z5968,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,Z4562,(R Z7593 u28 28),Z470⟩,⟨(R u84 Z1425 84),(R Z5194 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2323,(R Z5564 u93 93),Z2323,Z2323⟩,⟨Z3324,Z6212,Z3324,Z3324⟩⟩,⟨⟨Z657,Z4795,Z657,Z657⟩,⟨(R u65 Z1698 65),Z5300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R Z5669 u100 100),Z2556,Z2556⟩,⟨Z3579,Z6524,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z1001 84),Z4895,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1922,Z5380,Z1922,Z1922⟩,⟨(R u126 Z2812 126),Z5784,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3801,(R Z6796 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,Z6866,(R u65 Z20 65)⟩,⟨Z1047,(R Z4937 u78 78),Z1047,Z1047⟩,⟨Z1968,Z5406,Z1968,Z1968⟩,⟨Z2855,(R Z5807 u107 107),Z2855,Z2855⟩⟩,⟨⟨Z269,(R Z4259 u93 93),Z7169,Z269⟩,⟨(R u84 Z1226 84),(R (R Z5003 u78 78) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2207,Z5507,Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z6016,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z522,Z4666,Z7714,Z522⟩,⟨Z1458,(R (R Z5226 u93 93) u107 107),Z1458,Z1458⟩,⟨Z2407,(R Z5591 u100 100),Z2407,Z2407⟩,⟨Z3384,(R Z6362 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4829 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,(R (R Z5328 u93 93) u100 100),Z1757,Z1757⟩,⟨(R u116 Z2642 116),(R Z5690 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3663,Z6592,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z6898,(R u1 Z36 1)⟩,⟨Z1088,(R Z4953 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5428 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z5834,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4376 u93 93) u100 100),(R Z7251 u28 28),(R u71 Z329 71)⟩,⟨(R Z1336 u94 94),(R (R Z5022 u78 78) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,(R (R Z5524 u93 93) u100 100),Z2252,Z2252⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6070,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z576,(R (R Z4742 u78 78) u107 107),Z7800,Z576⟩,⟨Z1560,(R (R Z5249 u100 100) u107 107),Z1560,Z1560⟩,⟨Z2454,(R Z5618 u107 107),Z2454,Z2454⟩,⟨Z3439,Z6422,Z3439,Z3439⟩⟩,⟨⟨(R u84 Z892 84),(R Z4850 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5346,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2697 116),Z5714,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3722,Z6690,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u78 78),(R Z7000 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4970 u78 78) u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z5449 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5864,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4437,(R Z7502 u28 28),(R u65 Z428 65)⟩,⟨Z1384,(R Z5041 u78 78),Z1384,Z1384⟩,⟨Z2287,(R Z5548 u93 93),Z2287,Z2287⟩,⟨Z3257,Z6156,Z3257,Z3257⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨(R u80 Z1638 80),(R Z5281 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2512 57),(R (R Z5654 u100 100) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z6484,Z3519,Z3519⟩⟩,⟨⟨(R Z940 u20 20),(R Z4874 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,Z5363,Z1895,Z1895⟩,⟨Z2761,Z5770,Z2761,Z2761⟩,⟨Z3760,Z6741,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4112 u78 78),Z7107,Z163⟩,⟨Z1177,(R Z4987 u78 78),Z1177,Z1177⟩,⟨Z2169,(R Z5476 u107 107),Z2169,Z2169⟩,⟨(R u121 Z2964 121),Z5980,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z482,Z4584,Z7605,Z482⟩,⟨(R u84 Z1429 84),Z5202,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R Z5572 u93 93),Z2336,Z2336⟩,⟨Z3333,Z6232,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4800,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5305,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5673 u100 100) u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z6536 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z4903,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5384 u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z5788,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3818,(R Z6819 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z6840 u28 28),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4925 u78 78) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u104 Z1953 104),Z5390,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2830,(R Z5795 u107 107),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4200 u93 93),(R Z7130 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z4992 u78 78) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2180,Z5491,Z2180,Z2180⟩,⟨Z3018,(R Z5990 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z490,(R Z4610 u107 107),(R Z7644 u28 28),Z490⟩,⟨(R u84 Z1434 84),(R Z5208 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2347,(R Z5578 u93 93),Z2347,Z2347⟩,⟨Z3351,(R Z6256 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z4810,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z5313 u93 93),Z1724,Z1724⟩,⟨Z2611,(R (R Z5678 u100 100) u107 107),Z2611,Z2611⟩,⟨Z3639,(R Z6548 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z6885,(R u65 Z25 65)⟩,⟨Z1072,(R Z4942 u78 78),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5413,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z5816 u107 107),Z2863,Z2863⟩⟩,⟨⟨(R Z296 u72 72),Z4292,Z7211,(R Z296 u72 72)⟩,⟨(R u57 Z1248 57),(R Z5009 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R (R Z5512 u93 93) u107 107),Z2215,Z2215⟩,⟨(R u121 Z3059 121),Z6030,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4706,(R Z7747 u28 28),(R (R Z545 u79 79) u107 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5231 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2425,Z5598,Z2425,Z2425⟩,⟨Z3412,Z6386,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z854 65),(R Z4838 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z5333 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2649 116),(R Z5696 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3672,Z6620,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R Z6907 u28 28),(R u1 Z41 1)⟩,⟨Z1118,(R Z4959 u78 78),Z1118,Z1118⟩,⟨(R u104 Z2059 104),(R Z5434 u107 107),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z5842,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4405 u93 93),Z7268,(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5027 u78 78) u107 107),Z1341,Z1341⟩,⟨Z2257,(R (R Z5529 u93 93) u100 100),Z2257,Z2257⟩,⟨(R u126 Z3205 126),Z6092,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z581,(R Z4749 u78 78),Z7829,Z581⟩,⟨Z1584,(R Z5254 u100 100),Z1584,Z1584⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z5626,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3447,Z6440,Z3447,Z3447⟩⟩,⟨⟨(R u84 Z902 84),Z4862,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,Z5351,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5753 u107 107),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3733,Z6713,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4071 u78 78),Z7018,Z88⟩,⟨(R u7 Z1149 7),(R (R Z4975 u78 78) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5461,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z5872,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,(R Z4476 u100 100),Z7542,Z452⟩,⟨Z1391,(R Z5047 u78 78),Z1391,Z1391⟩,⟨(R Z2294 u100 100),(R (R Z5555 u93 93) u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3263,Z6188,Z3263,Z3263⟩⟩,⟨⟨Z620,Z4788,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z5661 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,Z6502,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z948 84),Z4883,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,(R Z5373 u107 107),Z1903,Z1903⟩,⟨Z2770,Z5776,Z2770,Z2770⟩,⟨Z3778,Z6757,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R Z6845 u28 28),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4930 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1959,Z5396,Z1959,Z1959⟩,⟨Z2839,(R Z5799 u107 107),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4230,Z7145,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R (R Z4996 u78 78) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,Z5496,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z5998,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,Z4632,Z7669,Z497⟩,⟨(R u84 Z1438 84),(R Z5213 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),(R Z5583 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z6272,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),(R (R Z4817 u93 93) u107 107),(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨Z1734,(R Z5318 u107 107),Z1734,Z1734⟩,⟨Z2631,(R Z5682 u100 100),Z2631,Z2631⟩,⟨Z3645,(R Z6560 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z6890,(R u65 Z29 65)⟩,⟨Z1076,(R Z4946 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,Z5824,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),Z4329,Z7223,(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z5015 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z5516 u93 93),Z2245,Z2245⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6052,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4734 u78 78),(R Z7755 u28 28),Z555⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5235 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2435,(R Z5608 u107 107),Z2435,Z2435⟩,⟨Z3424,Z6406,Z3424,Z3424⟩⟩,⟨⟨Z871,(R Z4843 u100 100),Z871,Z871⟩,⟨Z1773,(R Z5337 u93 93),Z1773,Z1773⟩,⟨Z2656,(R Z5700 u100 100),Z2656,Z2656⟩,⟨Z3710,Z6638,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4014 u107 107),(R Z6961 u28 28),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R Z4963 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z5439,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u104 Z2920 104),Z5851,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4414 u93 93),(R Z7322 u28 28),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5031 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5534 u93 93),Z2261,Z2261⟩,⟨Z3231,Z6126,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z585 80),(R Z4772 u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5266,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5639,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3498,(R Z6456 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z906 84),Z4866,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R Z5355 u100 100),Z1873,Z1873⟩,⟨Z2735,(R Z5757 u107 107),Z2735,Z2735⟩,⟨Z3739,(R Z6721 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4082 u78 78),Z7049,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4979 u78 78) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5468,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z5960,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,(R Z4508 u100 100),(R Z7589 u28 28),Z462⟩,⟨(R u84 Z1422 84),(R Z5052 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5560 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z6204,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4792,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5666 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6512,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z997 84),Z4890,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,Z5377,Z1919,Z1919⟩,⟨(R u126 Z2806 126),Z5780,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3786,Z6775,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z6856,(R u1 Z17 1)⟩,⟨Z1032,(R Z4934 u78 78),Z1032,Z1032⟩,⟨(R u104 Z1963 104),Z5402,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2852,(R Z5804 u107 107),Z2852,Z2852⟩⟩,⟨⟨Z247,Z4252,Z7154,Z247⟩,⟨(R u84 Z1219 84),(R (R Z5000 u78 78) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2196,Z5502,Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z6006,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z517,Z4648,(R Z7696 u28 28),Z517⟩,⟨(R u30 Z1448 30),(R Z5222 u93 93),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2401,(R Z5588 u100 100),Z2401,Z2401⟩,⟨Z3375,Z6352,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4823 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5324,Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z5687 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,Z6576,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z6894,(R u65 Z33 65)⟩,⟨(R u30 Z1081 30),(R Z4950 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5425 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2874,Z5831,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z325 71),Z4354,Z7244,(R u71 Z325 71)⟩,⟨(R u30 Z1305 30),(R Z5019 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,(R (R Z5521 u93 93) u100 100),Z2249,Z2249⟩,⟨(R u116 Z3117 116),(R Z6062 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4738 u78 78),Z7778,(R u80 Z573 80)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R Z2451 u79 79),Z5614,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3430,Z6416,Z3430,Z3430⟩⟩,⟨⟨(R Z885 u20 20),(R Z4847 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z5341,Z1791,Z1791⟩,⟨Z2665,(R Z5704 u100 100),Z2665,Z2665⟩,⟨Z3716,Z6658,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R Z6982 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5444 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z5859,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4428,Z7394,(R u65 Z422 65)⟩,⟨Z1373,(R Z5038 u78 78),Z1373,Z1373⟩,⟨Z2280,(R Z5544 u93 93),Z2280,Z2280⟩,⟨(R (R Z3235 u61 61) u64 64),Z6142,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z590 80),Z4777,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5649,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3505,Z6472,Z3505,Z3505⟩⟩,⟨⟨Z915,(R Z4870 u107 107),Z915,Z915⟩,⟨Z1888,(R Z5360 u100 100),Z1888,Z1888⟩,⟨Z2748,Z5761,Z2748,Z2748⟩,⟨Z3757,Z6731,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4096 u78 78),Z7088,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4984 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5472,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z5974,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4564,(R Z7594 u28 28),Z476⟩,⟨Z1426,Z5195,Z1426,Z1426⟩,⟨Z2330,(R Z5565 u93 93),Z2330,Z2330⟩,⟨Z3325,Z6218,Z3325,Z3325⟩⟩,⟨⟨(R u30 Z658 30),Z4796,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5670 u100 100),Z2560,Z2560⟩,⟨Z3608,Z6530,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z1002 84),Z4897,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,Z5381,Z1923,Z1923⟩,⟨(R u126 Z2813 126),Z5785,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3803,(R Z6808 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z6870,(R u65 Z21 65)⟩,⟨Z1049,(R (R Z4938 u78 78) u93 93),Z1049,Z1049⟩,⟨Z1969,Z5407,Z1969,Z1969⟩,⟨Z2856,(R Z5808 u107 107),Z2856,Z2856⟩⟩,⟨⟨Z270,(R Z4260 u93 93),(R Z7178 u28 28),Z270⟩,⟨(R Z1232 u72 72),(R Z5005 u78 78),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2210,Z5508,Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z6018,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4668,Z7729,(R Z540 u79 79)⟩,⟨Z1461,(R Z5227 u93 93),Z1461,Z1461⟩,⟨Z2413,(R Z5592 u100 100),Z2413,Z2413⟩,⟨Z3385,(R Z6364 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),Z4830,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,(R Z5329 u93 93),Z1758,Z1758⟩,⟨(R u116 Z2644 116),(R Z5691 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3665,Z6600,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z6900,(R u1 Z37 1)⟩,⟨Z1103,(R (R Z4954 u78 78) u100 100),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5429 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z5836,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4390 u93 93),(R Z7253 u28 28),(R u71 Z332 71)⟩,⟨(R Z1337 u94 94),(R (R Z5023 u78 78) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2253,(R (R Z5525 u93 93) u100 100),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6074,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4745 u78 78),Z7812,(R u80 Z577 80)⟩,⟨Z1566,(R Z5250 u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5619 u107 107),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3441,Z6424,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z894 84),Z4856,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5347,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5715,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3724,Z6692,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u78 78),Z7001,(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R Z5451 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2949 121),Z5866,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4440,Z7505,(R u65 Z430 65)⟩,⟨Z1385,(R Z5042 u78 78),Z1385,Z1385⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5550 u93 93),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3258 u128 128),Z6160,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z602,Z4783,Z602,Z602⟩,⟨(R u80 Z1640 80),(R Z5283 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2515 57),(R Z5655 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z6492,Z3521,Z3521⟩⟩,⟨⟨(R Z941 u20 20),(R Z4875 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R Z5364 u107 107),Z1897,Z1897⟩,⟨Z2764,Z5771,Z2764,Z2764⟩,⟨Z3762,Z6744,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4114 u78 78),Z7110,(R Z164 u20 20)⟩,⟨Z1182,(R Z4988 u78 78),Z1182,Z1182⟩,⟨Z2171,(R Z5477 u107 107),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5982,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,(R Z4594 u107 107),Z7608,Z486⟩,⟨Z1430,Z5203,Z1430,Z1430⟩,⟨Z2342,(R Z5574 u93 93),Z2342,Z2342⟩,⟨Z3335,Z6240,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),Z4803,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5306,Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R (R Z5674 u100 100) u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,(R Z6538 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z4921 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5385 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2821,(R Z5790 u107 107),Z2821,Z2821⟩,⟨Z3821,(R Z6829 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R Z6841 u28 28),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4926 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 Z1954 104),Z5391,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2836,(R Z5796 u107 107),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4204,(R Z7133 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1204 u20 20),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2183,Z5493,Z2183,Z2183⟩,⟨(R u57 Z3019 57),(R Z5992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4612 u107 107),(R Z7648 u28 28),(R Z491 u78 78)⟩,⟨(R u84 Z1435 84),Z5209,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),(R Z5579 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,Z6260,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z803 80),(R Z4813 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1726,(R Z5315 u100 100),Z1726,Z1726⟩,⟨Z2613,(R (R Z5679 u100 100) u107 107),Z2613,Z2613⟩,⟨Z3641,(R Z6554 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z6887,(R u65 Z26 65)⟩,⟨(R Z1073 u93 93),(R (R Z4943 u78 78) u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1993 7),Z5414,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z5817,Z2864,Z2864⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4300,(R Z7217 u28 28),(R (R Z297 u72 72) u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5012 u78 78) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R Z5513 u93 93),Z2242,Z2242⟩,⟨(R Z3069 u107 107),Z6032,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z546,Z4707,(R Z7750 u28 28),Z546⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5232 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2427,Z5602,Z2427,Z2427⟩,⟨Z3413,Z6392,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z856 65),(R Z4839 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z5334 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2651,(R Z5697 u100 100),Z2651,Z2651⟩,⟨Z3677,Z6626,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,Z6910,(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z4960 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2064 104),Z5435,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u116 Z2911 116),Z5844,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z387,(R Z4406 u93 93),Z7271,Z387⟩,⟨Z1353,(R (R Z5028 u78 78) u107 107),Z1353,Z1353⟩,⟨Z2258,(R (R Z5530 u93 93) u100 100),Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z6100,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z582,(R Z4750 u78 78),Z582,Z582⟩,⟨Z1586,(R Z5255 u100 100),Z1586,Z1586⟩,⟨(R u104 Z2482 104),Z5631,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3488,Z6448,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z903 84),Z4863,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R Z5352 u100 100),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5754 u107 107),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3735,Z6717,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4072 u78 78),Z7019,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4976 u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5463,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),Z5954,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z453,(R (R Z4478 u100 100) u107 107),(R Z7568 u28 28),Z453⟩,⟨Z1392,(R Z5048 u78 78),Z1392,Z1392⟩,⟨Z2295,(R (R Z5556 u93 93) u107 107),Z2295,Z2295⟩,⟨Z3318,Z6192,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4789,Z621,Z621⟩,⟨(R u1 Z1666 1),Z5290,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z5663 u100 100) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,Z6504,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z950 84),Z4887,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1905,Z5374,Z1905,Z1905⟩,⟨Z2771,Z5777,Z2771,Z2771⟩,⟨Z3780,Z6760,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z6847 u28 28),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4931 u78 78),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1960,Z5397,Z1960,Z1960⟩,⟨Z2848,(R Z5800 u107 107),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,Z7146,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R (R Z4997 u78 78) u100 100),Z1212,Z1212⟩,⟨Z2188,Z5497,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z6000,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z503,Z4633,(R Z7689 u28 28),Z503⟩,⟨Z1439,Z5214,Z1439,Z1439⟩,⟨(R u126 Z2388 126),(R Z5585 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z6280,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),(R Z4820 u93 93),(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80)⟩,⟨Z1737,Z5321,Z1737,Z1737⟩,⟨Z2632,(R Z5683 u100 100),Z2632,Z2632⟩,⟨Z3647,(R Z6566 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z6891 u28 28),(R u65 Z30 65)⟩,⟨Z1077,(R Z4947 u78 78),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5421 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2869,Z5827,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z314 7),Z4330,Z7227,(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5016 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,(R Z5517 u93 93),Z2246,Z2246⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6056,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4735 u78 78),(R Z7763 u28 28),Z561⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5241,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2441,Z5611,Z2441,Z2441⟩,⟨Z3425,Z6408,Z3425,Z3425⟩⟩,⟨⟨Z873,(R Z4844 u100 100),Z873,Z873⟩,⟨Z1787,(R Z5338 u93 93),Z1787,Z1787⟩,⟨Z2657,(R Z5701 u100 100),Z2657,Z2657⟩,⟨Z3712,Z6642,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,Z6964,(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z4964 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z5440,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z5852,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),Z7346,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5033 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z5538 u93 93),Z2262,Z2262⟩,⟨(R (R Z3232 u61 61) u64 64),Z6128,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z587,Z4774,Z587,Z587⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5268 u107 107),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u104 Z2491 104),Z5640,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3500,Z6460,Z3500,Z3500⟩⟩,⟨⟨Z907,Z4867,Z907,Z907⟩,⟨Z1876,(R Z5356 u100 100),Z1876,Z1876⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5758 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3752,Z6723,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4086 u78 78) u107 107),Z7060,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4980 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z5469,Z2151,Z2151⟩,⟨(R u121 Z2958 121),Z5962,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z464,(R Z4554 u107 107),(R Z7590 u28 28),Z464⟩,⟨Z1423,(R Z5053 u78 78),Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5561 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z6206,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4793,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u65 Z1694 65),Z5298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z5667 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z6518,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z998 84),Z4891,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1920,Z5378,Z1920,Z1920⟩,⟨(R u126 Z2807 126),Z5782,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3787,Z6794,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z6860,(R u1 Z18 1)⟩,⟨Z1044,(R Z4935 u78 78),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5403,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2853,(R Z5805 u107 107),Z2853,Z2853⟩⟩,⟨⟨Z267,Z4254,Z7155,Z267⟩,⟨(R u84 Z1221 84),(R (R Z5001 u78 78) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,Z5503,Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z6008,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,Z4650,Z7705,Z518⟩,⟨(R u30 Z1450 30),(R (R Z5223 u93 93) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2402,(R (R Z5589 u100 100) u107 107),Z2402,Z2402⟩,⟨Z3378,Z6356,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z817 1),(R Z4826 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5326,Z1755,Z1755⟩,⟨(R Z2638 u52 52),(R Z5688 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3658,Z6580,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z6895,(R u65 Z34 65)⟩,⟨Z1082,(R Z4951 u78 78),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5426 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2875,Z5832,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z326 71),(R Z4372 u93 93),(R Z7249 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5020 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2250,(R (R Z5522 u93 93) u100 100),Z2250,Z2250⟩,⟨(R Z3120 u128 128),(R Z6064 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z574,(R (R Z4739 u78 78) u100 100),Z7791,Z574⟩,⟨Z1554,(R Z5247 u100 100),Z1554,Z1554⟩,⟨(R (R Z2452 u79 79) u107 107),Z5616,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3434,Z6418,Z3434,Z3434⟩⟩,⟨⟨(R Z887 u20 20),(R Z4848 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5342,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2694 116),(R Z5706 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3718,Z6664,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u78 78),Z6985,(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R Z4968 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5445 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z5861,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4430,(R Z7491 u28 28),(R u65 Z424 65)⟩,⟨Z1375,(R Z5039 u78 78),Z1375,Z1375⟩,⟨Z2281,(R Z5546 u93 93),Z2281,Z2281⟩,⟨Z3254,Z6144,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z591 80),Z4778,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u30 Z1608 30),(R Z5279 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2507,Z5652,Z2507,Z2507⟩,⟨Z3506,Z6478,Z3506,Z3506⟩⟩,⟨⟨Z917,(R Z4872 u107 107),Z917,Z917⟩,⟨Z1893,(R Z5361 u100 100),Z1893,Z1893⟩,⟨Z2749,Z5765,Z2749,Z2749⟩,⟨Z3758,(R Z6738 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z156,(R Z4103 u78 78),(R Z7097 u28 28),Z156⟩,⟨(R u71 Z1174 71),(R Z4985 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5473 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z5976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4578,(R Z7596 u28 28),Z480⟩,⟨Z1427,(R Z5196 u100 100),Z1427,Z1427⟩,⟨Z2332,(R Z5567 u93 93),Z2332,Z2332⟩,⟨Z3326,Z6220,Z3326,Z3326⟩⟩,⟨⟨(R u30 Z660 30),Z4797,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1701 65),Z5302,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5671 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3609,Z6532,Z3609,Z3609⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z4899,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1924,(R Z5382 u107 107),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z5786,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,Z6814,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z6878,(R u65 Z22 65)⟩,⟨Z1053,(R Z4939 u78 78),Z1053,Z1053⟩,⟨Z1975,Z5409,Z1975,Z1975⟩,⟨Z2859,(R Z5810 u107 107),Z2859,Z2859⟩⟩,⟨⟨Z292,Z4274,Z7203,Z292⟩,⟨Z1235,(R Z5006 u78 78),Z1235,Z1235⟩,⟨Z2212,(R (R Z5509 u93 93) u100 100),Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z6020,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4693,(R Z7734 u28 28),(R (R Z541 u79 79) u107 107)⟩,⟨Z1464,(R Z5228 u93 93),Z1464,Z1464⟩,⟨Z2415,(R Z5593 u100 100),Z2415,Z2415⟩,⟨Z3386,Z6370,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),Z4832,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1759 u100 100),(R Z5330 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2645 116),(R Z5692 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3666,Z6602,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u107 107),Z6903,(R u1 Z38 1)⟩,⟨Z1105,(R Z4955 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5431 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5837,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4392 u93 93),(R Z7254 u28 28),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1338,(R (R Z5024 u78 78) u107 107),Z1338,Z1338⟩,⟨Z2254,(R (R Z5526 u93 93) u100 100),Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6076,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4746 u78 78),Z7814,(R u80 Z578 80)⟩,⟨Z1574,(R Z5251 u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5620 u107 107),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3443,Z6428,Z3443,Z3443⟩⟩,⟨⟨Z895,(R Z4859 u107 107),Z895,Z895⟩,⟨(R Z1817 u107 107),Z5348,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5740,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3725,Z6698,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4067 u78 78) u93 93),Z7012,(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5452 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2950 121),Z5868,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4448,(R Z7527 u28 28),(R u65 Z431 65)⟩,⟨Z1388,(R Z5043 u78 78),Z1388,Z1388⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5551 u93 93) u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R Z3259 u128 128),Z6168,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z606,(R Z4785 u93 93),Z606,Z606⟩,⟨(R u80 Z1649 80),(R Z5284 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2518 57),(R Z5657 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z6494 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z942 u20 20),Z4876,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z5367,Z1899,Z1899⟩,⟨Z2766,Z5772,Z2766,Z2766⟩,⟨Z3763,Z6745,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4192,Z7120,(R Z165 u20 20)⟩,⟨Z1196,(R Z4989 u78 78),Z1196,Z1196⟩,⟨Z2173,(R Z5478 u107 107),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5984,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4596 u107 107),Z7614,(R Z487 u78 78)⟩,⟨(R u84 Z1431 84),Z5205,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2344,(R Z5575 u93 93),Z2344,Z2344⟩,⟨Z3337,Z6244,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4807,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u116 Z2598 116),(R (R Z5675 u100 100) u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3620,(R Z6542 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1007 84),(R Z4922 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5387 u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2825,(R Z5791 u107 107),Z2825,Z2825⟩,⟨Z3822,Z6831,Z3822,Z3822⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34175 ok34175)
