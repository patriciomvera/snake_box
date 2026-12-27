import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s39685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 127555698065428) (lf 57349)) (node (lf 12819095707) (lf 126450682920971) (lf 7453340383171314171946) (lf 12819095707)) (node (lf 140200686117023) (lf 6040420404) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805189808295) (lf 127555160940592) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84122371432581) (lf 3441021) (lf 7969849206241004863510) (lf 84122371432581)) (node (lf 6912532515) (lf 83567984410648) (lf 8191327250706466537534) (lf 6912532515)) (node (lf 126457193447558) (lf 100062001315894) (lf 126457193447558) (lf 126457193447558)) (node (lf 892977) (lf 8191102041038283653128) (lf 892977) (lf 892977))) (node (node (lf 10805715085) (lf 6442680331) (lf 828752502127362080) (lf 10805715085)) (node (lf 3154468903) (lf 1053942375476805660) (lf 3154468903) (lf 3154468903)) (node (lf 1777875) (lf 1116998268757917760) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 6125012663782550487052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520954929301) (lf 100064887046198) (lf 7969759141945038684196) (lf 88520954929301)) (node (lf 101717107859607) (lf 9371810775139363586092) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966964382) (lf 1144042956669141068) (lf 14966964382) (lf 14966964382)) (node (lf 3162407) (lf 8191327223218675843084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204357) (lf 3318163) (lf 6051225692985136201750) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 139647037456470) (lf 7305793455477668479024) (lf 87046201075363972919820312)) (node (lf 175926222913568) (lf 125351037239348) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 6051198663690790535176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 83564762955787) (lf 8191327228716233981974) (lf 24740957921293)) (node (lf 3288637449) (lf 8486367048604578218008) (lf 8781623065464292442182) (lf 3288637449)) (node (lf 58829979623499) (lf 864793387868880954) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 1071957875511640072) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 94567328710700) (lf 7305703374689027883040) (lf 14161191059)) (node (lf 1450033) (lf 136347495497756) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 125351037075528) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 7010483400919983849484) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 102263641784378) (lf 1044942876695887908) (lf 101715631349897)) (node (lf 136902151184567) (lf 1144008871808516140) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 125351037239386) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 6125012668180596998164) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 6493992586751244533782) (lf 2483101701)) (node (lf 6644080675) (lf 126452897726560) (lf 972881985465417790) (lf 6644080675)) (node (lf 13624713411) (lf 9150422830154240180278) (lf 13624713411) (lf 13624713411)) (node (lf 7315742797) (lf 7969669054559328321544) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 83572212547608) (lf 6272631660065350516762) (lf 385035)) (node (lf 129205167022243) (lf 1026904284635775000) (lf 129205167022243) (lf 129205167022243)) (node (lf 647243) (lf 1035930175722324026) (lf 647243) (lf 647243)) (node (lf 7986798647) (lf 8781559980984648679432) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830433718291) (lf 9060286516) (lf 7969849211738563002400) (lf 47830433718291)) (node (lf 105564995960976) (lf 125351037239324) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769369) (lf 128649974775880) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 105562176667712) (lf 1044931881713664038) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 837769590141796404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 127558718603460) (lf 1144040757645852768) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 7305631310497920057364) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 828759098526138390) (lf 13221798021)) (node (lf 3557072931) (lf 774702701744455704) (lf 127556906319946) (lf 3557072931)) (node (lf 125357547602052) (lf 1144014369366540342) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438291535) (lf 7969714090555602108424) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 9328558108) (lf 909828290133966874) (lf 1433759)) (node (lf 11068532857727317475340) (lf 864785690750451740) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302231113) (lf 105558888218688) (lf 5302231113) (lf 5302231113)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 711652314142883974) (lf 837769590141796363) (lf 8191327234213792120864) (lf 711652314142883974)) (node (lf 11363716796102272647188) (lf 819749695013699628) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034767) (lf 6443188300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 891813890684928012) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 9060433992) (lf 8191246172719034187814) (lf 2214846491)) (node (lf 69823350956087) (lf 1035930175722176564) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 909811794976522266) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195205) (lf 6494019607249497178132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 7453367392674450538516) (lf 548869)) (node (lf 14966841503) (lf 136348770959436) (lf 1044946175633473578) (lf 14966841503)) (node (lf 140200551833775) (lf 128649974612020) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266164902) (lf 1071978764957499486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83572078723204) (lf 3359103) (lf 7453367393773962166294) (lf 83572078723204)) (node (lf 88859811120685952352403462) (lf 819738699897421848) (lf 1071984267414585406) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1116992771199811638) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 7453250292487068925960) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 128649974218763) (lf 1044925284241145888) (lf 11879587985)) (node (lf 7449468967) (lf 1026922976333217820) (lf 7449468967) (lf 7449468967)) (node (lf 14161584277) (lf 1026926274868412480) (lf 14161584277) (lf 14161584277)) (node (lf 140203773386943) (lf 7010456379322219577356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 1035927979182309430) (lf 7305703376888051138596) (lf 88520954929289)) (node (lf 105015642841239) (lf 94564443029548) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652943691934) (lf 128649974726742) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375401) (lf 5903633724897170210836) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335431) (lf 3440993) (lf 1044919786011836438) (lf 1335431)) (node (lf 106113677910169) (lf 9328918618) (lf 7969885249331675054128) (lf 106113677910169)) (node (lf 106115288670369) (lf 1035953265466703924) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288167125515646877738) (lf 7453151213295266594824) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42334217805837) (lf 819738704125280280) (lf 1071984264730230806) (lf 42334217805837)) (node (lf 1400875) (lf 83568924098584) (lf 1044953874362466378) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8412580091001303466042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991349) (lf 7305793433487435923464) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 94564040146955) (lf 8781442900588476366880) (lf 12013756563)) (node (lf 4362477615) (lf 125351037075484) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151174) (lf 139646433067080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 7969714092754625363980) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 102260621656075) (lf 8191327236412815376420) (lf 6789122479188201341064)) (node (lf 136352328261814) (lf 1053936877918961708) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 139646433230938) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7231817312605183361044) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 8191093041535610290198) (lf 4630618117)) (node (lf 6644129827) (lf 136347495694347) (lf 891820490707484740) (lf 6644129827)) (node (lf 14161600707) (lf 864791190053584950) (lf 14161600707) (lf 14161600707)) (node (lf 892973) (lf 6125012661583527231496) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044590002182) (lf 83571944194072) (lf 7969732114849716273178) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 1026904284635807768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 1026922976333447226) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 8781650052977196253192) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984211) (lf 9060401204) (lf 8191237162221244547104) (lf 47832446984211)) (node (lf 3959857203) (lf 1053967664244621340) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 1053968763756265544) (lf 16711884953) (lf 16711884953)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 102265185853578) (lf 105559559241739) (lf 909828290939273254) (lf 102265185853578)) (node (lf 102816351084699) (lf 100061329932340) (lf 102816351084699) (lf 102816351084699)) (node (lf 127558718357668) (lf 8634112179761805312100) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244351) (lf 1044923084412551188) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3375481) (lf 7453277321781414592534) (lf 319495)) (node (lf 6778429477) (lf 83567984214040) (lf 1071975470918910040) (lf 6778429477)) (node (lf 56630687899719) (lf 1026920777310109750) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485263) (lf 6493992579054663139336) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 102258473926667) (lf 7453367395972985421850) (lf 1187857)) (node (lf 95119232770189) (lf 1026915279751708700) (lf 95119232770189) (lf 95119232770189)) (node (lf 794703) (lf 1053947873035092032) (lf 794703) (lf 794703)) (node (lf 136905708208312) (lf 1044916486805815308) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1253401) (lf 100064618414134) (lf 1071984265401319456) (lf 1253401)) (node (lf 34638307680279) (lf 819749696624312364) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690001951) (lf 125351037239372) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 127555697999884) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 125353386082376) (lf 8781559997477323096102) (lf 2080595991)) (node (lf 34638576148511) (lf 105558217064500) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805726957799) (lf 127554355683364) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 7010555462912068419604) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 8191246162823429537812) (lf 286731)) (node (lf 53330676293663) (lf 6443155467) (lf 909828291610361904) (lf 53330676293663)) (node (lf 9371810785588751548574) (lf 6443155508) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638249700) (lf 6051162634893771505672) (lf 15638249700) (lf 15638249700))) (node (node (lf 221195) (lf 3473791) (lf 7969885235038023893014) (lf 221195)) (node (lf 819750800901554310) (lf 837753098406936600) (lf 8781541999571487998020) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1116992771199860790) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007667) (lf 7969786148149640167432) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 136348770959388) (lf 7969741125347505913888) (lf 1812111379)) (node (lf 12819243183) (lf 1035933474257109020) (lf 12819243183) (lf 12819243183)) (node (lf 1613973) (lf 1144019866924875840) (lf 1613973) (lf 1613973)) (node (lf 140203706269886) (lf 7969687071156861091852) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119307280507017) (lf 1116992772475125814) (lf 1044931881579446308) (lf 119307280507017)) (node (lf 135802505322647) (lf 94563771973676) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288929) (lf 128649974775894) (lf 6510288929) (lf 6510288929)) (node (lf 3162411) (lf 6493929535256949604372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3391845) (lf 828750302432985110) (lf 1597579)) (node (lf 105563922088088) (lf 128649974726667) (lf 8191264192615101841456) (lf 105563922088088)) (node (lf 869299194036617376) (lf 1144042956669141044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129207851638955) (lf 5682272789415183171592) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136398098442) (lf 837753097467133963) (lf 828750302701420570) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 1143997876692123672) (lf 8781650096957661364312) (lf 90067113590792198824411146)) (node (lf 128656485138570) (lf 102260621770810) (lf 128656485138570) (lf 128656485138570)) (node (lf 8523817079) (lf 1044942874816839688) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 1053936880133685292) (lf 909828290536620064) (lf 29139004497941)) (node (lf 4362477585) (lf 139646433067036) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348809) (lf 126450683002952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 6272631652368769122316) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576584) (lf 1053944576715079738) (lf 828755801064947750) (lf 7969822190145161576584)) (node (lf 136352328261784) (lf 1116987273641721900) (lf 136352328261784) (lf 136352328261784)) (node (lf 13134604257418382426180) (lf 1117019159478976602) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522869) (lf 1044919785877618708) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 7010510428015306260502) (lf 10000343173)) (node (lf 15235063971) (lf 1117018061242564708) (lf 127556503666756) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8633941017687197483062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 1044919785072312328) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 1044926383350136858) (lf 1433745)) (node (lf 26941055131661) (lf 1053925882802733080) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1053944574500356154) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 5903624713299868942348) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 84023517546404981246148614) (lf 6040223755) (lf 7969885240535582031904) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 864785690750517292) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 1144042956669141064) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7010555458514021908492) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 1144019867529101376) (lf 1071957877524906022) (lf 15944730714125)) (node (lf 102816283967642) (lf 1035927976698888244) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 9372063008604333998182) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 7305649324896429572116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3473785) (lf 891813891356016662) (lf 1368199)) (node (lf 94569074278532) (lf 1035911484024258584) (lf 7453367415764194721854) (lf 94569074278532)) (node (lf 56630687948871) (lf 1144014369366573110) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144045712696983758) (lf 7969732104954111623176) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 139277) (lf 9060286492) (lf 8191264180520473935898) (lf 139277)) (node (lf 96768634470540) (lf 5100699676) (lf 96768634470540) (lf 96768634470540)) (node (lf 794697) (lf 105559559340096) (lf 794697) (lf 794697)) (node (lf 1007707) (lf 6051207673089068548108) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768329) (lf 100064618528822) (lf 7305658340891777351716) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 837764093791649836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 139646433230924) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473693) (lf 8781532961585907662860) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 136348502523976) (lf 1071984265803972646) (lf 6375596055)) (node (lf 96114251527134608856825886) (lf 5771952180) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 135805324288167) (lf 909818392046288934) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 7969786154746709934100) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 8191327227616722354196) (lf 548899)) (node (lf 53330676293657) (lf 126453166162006) (lf 1071957878195994672) (lf 53330676293657)) (node (lf 1581121) (lf 6443188276) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 9060122635) (lf 7969903249436533407766) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8633913979596758794264) (lf 1044957172494745668) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 9150611981338590085174) (lf 5973286921) (lf 5973286921)) (node (lf 111830139851395718072385586) (lf 909828288926007304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 819749699509993516) (lf 7453250305681208459296) (lf 5570256915)) (node (lf 16040452267) (lf 6040387612) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 9371981922920320254016) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 6125039685380314759180) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394325) (lf 102263641669690) (lf 127555698196516) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 1053936877918847020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 1053967664244621398) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 7969669061156398088212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 8191075027137100775446) (lf 7158066364012550996100)) (node (lf 1335331) (lf 136348770959450) (lf 1044953872617635888) (lf 1335331)) (node (lf 5033730115) (lf 837769592289312822) (lf 5033730115) (lf 5033730115)) (node (lf 129207784521898) (lf 6272568599774962565128) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 94567463469188) (lf 83571943997464) (lf 7453205266386399789082) (lf 94567463469188)) (node (lf 102816082665643) (lf 1116976278525280280) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 102260353368122) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 1044943974328483848) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 102263641554996) (lf 1071957877122252832) (lf 10268876947)) (node (lf 106114751766673) (lf 136347495612444) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106505241) (lf 6443188296) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1144016568389681163) (lf 828759099599880230) (lf 50031738724379)) (node (lf 32439015923739) (lf 9371972904725949218860) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474425541) (lf 1053967664244621408) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 6493974571253223391252) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 12013887651) (lf 1117021359509012586) (lf 127556637884486) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927727) (lf 6493974564656153624584) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695883) (lf 94560953008139) (lf 7305703371390492999706) (lf 1695883)) (node (lf 26941055082509) (lf 9371972893730832941080) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9371972912422530613306) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 6493920523659648335884) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100615582834835) (lf 136348502523956) (lf 7969903254934091546656) (lf 100615582834835)) (node (lf 12550824083) (lf 94564442865708) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 126450683002956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 7969786150348663422988) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 5771952135) (lf 1044939578295173158) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 102259682132020) (lf 35738356244511) (lf 35738356244511)) (node (lf 65427854647335) (lf 666609718919331852) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506497) (lf 828753600833699860) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 127555698081814) (lf 1677860873)) (node (lf 1026915284114751620) (lf 7084324427007554584600) (lf 1044943977952362558) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 1035927976699150390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712428351662) (lf 828753600028393480) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288604689) (lf 5771591691) (lf 1044953871141240858) (lf 3288604689)) (node (lf 3288719403) (lf 139646432870428) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 105559156768832) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 7305586270103599759372) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 100061598367755) (lf 6494019616045590200356) (lf 48930482233365)) (node (lf 101717107957911) (lf 864785692227010604) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 1144039658134208588) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 8781541968785162420236) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 9328869452) (lf 1044931881982099498) (lf 10805829783)) (node (lf 140200686117051) (lf 126450682888244) (lf 140200686117051) (lf 140200686117051)) (node (lf 127008828350631) (lf 891809491094913072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 891813891221798932) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 7453340371076686266388) (lf 90117)) (node (lf 14966579355) (lf 128649974611979) (lf 7453367404769078444074) (lf 14966579355)) (node (lf 105015911309471) (lf 6443073588) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394310) (lf 1071953476190060592) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 684626317392527492) (lf 3473789) (lf 8191210135125922136086) (lf 684626317392527492)) (node (lf 3691372583) (lf 83568655499288) (lf 1044953873557159998) (lf 3691372583)) (node (lf 126457663250566) (lf 1026920777310224438) (lf 126457663250566) (lf 126457663250566)) (node (lf 202317522370608) (lf 1044926382142177288) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 11879456909) (lf 9328918556) (lf 7453223284083444187168) (lf 11879456909)) (node (lf 4228243499) (lf 1116992771199516700) (lf 4228243499) (lf 4228243499)) (node (lf 14564352197) (lf 1144019866924793920) (lf 14564352197) (lf 14564352197)) (node (lf 140204310388959) (lf 6272586616372495335436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84122774184073) (lf 1026920779659116598) (lf 1044928583044513828) (lf 84122774184073)) (node (lf 135802102669479) (lf 94563100852268) (lf 135802102669479) (lf 135802102669479)) (node (lf 17047478430) (lf 1144050653250650188) (lf 17047478430) (lf 17047478430)) (node (lf 3227943) (lf 1044953870201716748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3342687) (lf 6125012669280108625942) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 139646433148939) (lf 7453367408067613327408) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 126450683084852) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830516477995) (lf 6124985639985762959368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42334217707533) (lf 83572212072472) (lf 1044953870872805398) (lf 42334217707533)) (node (lf 162730942447652) (lf 8633941001194523066392) (lf 1044957172628963398) (lf 162730942447652)) (node (lf 99739700883462732043010058) (lf 864793388137316410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7453340364479616499720) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 94567328743468) (lf 7453277327278972731424) (lf 10403111059)) (node (lf 3288719405) (lf 139646433034268) (lf 3288719405) (lf 3288719405)) (node (lf 65427317907527) (lf 126450682921032) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 7231844329804901122060) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394313) (lf 102260353220619) (lf 7969885242734605287460) (lf 119307817394313)) (node (lf 136901614297241) (lf 94564443177004) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 126450683084890) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 6272586620770541846548) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 828752501456273430) (lf 4630585349)) (node (lf 2886000675) (lf 126450683084811) (lf 999903583229689918) (lf 2886000675)) (node (lf 14161584323) (lf 864791188845625398) (lf 14161584323) (lf 14161584323)) (node (lf 7315742765) (lf 8191029983444245594120) (lf 7315742765) (lf 7315742765))) (node (node (lf 385031) (lf 83571944144920) (lf 6493992588950267789338) (lf 385031)) (node (lf 6862972516324592599178) (lf 1035911484024733720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647239) (lf 1053944574500241466) (lf 647239) (lf 647239)) (node (lf 7986667575) (lf 8191327221019652587528) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 4832264203) (lf 8191210140623480274976) (lf 30238650343447)) (node (lf 105564995944592) (lf 126450683084828) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426767385) (lf 136347495694408) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 1044926382410612748) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 105562176700480) (lf 855785095410728998) (lf 85232590957989897477251082)) (node (lf 105015911276715) (lf 864791188308672564) (lf 105015911276715) (lf 105015911276715)) (node (lf 127558718603428) (lf 1117021358502264928) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522875) (lf 7453205263087864905748) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3506547) (lf 7010555464011580047382) (lf 1105927)) (node (lf 6778298403) (lf 83566373601304) (lf 1071967774337515594) (lf 6778298403)) (node (lf 1630279) (lf 100061330112566) (lf 1630279) (lf 1630279)) (node (lf 110621361574202983892762670) (lf 8191075019440519381000) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695903) (lf 100064618266652) (lf 999900282681540634) (lf 1695903)) (node (lf 11068532859376786243596) (lf 94562832187420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510207053) (lf 105559559307328) (lf 6510207053) (lf 6510207053)) (node (lf 136904835801273) (lf 7453151215494289850380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819738705199775878) (lf 837769595577647158) (lf 1044953871543894048) (lf 819738705199775878)) (node (lf 1387172460461588500) (lf 819749695282135084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 125351037190220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 9328869448) (lf 7969903258232626429990) (lf 2214846487)) (node (lf 69823350956079) (lf 1053944574500094004) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407277777123) (lf 909811795379175450) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 7453250299084138692628) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3490135) (lf 7969876226739257507860) (lf 155655)) (node (lf 8191210140627843104918) (lf 6040502283) (lf 1044953872214982698) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 136347495530548) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83572548509830) (lf 3383707) (lf 7969876227838769135638) (lf 83572548509830)) (node (lf 100617059360931) (lf 819738701508034584) (lf 7969885260326791331908) (lf 100617059360931)) (node (lf 40136939708425) (lf 1026920777310273590) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931))) (node (node (lf 792721505079361672) (lf 128652189450268) (lf 6494001599448057430048) (lf 792721505079361672)) (node (lf 7449600047) (lf 105558888153116) (lf 7449600047) (lf 7449600047)) (node (lf 1777861) (lf 1035933474257371200) (lf 1777861) (lf 1777861)) (node (lf 140204243271902) (lf 7231817308207136849932) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349911) (lf 1053942377423388726) (lf 7453277329477995986980) (lf 101715631349911)) (node (lf 100617327796375) (lf 1035922479140896812) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338137) (lf 136347495645270) (lf 6510338137) (lf 6510338137)) (node (lf 3424553) (lf 6051207677487115059220) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3490145) (lf 6051252714582900473878) (lf 1597575)) (node (lf 106113677861009) (lf 125351037190155) (lf 8191246178216592326704) (lf 106113677861009)) (node (lf 106115624272048) (lf 1117018059967332404) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407411962059) (lf 7969660047360073564168) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 819738698689216523) (lf 6051252716781923729434) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 83569326751768) (lf 8781650089261079969866) (lf 32438747504683)) (node (lf 129206509461699) (lf 8486367067296275890234) (lf 129206509461699) (lf 129206509461699)) (node (lf 958565) (lf 7453367386077380771848) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 94567328858156) (lf 855785095008075808) (lf 14161240211)) (node (lf 4362477613) (lf 126450682920988) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 6040502344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 8191075021639542636556) (lf 3227913) (lf 3227913))) (node (node (lf 7969714099905612644488) (lf 102263910301754) (lf 1044957170347261988) (lf 7969714099905612644488)) (node (lf 1116998273120780440) (lf 1026915279752134700) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15772442819) (lf 1053967664244621402) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 7305604288900155785236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1044925283570057238) (lf 2483200005)) (node (lf 11208532131) (lf 139646433230859) (lf 909834889216999492) (lf 11208532131)) (node (lf 15235342531) (lf 864791190456238134) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 828747002958528520) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 83569326358539) (lf 828753601236353050) (lf 1187979)) (node (lf 8633913991695749628042) (lf 1143997876692271128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 1116994970223034426) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 1071984263790706696) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 5771788299) (lf 1044942876427452448) (lf 47832447049751)) (node (lf 3557187619) (lf 1144039658134208540) (lf 3557187619) (lf 3557187619)) (node (lf 16644776088) (lf 1117019159478976584) (lf 16644776088) (lf 16644776088)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 837756402512576650) (lf 1035933476472012864) (lf 972878685722574886) (lf 837756402512576650)) (node (lf 104466155454634) (lf 100061598367796) (lf 104466155454634) (lf 104466155454634)) (node (lf 1892455) (lf 9371981942711529554020) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 8781370836397368541204) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3408249) (lf 7969786155846221561878) (lf 581639)) (node (lf 55528894341157) (lf 83568655302680) (lf 127558248497246) (lf 55528894341157)) (node (lf 47834057990211) (lf 1035927976699068470) (lf 47834057990211) (lf 47834057990211)) (node (lf 140203773485231) (lf 828752500516749320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 102263909990428) (lf 1044942876024799258) (lf 1140957193)) (node (lf 97318390243469) (lf 100059182432284) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510190665) (lf 1116998268757803072) (lf 6510190665) (lf 6510190665)) (node (lf 136904768684216) (lf 8781316788803793485836) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 18143619768341) (lf 100060658843655) (lf 6272640672762163413028) (lf 18143619768341)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 126450683084876) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 7453340366678639755276) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 126452897726536) (lf 8191327237512327004198) (lf 4228112411)) (node (lf 69823216705591) (lf 1026926274868150324) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 792724801734443046) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 7231916391796985692180) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8781541973183208931348) (lf 548875)) (node (lf 35736342732825) (lf 9328918614) (lf 972878686393663536) (lf 35736342732825)) (node (lf 9371810785588751483038) (lf 125351037157428) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136355080093924) (lf 6272523563778688778248) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 352267) (lf 3506559) (lf 8191246163922941165590) (lf 352267)) (node (lf 1035923583015338118) (lf 837753098675372056) (lf 1044946177378304068) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1144014369366736950) (lf 5973286981) (lf 5973286981)) (node (lf 811091) (lf 1044931879700398088) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 139647037456412) (lf 8191102054232423186464) (lf 3422724115)) (node (lf 16040468655) (lf 1053947873035026460) (lf 16040468655) (lf 16040468655)) (node (lf 118761350267028) (lf 8486529200181396406336) (lf 118761350267028) (lf 118761350267028)) (node (lf 1148553160883421374) (lf 8191048000041778364428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119309428007063) (lf 1144014369970962486) (lf 891813892295540772) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 94564443062316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 136347495694422) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7305631311597431685142) (lf 1335443)) (node (lf 105563922088080) (lf 128652189450330) (lf 1044946176036126768) (lf 105563922088080)) (node (lf 106115221553312) (lf 837769591081353270) (lf 106115221553312) (lf 106115221553312)) (node (lf 130857656139978) (lf 5903633718300100444168) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 774698310208405636) (lf 837753102903230488) (lf 7010483408616565243930) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 83569326784536) (lf 1071984269159415896) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 102261024423994) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465157) (lf 1116987274916986924) (lf 972878685319921696) (lf 29139004465157)) (node (lf 532529) (lf 6443155484) (lf 532529) (lf 532529)) (node (lf 66526963769431) (lf 128649974693960) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161560200) (lf 1116994971229945914) (lf 7453250308979743342630) (lf 7969822190145161560200)) (node (lf 1531963) (lf 1144008871808598060) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 1144040757645852762) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359031) (lf 6051252713483388846100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 7453232285785140805654) (lf 11074084997)) (node (lf 11476983971) (lf 1053968765970890854) (lf 909835988728627270) (lf 11476983971)) (node (lf 1613893) (lf 100060658991158) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 6051252706886319079432) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 1035911486507892760) (lf 6494019610548032061466) (lf 1695889)) (node (lf 59926672416811) (lf 1143997876692320280) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 1144016568389943354) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 9328869428) (lf 8191246169420499304480) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 94562832252972) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002698) (lf 1144050653250650184) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 7231916387398939181068) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1144019866924613643) (lf 7305766428382346068006) (lf 18143888187405)) (node (lf 855786745484361882) (lf 1116992771199516724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 65428391780423) (lf 909801899371872264) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 7453223277486374420500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3506553) (lf 909828289865531414) (lf 1630343)) (node (lf 125355869642914) (lf 1053925882802176024) (lf 7969876249829001691198) (lf 125355869642914)) (node (lf 98530627489893313900199942) (lf 100061598629942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144045712696983726) (lf 8191093033839028895752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214731785) (lf 9328721948) (lf 1044946174559731738) (lf 2214731785)) (node (lf 95119165653132) (lf 5771788316) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396644405983100600336) (lf 1026926274868248640) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1007675) (lf 6272568601973985820684) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233367) (lf 100061329932299) (lf 7453232293481722200100) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 8412553061706957799468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 1035953265466703948) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 7453376395475658784780) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 136348770959432) (lf 7010555475006696325162) (lf 6375858207)) (node (lf 96114251527134608588390430) (lf 6040387636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108608413863) (lf 909818392448942118) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 1044931880505704468) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 1044953870738587668) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 128652189450326) (lf 7305766433879904206896) (lf 53330676293649)) (node (lf 35738356162593) (lf 126450683035700) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030211084363) (lf 5534689829625983565832) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1400971) (lf 9060286475) (lf 8191264178321450680342) (lf 1400971)) (node (lf 3288653861) (lf 864774697110732824) (lf 1044946177512521798) (lf 3288653861)) (node (lf 1663051) (lf 9371972910223507357750) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 837764092583575563) (lf 8781415878990712094752) (lf 10134659219)) (node (lf 12819226791) (lf 6443040796) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 5771984968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 102263910105146) (lf 1071957877390688292) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 1116987273641558060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1144039658134208598) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 8191029990041315360788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3408231) (lf 1044923084546768918) (lf 1089541)) (node (lf 2617548835) (lf 139647037456474) (lf 8781623053369664536624) (lf 2617548835)) (node (lf 5033746499) (lf 837769592691966006) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 6493929528659879837704) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 83567984181259) (lf 7969714100451206758426) (lf 139275)) (node (lf 102815948431523) (lf 1143997876692156440) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315497029) (lf 102260621803578) (lf 7315497029) (lf 7315497029)) (node (lf 8523800663) (lf 7969903241739952013320) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876933) (lf 102263909990452) (lf 7231979448788838760480) (lf 10268876933)) (node (lf 864788446912544912) (lf 139646433148956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 139646433181768) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 8191093036038052151308) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 105562176553024) (lf 7305703377987562766374) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 8634112148975479734316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108474425509) (lf 1144039658134208608) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 828750302298767380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 828755799991205910) (lf 13221601413)) (node (lf 15235113123) (lf 1117021359777448042) (lf 1071965575314260038) (lf 15235113123)) (node (lf 11953940561512800755716) (lf 1035927976699035702) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523735119) (lf 828750301493461000) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302663) (lf 94567328481308) (lf 7453277323980437848090) (lf 1302663)) (node (lf 11068262641749675245580) (lf 8634112137980363456536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 9371981919621785370682) (lf 14966972615) (lf 14966972615)) (node (lf 206716307144792) (lf 828743704692031500) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 100615985504407) (lf 136348770959412) (lf 8191264183819008819232) (lf 100615985504407)) (node (lf 837769598262853778) (lf 1026915279751774252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 128649974693964) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 1044931879968833548) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 9060401224) (lf 8781505954281794551846) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 102260353220660) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219142) (lf 909809595953266710) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522881) (lf 7453232284685629177876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899086345) (lf 3375485) (lf 1071957876451164182) (lf 4899086345)) (node (lf 125355869642884) (lf 774702705234247704) (lf 8781541996272953114686) (lf 125355869642884)) (node (lf 127007486173379) (lf 1053942375477067830) (lf 127007486173379) (lf 127007486173379)) (node (lf 9372022478413690945710) (lf 7305658325498614562824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 270353) (lf 9328836636) (lf 6125057710773940551712) (lf 270353)) (node (lf 3288719399) (lf 100060390408220) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 105559559422016) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 7453160222693544607756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 100064886997046) (lf 828755800930730020) (lf 48929945329673)) (node (lf 105015777091751) (lf 864785692898099244) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 1053968763756265548) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 7969903243938975268876) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 9060483148) (lf 909828291207708714) (lf 12819112095)) (node (lf 106115691372703) (lf 136347495497780) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941383) (lf 909823889604427824) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 909828289731313684) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 1044939577087213588) (lf 155653)) (node (lf 12819095703) (lf 128652189450316) (lf 7969903260431649685546) (lf 12819095703)) (node (lf 140200551866551) (lf 125351037075508) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394278) (lf 122058139721822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 684626317392527492) (lf 3506557) (lf 8781505945485701529622) (lf 684626317392527492)) (node (lf 6912598055) (lf 83569326587928) (lf 8781623061066245931070) (lf 6912598055)) (node (lf 1035941177349128326) (lf 1035927976699183158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958547) (lf 6494019600652427411464) (lf 958547) (lf 958547))) (node (node (lf 10805715081) (lf 125351036682247) (lf 7969732118148251156512) (lf 10805715081)) (node (lf 7449468971) (lf 102259413696540) (lf 7449468971) (lf 7449468971)) (node (lf 1728709) (lf 1026926274868363328) (lf 1728709) (lf 1728709)) (node (lf 140204310388927) (lf 6493947545257412608012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094462613) (lf 1026920779927552054) (lf 828759099465662500) (lf 101715094462613)) (node (lf 135802102669463) (lf 94563771940908) (lf 135802102669463) (lf 135802102669463)) (node (lf 139652943691934) (lf 125351037190230) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260711) (lf 1071984264059142156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3375457) (lf 828747003898052630) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 139647305891926) (lf 7969876242132420296752) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 128649974775860) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288176133265261609034) (lf 6493920521460625080328) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 24740957888517) (lf 83571943833624) (lf 8781623039076013375510) (lf 24740957888517)) (node (lf 162730271342600) (lf 83567984574488) (lf 8781650087062056714310) (lf 162730271342600)) (node (lf 99740291179273090748661770) (lf 864793388808405050) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 94567328825388) (lf 7969786161343779700768) (lf 12013723795)) (node (lf 35737416622125) (lf 5771984924) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 128649974612040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7305631306099873546252) (lf 3383707) (lf 3383707))) (node (node (lf 119309428072601) (lf 102263910219834) (lf 8191246171619522560036) (lf 119309428072601)) (node (lf 136902151184537) (lf 1026915279752085548) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772475619) (lf 128649974775898) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 828747003763834900) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 7453223278585886048278) (lf 1409392645)) (node (lf 3422871587) (lf 126453166162016) (lf 127556101013566) (lf 3422871587)) (node (lf 15235326147) (lf 864791189114060854) (lf 15235326147) (lf 15235326147)) (node (lf 893029) (lf 1044917586049024008) (lf 893029) (lf 893029))) (node (node (lf 385055) (lf 83568923705355) (lf 828752501724708890) (lf 385055)) (node (lf 8633859947400709554314) (lf 1143997876692238360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778319) (lf 1144016568389828666) (lf 778319) (lf 778319)) (node (lf 17114800375) (lf 1044953869933281288) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832447000599) (lf 9328721972) (lf 1044939577892519968) (lf 47832447000599)) (node (lf 1466419) (lf 128649974775836) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 139646433230920) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293455) (lf 6494019602851450667020) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 105559156588555) (lf 882806693175001126) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 100060390408244) (lf 105015911276699) (lf 105015911276699)) (node (lf 1044961022799544484) (lf 1144042956669141088) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162431) (lf 7969714097152671875092) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3539315) (lf 7231916392896497319958) (lf 73735)) (node (lf 3557138469) (lf 819738698689249304) (lf 999917876880851032) (lf 3557138469)) (node (lf 43435608825923) (lf 100061598548022) (lf 43435608825923) (lf 43435608825923)) (node (lf 140203773485287) (lf 1044923083607244808) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695919) (lf 100059182235659) (lf 127555698114586) (lf 1695919)) (node (lf 97318390292645) (lf 94563100622876) (lf 97318390292645) (lf 97318390292645)) (node (lf 647245) (lf 1026926274868215872) (lf 647245) (lf 647245)) (node (lf 136905708339416) (lf 7969660049559096819724) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 819742003801809030) (lf 864791193073483830) (lf 8781623044573571514400) (lf 819742003801809030)) (node (lf 1499191) (lf 819749695953223724) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 128649974726732) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 972878683977744396) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 9060483144) (lf 8191264187117543702566) (lf 4228128799)) (node (lf 69823350956063) (lf 1144016568389681204) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643271) (lf 999883787524096026) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 8781415872393642328084) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 8781532965983954173972) (lf 548871)) (node (lf 1318945) (lf 9328869462) (lf 8781623050071129653290) (lf 1318945)) (node (lf 7084410014100092207262) (lf 139646433067060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835916005) (lf 5682227753418909384712) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 3408255) (lf 8781532967083465801750) (lf 1138699)) (node (lf 127005875298467) (lf 8412535036313332006936) (lf 8191246189211708604484) (lf 127005875298467)) (node (lf 5973286983) (lf 1035927976699232310) (lf 5973286983) (lf 5973286983)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 136348502523932) (lf 828753601639006240) (lf 1204243)) (node (lf 11879702699) (lf 105559559241756) (lf 11879702699) (lf 11879702699)) (node (lf 1777813) (lf 1053947873035288640) (lf 1777813) (lf 1777813)) (node (lf 140204243271870) (lf 7305604284502109274124) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119307817394327) (lf 1053942377691824182) (lf 7969786163542802956324) (lf 119307817394327)) (node (lf 105015642742935) (lf 1053936877918814252) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 125351037239382) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 6124994653782087483412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3514795) (lf 6272613643467817746454) (lf 1204363)) (node (lf 864779649745617040) (lf 126452897726554) (lf 1044943977012838448) (lf 864779649745617040)) (node (lf 106115624272032) (lf 1144039658134208564) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407411962027) (lf 8191020976244990836744) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 819738704393715736) (lf 6125039693076896153626) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 1026904284635660312) (lf 1071984268219891786) (lf 32438613270563)) (node (lf 113263322349706) (lf 102259682246714) (lf 113263322349706) (lf 113263322349706)) (node (lf 958517) (lf 7969876220142187741192) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 94564442800139) (lf 882806692772347936) (lf 7748434236364146507923)) (node (lf 401453) (lf 128649974611996) (lf 401453) (lf 401453)) (node (lf 103367511405016791359471638) (lf 6443155528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 1044923083875680268) (lf 3260681) (lf 3260681))) (node (node (lf 7969822190145161576596) (lf 1026922976333217803) (lf 1071984265669754916) (lf 7969822190145161576596)) (node (lf 136351858475160) (lf 1035922479141093420) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772442787) (lf 1144039658134208602) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 7453178241490100633620) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 6494001593950499291158) (lf 4630683653)) (node (lf 11476967587) (lf 139647305891936) (lf 972885284000301124) (lf 11476967587)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 7010456377123196321800) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 83572212629528) (lf 7305658335394219212826) (lf 1187975)) (node (lf 1417261) (lf 1026904284635856920) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1144016568389910586) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 5534689831825006821388) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 9328836660) (lf 8781532972581023940640) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 1144040757645852700) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 1144040757645852744) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 1044928581433901068) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 999900283486847014) (lf 18143888236565)) (node (lf 104466155454618) (lf 100062001020980) (lf 104466155454618) (lf 104466155454618)) (node (lf 61029808365639) (lf 9371999957110039068772) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 6125057704176870785044) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3424633) (lf 8191147084731138834454) (lf 1122439)) (node (lf 125905692565667) (lf 83569326391320) (lf 130857454469230) (lf 125905692565667)) (node (lf 56630151012419) (lf 1053942375476985910) (lf 56630151012419) (lf 56630151012419)) (node (lf 140203773452495) (lf 7305649318299359805448) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 105562176487452) (lf 7453376403172240179226) (lf 2214731789)) (node (lf 96768634470564) (lf 105557411659804) (lf 96768634470564) (lf 96768634470564)) (node (lf 630857) (lf 1144019866924679232) (lf 630857) (lf 630857)) (node (lf 1040507) (lf 5682272791614206427148) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 100060658843659) (lf 6494001601647080685604) (lf 13745439023113)) (node (lf 65425170161703) (lf 8633895976193365557292) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701855) (lf 128649974775884) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 7453367388276404027404) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 128651921014856) (lf 1044953871946547238) (lf 6375596059)) (node (lf 69823216705567) (lf 1035933474257109044) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 101166210785318) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7305703368091958116372) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8191264177221939052564) (lf 286739)) (node (lf 53328528777241) (lf 125353654517846) (lf 999900284157935664) (lf 53328528777241)) (node (lf 9371810785588483047582) (lf 126450683002932) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16644907238) (lf 6493884492663606050824) (lf 16644907238) (lf 16644907238))) (node (node (lf 614411) (lf 3539327) (lf 1044943975268007958) (lf 614411)) (node (lf 1035927981061849222) (lf 8412553050711841521688) (lf 8191327254005001420868) (lf 1035927981061849222)) (node (lf 4899512329) (lf 8486529194683838267446) (lf 4899512329) (lf 4899512329)) (node (lf 811059) (lf 882806691161735176) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 139646432673803) (lf 1044926383752790048) (lf 5570207763)) (node (lf 11745452199) (lf 5100863516) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 8634103152771341254720) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 1044919785340747788) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 1144014370239397942) (lf 909828290805055524) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 1026915279751970860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 139646433230934) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7010438369321756573716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3457381) (lf 7453205264187376533526) (lf 1597587)) (node (lf 864779649745617040) (lf 136348502523994) (lf 8781560002974881234992) (lf 864779649745617040)) (node (lf 1597507) (lf 837769591349788726) (lf 1597507) (lf 1597507)) (node (lf 130857656139946) (lf 6051207670890045292552) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 79174300680324) (lf 864774700399067160) (lf 7231844337501482516506) (lf 79174300680324)) (node (lf 90068884532267570048622602) (lf 1026904284635693080) (lf 1071984269562069086) (lf 90068884532267570048622602)) (node (lf 5167996997) (lf 1035930175722291258) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 100064618266676) (lf 999900283084193824) (lf 83417800140907063963435012)) (node (lf 401425) (lf 125351037157404) (lf 401425) (lf 401425)) (node (lf 53332287348761) (lf 136347495612488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 7010501415318493364236) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 1044928583178731558) (lf 1269787)) (node (lf 34638576115755) (lf 8634103141776224976940) (lf 34638576115755) (lf 34638576115755)) (node (lf 13134604253569890156580) (lf 1144042956669141082) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408183) (lf 6125039689778361270292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 7969741119849947774998) (lf 13221568645)) (node (lf 12013854883) (lf 1117019160754192486) (lf 972886383511928902) (lf 12013854883)) (node (lf 55530505183301) (lf 100061330079798) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735147) (lf 6125039683181291503624) (lf 8523735147) (lf 8523735147))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 828755800259641370) (lf 1302667)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1144016568389992506) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 6124985642184786214924) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 125351036878859) (lf 1044943975939096608) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 94563100688428) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002650) (lf 6443155532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 7305703363693911605260) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 5100863495) (lf 7453340380972290916390) (lf 10477894764999764770828)) (node (lf 1564735) (lf 1144014369366392884) (lf 1564735) (lf 1564735)) (node (lf 65428391780391) (lf 909801899774525448) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440961) (lf 7969732111551181389844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3539321) (lf 972878684648833046) (lf 1122313)) (node (lf 1026915284114751620) (lf 1143997876691763224) (lf 7969885257028256448574) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 100062001283126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1076488969238724782) (lf 1044925282630533128) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 5100503051) (lf 8781559990880253329434) (lf 3288473609)) (node (lf 96768634421388) (lf 6442876956) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 1053947873035124800) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 6493929530858903093260) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346057) (lf 100064886964278) (lf 7969741127546529169444) (lf 48929945346057)) (node (lf 105015777091763) (lf 864785691287486508) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451359) (lf 1053967664244621388) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522845) (lf 7969885229540465754124) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550798358) (lf 139647037456456) (lf 7453277332776530870314) (lf 86441664369572614550798358)) (node (lf 96114251522628260181950494) (lf 6443040820) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143526599) (lf 1071947978631921702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 8781442893991406600212) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 8781650059574266019860) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 136348502523990) (lf 7453340386469849055280) (lf 87045020344130017658339344)) (node (lf 175926223028272) (lf 128649974726708) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930564976683) (lf 5682263782215928414216) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 9328869383) (lf 1044946174291296278) (lf 1663115)) (node (lf 2617548809) (lf 864774697781821464) (lf 8191327255104513048646) (lf 2617548809)) (node (lf 50033081294923) (lf 9371981917422762115126) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 837764098019508268) (lf 7010555469509138186272) (lf 10403094675)) (node (lf 16040452263) (lf 125351037042716) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 6040420424) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6493974566855176880140) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 102259682131979) (lf 7453340379872779288612) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 1144008871808434220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1144040757645852758) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 1044917586854330388) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3424615) (lf 6125057705276382412822) (lf 872488965)) (node (lf 2885984291) (lf 139646433181707) (lf 1071984266475061296) (lf 2885984291)) (node (lf 6644392003) (lf 8412553067204515938358) (lf 6644392003) (lf 6644392003)) (node (lf 893035) (lf 828744803935240200) (lf 893035) (lf 893035))) (node (node (lf 253969) (lf 83571944112152) (lf 1044923084815204378) (lf 253969)) (node (lf 129204227498147) (lf 83568924213272) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167947789) (lf 102261024456762) (lf 5167947789) (lf 5167947789)) (node (lf 8523800631) (lf 8191264170624869285896) (lf 8523800631) (lf 8523800631))) (node (node (lf 83572884127876) (lf 105562176487476) (lf 7305766425083811184672) (lf 83572884127876)) (node (lf 105564995961004) (lf 6443188252) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 125351037239368) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 1044925282898968588) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 105562444988480) (lf 7453277330577507614758) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 9371981911925203976236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 125909316706469) (lf 1053968763756265568) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7010483405318030360596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 7453250300183650320406) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1144042957541720170) (lf 972888582535184458) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1053942375476953142) (lf 15369543875) (lf 15369543875)) (node (lf 69826438324327) (lf 7305631303900850290696) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 9060122652) (lf 882806692369694746) (lf 1433735)) (node (lf 11068532859376786292772) (lf 9371981900930087698456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 9371999934020294885434) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456473) (lf 7010429357724455305228) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615985488019) (lf 139647037456436) (lf 1044946174962384928) (lf 100615985488019)) (node (lf 1387172460461703204) (lf 1116987273641361452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 136347495612492) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 8781442889593360089100) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305586188) (lf 5771952139) (lf 7453367402570055188518) (lf 1279039888305586188)) (node (lf 35738356211759) (lf 102260621656116) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219110) (lf 909809596355919894) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899151881) (lf 3391869) (lf 7305766419586253045782) (lf 4899151881)) (node (lf 1368103) (lf 8412490000317058220056) (lf 8191264200311683235902) (lf 1368103)) (node (lf 113263053914246) (lf 1116992771199778870) (lf 113263053914246) (lf 113263053914246)) (node (lf 909421) (lf 7453232278088559411208) (lf 909421) (lf 909421))) (node (node (lf 401425) (lf 6040027147) (lf 6272631663363885400096) (lf 401425)) (node (lf 4228259887) (lf 100060658843676) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1026926274868330560) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 8781325796003048243212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233353) (lf 100064618610742) (lf 7010528450110397169700) (lf 48930482233353)) (node (lf 105015777091735) (lf 8412580083304722071596) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 1117019159478976588) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 8191264172823892541452) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 6443073547) (lf 999900283755282474) (lf 14966595743)) (node (lf 140200686117047) (lf 139646433034292) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726941351) (lf 909823890007081008) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211601) (lf 972878684514615316) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7305793440084505690132) (lf 286725)) (node (lf 14966579351) (lf 136347495530507) (lf 8191264189316566958122) (lf 14966579351)) (node (lf 140200551866543) (lf 126450682921012) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 999903578733396030) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 79174032212100) (lf 3539325) (lf 7305793441184017317910) (lf 79174032212100)) (node (lf 6912663591) (lf 1026904284635496472) (lf 1044957172092092478) (lf 6912663591)) (node (lf 4899528773) (lf 1053942375477100598) (lf 4899528773) (lf 4899528773)) (node (lf 1007735) (lf 7010528434717234380808) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 125353654517788) (lf 8191093047033168429088) (lf 11879456905)) (node (lf 4228243495) (lf 102259682131996) (lf 4228243495) (lf 4228243495)) (node (lf 1728661) (lf 1053947873035239488) (lf 1728661) (lf 1728661)) (node (lf 140204310257855) (lf 828747003226963980) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307280507029) (lf 1035927978913873974) (lf 7010555471708161441828) (lf 119307280507029)) (node (lf 105015642841255) (lf 94564040376364) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943691934) (lf 126450683035734) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309863) (lf 5682272796012252938260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3408225) (lf 7453178242589612261398) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 6443188235) (lf 7453376415266868084784) (lf 87046201075363972785569808)) (node (lf 106115691323553) (lf 139646433230900) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288176133265261609002) (lf 828743704423596040) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42334217674757) (lf 83572212269080) (lf 8781650060673777647638) (lf 42334217674757)) (node (lf 162730942431240) (lf 83568655663128) (lf 8191327257303536304202) (lf 162730942431240)) (node (lf 99740291233317385855918090) (lf 864793389479493690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135255098540210) (lf 1044939576281907208) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 94567060422700) (lf 1044931881311010848) (lf 14161207443)) (node (lf 401455) (lf 6443073564) (lf 401455) (lf 401455)) (node (lf 65426780905495) (lf 136347495530568) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7453205258689818394636) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 102263641817146) (lf 1044943976207532068) (lf 119309428007049)) (node (lf 105565532897432) (lf 1035922479141044268) (lf 105565532897432) (lf 105565532897432)) (node (lf 15504007363) (lf 136347495694426) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 6644097059) (lf 128649974775819) (lf 1071961177267748926) (lf 6644097059)) (node (lf 13624729795) (lf 864791189785149494) (lf 13624729795) (lf 13624729795)) (node (lf 893005) (lf 5903651732698609958920) (lf 893005) (lf 893005))) (node (node (lf 647215) (lf 83572212580376) (lf 7453223280784909303834) (lf 647215)) (node (lf 8633913991695816810634) (lf 83569326899224) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 909391) (lf 102261024538682) (lf 909391) (lf 909391)) (node (lf 16712130791) (lf 1044957168468213768) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836371475) (lf 5100699655) (lf 7969876233336327274528) (lf 47830836371475)) (node (lf 3691421747) (lf 139646433230876) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 1117018059967332424) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 86871821664394) (lf 105562176749632) (lf 891813892429758502) (lf 86871821664394)) (node (lf 105015911211163) (lf 100060658843700) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909249589412) (lf 1144050653250650208) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211583) (lf 8191075026037589147668) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 3252619) (lf 7305703369191469744150) (lf 188423)) (node (lf 6778363941) (lf 83567715778584) (lf 127557845844056) (lf 6778363941)) (node (lf 47834058006599) (lf 100062001201206) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411994831) (lf 6272631650169745866760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7600842271574581133446) (lf 100064886702108) (lf 7453340374375221149722) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 94564442800156) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510207049) (lf 1035933474257174592) (lf 6510207049) (lf 6510207049)) (node (lf 136905708339384) (lf 8191020978444014092300) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 819742003734659206) (lf 864791188308672523) (lf 1044957170078826528) (lf 819742003734659206)) (node (lf 34638307680295) (lf 819749696221659180) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701911) (lf 139646433181772) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 999900281742016524) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 9328918600) (lf 1044946175365038118) (lf 6375612447)) (node (lf 34638576148527) (lf 105557948629044) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643239) (lf 101166076616740) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 828759098391920660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7969885233938512265236) (lf 155659)) (node (lf 53328528793625) (lf 9060483158) (lf 855785096081817648) (lf 53328528793625)) (node (lf 9371810785588751548590) (lf 6040502324) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 136355080093924) (lf 5903588682303826657288) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 106507) (lf 3441023) (lf 7453376400973216923670) (lf 106507)) (node (lf 127005875364007) (lf 9371765728147973521432) (lf 1044943978355015748) (lf 127005875364007)) (node (lf 4899528713) (lf 1053942375477149750) (lf 4899528713) (lf 4899528713)) (node (lf 1007715) (lf 7453277314084833198088) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 136347495137291) (lf 7453232291282698944544) (lf 1543675923)) (node (lf 11879702695) (lf 1026926274868150300) (lf 11879702695) (lf 11879702695)) (node (lf 14564237461) (lf 1116998268757999680) (lf 14564237461) (lf 14564237461)) (node (lf 140204243140798) (lf 7453178237092054122508) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715094462601) (lf 1116992772206690358) (lf 8191147092427720228900) (lf 101715094462601)) (node (lf 135802505322663) (lf 1144008871808401452) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338081) (lf 126450683084886) (lf 6510338081) (lf 6510338081)) (node (lf 3522857) (lf 6272568606372032331796) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3375461) (lf 6493974572352735019030) (lf 1335435)) (node (lf 88521290481808) (lf 128651921014874) (lf 7969903263730184568880) (lf 88521290481808)) (node (lf 106115624206496) (lf 1144040757645852724) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407411765419) (lf 1044916486537379848) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 837753102634795032) (lf 6272613645666841002010) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1116976278525247512) (lf 1044957173836922968) (lf 58827831877675)) (node (lf 128656686538890) (lf 102260353335354) (lf 128656686538890) (lf 128656686538890)) (node (lf 2023543) (lf 8191237149027105013768) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 891813892027105312) (lf 1220629)) (node (lf 4362477613) (lf 136347495530524) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 125351037157448) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8781370831999322030092) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 1035930177937129530) (lf 6494019617145101828134) (lf 7969822186296669536392)) (node (lf 1116998273120780440) (lf 1053936877919010860) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876069) (lf 1053968763756265562) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7969687075554907602964) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 828753600967917590) (lf 9463472261)) (node (lf 12013838499) (lf 1035953267949748324) (lf 999906881764573252) (lf 12013838499)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 7453178234893030866952) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 1026904284635267083) (lf 7453232287984164061210) (lf 1302673)) (node (lf 26941055131685) (lf 1035911484024815640) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1026922976333479994) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 9060433972) (lf 7453376406470775062560) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 819749693805723692) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1117021358502264904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 8781415867995595816972) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 127555698212902) (lf 18143888236557)) (node (lf 104466155389082) (lf 1026920777309929524) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808365607) (lf 9371999958209550696550) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3449251) (lf 8781442895090918227990) (lf 1237127)) (node (lf 125905692565637) (lf 1026904284635299864) (lf 7305793463174249873470) (lf 125905692565637)) (node (lf 56630687883331) (lf 1116992771199696950) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773452463) (lf 7453223270889304653832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 105557411463179) (lf 7969903251635556663322) (lf 3288473613)) (node (lf 792728653582860428) (lf 4832264220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 794701) (lf 105558888251456) (lf 794701) (lf 794701)) (node (lf 1007723) (lf 5903633720499123699724) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346069) (lf 100064886882358) (lf 828753601907441700) (lf 48929945346069)) (node (lf 65425170161687) (lf 9150404810258172526636) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909938767) (lf 136347495694412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7969876222341210996748) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 128652189450312) (lf 1044957170481479718) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 5100863540) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805324288199) (lf 101166210834470) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 7453277320681902964756) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8781559987581718446100) (lf 548883)) (node (lf 53330676293661) (lf 126452897726550) (lf 127555698294832) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 139646433148980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16644907236) (lf 7231754255613330292744) (lf 16644907236) (lf 16644907236))) (node (node (lf 1155211) (lf 83571943604235) (lf 8781541974282720559126) (lf 1155211)) (node (lf 1035927981531652230) (lf 8486340027006813945880) (lf 1044953873959813188) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8634103147273783115830) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 891813890416492552) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 139647305891868) (lf 6494019613846566944800) (lf 1812127763)) (node (lf 12819226795) (lf 5771952156) (lf 12819226795) (lf 12819226795)) (node (lf 48934106587159) (lf 9371972915721065496640) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 864793392096739386) (lf 999900283352629284) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 1035922479140929580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 1035953265466703958) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7453160227091591118868) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3539301) (lf 7969714098252183502870) (lf 1597603)) (node (lf 105563922038928) (lf 136347495645195) (lf 8191327243009885143088) (lf 105563922038928)) (node (lf 4765294659) (lf 837769592020877366) (lf 4765294659) (lf 4765294659)) (node (lf 130857655943338) (lf 6124994647185017716744) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 94567664820362) (lf 864774695634010123) (lf 7305631313796454940698) (lf 94567664820362)) (node (lf 90068884532267569981440010) (lf 1035911484024651800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996941) (lf 1144016568389795898) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 8191246156226359771144) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 100064886702132) (lf 127555698163744) (lf 10182728842672787832836)) (node (lf 106114751783085) (lf 126450683002908) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 139646433149000) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7453223273088327909388) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397651) (lf 1144016568994218042) (lf 8781415882289246978086) (lf 32437539397651)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604257418382180388) (lf 1035953265466703968) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424567) (lf 6272613642368306118676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 8191102048734865047574) (lf 10000375941)) (node (lf 15235080355) (lf 1144040758518464614) (lf 999907981276201030) (lf 15235080355)) (node (lf 11953832472922519257092) (lf 100062001168438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735143) (lf 6272613635771236352008) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 7453250302382673575962) (lf 1433739)) (node (lf 59926403964941) (lf 8634103130781108699160) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 8634103149472806371386) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 6272559594774731063308) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87421443301523) (lf 126453166161972) (lf 8781541979780278698016) (lf 87421443301523)) (node (lf 12550824099) (lf 94563771777068) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844702937114) (lf 125351037157452) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 7453277316283856453644) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 9328754760) (lf 7969849215037097885734) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 102259413696564) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 666609718516678668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 6494001592850987663380) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677795333) (lf 3187075) (lf 999900282413105174) (lf 1677795333)) (node (lf 125355399856260) (lf 774702702281457688) (lf 8191246185913173721150) (lf 125355399856260)) (node (lf 98531217821735768226848774) (lf 1026920777310191670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144045712696787118) (lf 6272640657369000624136) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 139273) (lf 9328754716) (lf 8191327230915257237530) (lf 139273)) (node (lf 1433647) (lf 125351036878876) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1144019866924712000) (lf 6107619411) (lf 6107619411)) (node (lf 208915397509228) (lf 7231799293808627335180) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 18143619751945) (lf 100064618561590) (lf 1044926384021225508) (lf 18143619751945)) (node (lf 101717107957927) (lf 864785691555921964) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 1117018059967332428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490079) (lf 1044943974596919308) (lf 3490079) (lf 3490079))) (node (node (lf 10805829787) (lf 6040420363) (lf 7969786166841337839658) (lf 10805829787)) (node (lf 106115691405495) (lf 125351037042740) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526567) (lf 101166881873968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 882806691967041556) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 5903651740395191353366) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 136347495612427) (lf 7969849220534656024624) (lf 87046200935750735069642768)) (node (lf 175926223028256) (lf 139646433181748) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076801099) (lf 5903624711100845686792) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 136348770959367) (lf 8781559988681230073878) (lf 1155085)) (node (lf 3288653833) (lf 8412580072309605793816) (lf 1044953874094030918) (lf 3288653833)) (node (lf 50032947060803) (lf 9371999931821271629878) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 127555697967112) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 7231916398394055458848) (lf 12013707411)) (node (lf 16040583343) (lf 126450682888220) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 6443073608) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 828750301761896460) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007061) (lf 102263910137914) (lf 8191237164420267802660) (lf 119309428007061)) (node (lf 106115288719513) (lf 1035922479141011500) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772459235) (lf 1144042956669141078) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 6051225691885624573972) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 6272631657866327261206) (lf 1409359877)) (node (lf 3422855203) (lf 139647305891930) (lf 909831590682116158) (lf 3422855203)) (node (lf 13356277955) (lf 8486340043499488362550) (lf 13356277955) (lf 13356277955)) (node (lf 7315742821) (lf 7453160220494521352200) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 83568655269899) (lf 6125057707475405668378) (lf 385041)) (node (lf 129205167038635) (lf 83569326866456) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1026922976333365306) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 1044946173351772168) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 105557411659787) (lf 7453340377673756033056) (lf 1237015)) (node (lf 97318457409680) (lf 139646433181724) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287234073) (lf 126450683084872) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 105558217064459) (lf 7969786164642314584102) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 9371999926323713490988) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108474179749) (lf 1117019159478976608) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 7231844334202947633172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 8781415873493153955862) (lf 13221666949)) (node (lf 1351717) (lf 1144050653854679160) (lf 999910180299456586) (lf 1351717)) (node (lf 15369543813) (lf 1116992771199664182) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 7453205256490795139080) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695879) (lf 3489890315) (lf 891813891624452122) (lf 1695879)) (node (lf 11068532859376786292748) (lf 94561490010140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 105558217130048) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456441) (lf 7231790286609372577804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6715326495144419672198) (lf 837769595309211702) (lf 8781559994178788212768) (lf 6715326495144419672198)) (node (lf 1387172460461703188) (lf 1144008871808237612) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 139646433149004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 882806691430170636) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 9328836680) (lf 7453376409769309945894) (lf 1302559)) (node (lf 35738356211743) (lf 1026922976333217844) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400238163494748198) (lf 765696606900404250) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178821) (lf 1044926382947483668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 7453340372176197894166) (lf 79791760533807327459983364)) (node (lf 3691307043) (lf 83567715975192) (lf 1044946176975650878) (lf 3691307043)) (node (lf 1035941177349128326) (lf 1144014369366655030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909361) (lf 7969741112153366380552) (lf 909361) (lf 909361))) (node (node (lf 9731940489) (lf 9328869404) (lf 6493992592248802672672) (lf 9731940489)) (node (lf 7449485359) (lf 1026920777309929500) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1035933474257289280) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 6051225687487578062860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454868) (lf 100062001020939) (lf 7453250307880231714852) (lf 10330573015638421454868)) (node (lf 135802505339063) (lf 9150449846254446313516) (lf 135802505339063) (lf 135802505339063)) (node (lf 17047478478) (lf 1144040757645852748) (lf 17047478478) (lf 17047478478)) (node (lf 3277089) (lf 8781559983183671934988) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 125353654517836) (lf 127555698245674) (lf 10671579287)) (node (lf 140200686117039) (lf 5771984948) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143297191) (lf 972874284387729456) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 999900282278887444) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51ae2118340a8d30fbc0df94678f9a20843b353e1a7c20322a32c05905d2518e1268270a8c31cfc06453b1876e03249d881bea8bf50b421053c384964f0aa2ec1970761516e03280eb015601fca2cc72b0e69515e08b814c85630edc158545589ee157c2aa54538abe36ea9c7c071271d51461888412a87f0384a1f544f81260ac2a26c2a30f1a21c2a0dc6a92835512e1958420a8930f6c20e47bd90fe1ef23a8c75110ee511e3a48136a88b019407981e3043a0534a21d3cf0ef951064258796a87f033c1a0542b820650aaa1ec6e3076150ee0848340a873200c3e7873aa86f02aca1ac79910421ce2a19c10305d60ceaa18c30f068150be04b810305d64f9aa16c86d0fa950ae175833ea8530c3c14854278dae509637b886b10fe21f2a11c7ad0f1b21643c653d3819e036c9e9542180de507e08d8162a71f0c3c9c7541da68e164aa0dc6b10dad50663068604a82f223440ac87f1029505630685c28fa34f3c3ca47bb8f76222c3e8941386661072436c86f10d91d163a280c8a8231ab41a4835e8e031aec2b38700a81f0d241ae540d8402105aa05c34f07d60ef29c9c10127252226445888926fd502608281890105500ea018416a7bf03fc9ef5407849609c29f7c6ad27dd50160698676a80301bc1029400a807038c33b540186fa057a9ffc1a1084a0414116538783424e1a9f7c34927dd4ff615993fb81924ebc3c9479190ee1e429fcc0ff01054fde0299338a7eb090c2eb8288a7e7219c3c1472b90ce1caa9f8c06701924f340aa53ef86ba4d941de53ed91161eea9f5c6ad06ba4df436b473390f21cca96ec6990dee4b7442e53e98e4a1c029f3c05901654f9643c8792a7c707840e780c9015a4f8639e88770e614f7e04b804f01651c763f880c90e3a1d1a9eec74101914f6e06484750e824f6643387eaa7af045c9e553d580a64bba9e9c05101054f469e680c8a7974f2c06453cf90ce1d529e6c75510ce1d029e5c743263a05329e4c05904e14e4e04b9392a78f21dc3a853c582d2020a9cac0c9272a1c9a9e1c31b00e20dec14853c190961d929cec41904391e069ce8780a77f07a40a653bd90ee1e029ddc06d01054ee643c8760a76f093416553b589ae16229d9c8770fcd4ec63b093af90f21cfa9d6c42708254eae3bc821ea753106425f821d01924e9e9ca8778839302640e453a5819e0cea9d1c11b02bd4e860cd80828f0b1d5c4258784a73f1d449cec8770e4d4c3643c874a84f7026c13d4787813a4c3238dc71b0f0d4e6e0278082a7332234422c87f10894e5e3c380c90e361d1213dc317058d09ce139802304f5072e04c812303954e5643b873ca727015c059539180e20c6c9c7c24b0521215e34187218e42215a964d2c90da94e36039843f09014e2e012803704e14e2637f872591121c9443dc87b0ded4e1e0828082a59702640e544118d624b2a207c41101c2103a3dcc0e308251c8e39187b8a6cb4d943dd538584aa095c3535383842a164a9c0c1b903ad4dfe3589368a6b34d643dd537d90d61ea643f87a88e3f21b438f87d508394dee35f84690a514de636483a10dd14dde9878038a6eb1af438053738432107a9b8c41f06e64dbe3e887b391161eca9b6c33325c54dae10b841ea6d31bb438047ab8f56107c38f87d4a6cf22249b2c88b0f4d4d8e1af93118dee4c443d55361828a0dca9afc347050e0dc2409c81311161daa9aec6c50e194d6e4458812a6b3222c4344805911620129abc3cd079e0d5c16253558ede4d4e43787aaa6a3096c18c82c4a69f1b0c29a934d828a14aa9a5c31705854d2618a82c4a68f21b44378828a68b1af41f08370a687093c12683d0a6830f341e8809b049a0c5c162533f89b64c0299ec3f907994cee036810701054ce60368088a66f08c411781fb08554cd608f813ca5cf111c9735333813a135422384b2a6630604997c11b02794cb609e803304ed4cae06780d30b014ca626d9327840e16023e2c8770f894c9606980e3045d4c8e2468eb888fb01cc23e53218012001400084c3091a1474239814f263f1fb498ec84b0ead11fe23f931b8bca17bc353531981b2037c01c53178c8a4c5635585b726271bdc419931190de2202987c24f04a21a9a986c4d709654c2e362857ea613065c09e5307820a07e40c4822ca60b137c0735303a0323e6c28e9010a60307f42c052ff820a07e40c4822ea5fb041403681a101050216082806d0346021211bc0cd01b608ca118c237019e08c297dc6c50dd14be61a080e104654bde30b92f58c224bce36386e8a5e301b40838086a5df01b404352ed821210a41a052eb89e61f9c43b87faa5d30c4c33c52e7813a135425652e583fa08ba2c1c073087e11fa2bfc58301c615fa971c6f7083a21f443f87d28db31adc2a086d8a5c31bc4250864125bf154c37b881325bb222c43d52db86320b1a96cc25305854b5e35486d70b664b56435883190fe20c2969c2dd25a31bdc3d0885911054b3e37884a10ab14b3635486b10dda182c32892cb8dae1bfc964c869258f222c44452c58d521ad429d86d8a58704ac0e352c18d521adc36c52bf89fa13fc01c52bd84a60c5414c52bb8de2157c27b85529a1f343c299853719c5343e670853d19f534066808c550a7a31d2680c5330a6e315a675cd011a1e14c467552b9850e0a8a36ac6a90da94ade27684f11add) (ReplayFast.packedGroup 6 0x14c5b391190836073c9d0d3a1288705a499c53a183d61394a21821c96cf014c9d0478385fa024c1218783204e3bec0f583b701de0b4415b879910421ce43b3907316ce40d40e794f5815600140df4b67a98a0a6c82247838486024c03482fd03de0daca2b94f51e1e42e407782d108360acc3ca879310ce21e43aa87830e7e1f1ca6d828901920fcc7d685cb097e198437c805121c243d45b380d10cf153d61b581ef0486024c17e83b7056e1e543c9886710f21d543e384e5290a05a420c841b074e44c2a2bc485053615362a68053218d1216082836b03de090c049806905fa01b41db8117056e0da43ca879310ce21e43aa87830e7e1f1c2728155051252141fa81690536172c20c83310ae2020c11680c9004a014c07181fd08e212148d253c585fa01b48d990cf20a63d0404981eb076e045c16882b50f3220843b381bf039e07448878fdb020a01440ca8082a7434bf48fd5387809e03fc03693c496cf01a4036875529b64e847d64765809e1536036938721c113960f5806906d6515a236c04f01fe02d604b80b485a70b4ca7c436f812e040405a4369812253d2169c46d09ca46f48d98e7d219e414c17e8093076e019407a81eb022e1d5c1b783690eca07140df8b67221e05c420d81cd1fb60b4c8f2854d0f2621e43e393e787e21be42bf454d80ae024c17e82b7056a08e411e82cd04e245ca169c117012637c46f9854d27260adc15a824905a52d9e07a806501260bf408093c90f2621e439f8b670192479425f930096cf1e4c43c87c70e7e03d403282fd272605a45b353c98126025c15b82b5047a0b349f39172a7271e543c9886710f21d5439f94fd029d1d961db809305fa1d944258797056e0ad411c823d059a4f248b94757822e07ac07a8065076e024c17e9393038a539c8f2875702e2443c08095048eaf07ac03283b701260bf4a2b87570eaa212c43387970f920ad41959484aa0b05a497254e7a9024fc40aa85730eb21f341fa54818ae215bca4083f4a727019404987630eca219c42587550f2e515c15a817102da0b3488793931fb51396a7384e4a9db0fc4a75c6f90b091396a75830700d202440f584e5076e090c15b87950f261e64433887910421d5439f87c70ece52141fa94e508323124a76906928ae05a41d354ed8df207ac048830700d20a7c198841b2a0931260f58091038a312408b906889cb54048fa446da9f211b4a7391bd236639f48678f4105fa024c1db806501ea07ac16882b50f261e6443c88210e7e1ce406484e529412d9e07a806505fa03242b983f1083208c2236d4ed29f22d9c04881eb08da46f48d98e7d20a63d0417e83b700ca0b4415a87950f26219c43c87550f8e515ca42816902e21064118910e88db07ac0488069060e541c74791f520d23d5c1db8243022e03ac01e82b70f2a1e4c43388790e321e0c39f801b0512032421a846d0b9612fc913950980e61212a83c30700d207ac0489501076e090c15b879310f21cfc3e3948507ea0a7c198841b0df2541671f80c91cbe53ec25f9503a9e23af2a80c29f1d1153fe9e787c8a9fb15bc06454fb860e15cc2b894a4a9f3475490e94f7853e3a8a5b3cb6729db433ca75ce4f053e436a5b3d4ed012207aca7581eb01220c1c5b391f520d20edc121811729eb0714a33d441056d2d9e1838b6708320a7ca3354f38dc6152aa78c1fd0b0d53be9928586a8cf07ac0488e891c7e0edca42811728ce0712a74c1690461312618381eb01220a7c1958e891c7e0edc08b94e896cf312419782f116cd53b6a7690cf06d6409aa76c09103d6539ca75d1bd2366414c7a082fd076e045c16894e9838a0ad4a20d4410ec9539e1b59069053e38fa3e6c8210f99539690894e3853e3a62a70d1c929bf0dac83947f98f9e1fe299dc053267552fe02894bea9bb1cc43afc8770ebd536e087816b029953660818340a9af09a496b54d583f2039aa69c24b04ed53461258274a99f033c0698588a7f74fec15b52db81364b6aa66c3190cf515462a892dca997136c30554c9809e4bf23a1c7430191531e0c793f8a98b014c97e547980d251e2a61d3e1015d53060af8021281152fe0c18082a97b0c4c1a0474f90961d3aa5dc5230a3e4b72a5cd3b30e4d52de03280950e3a526aa5ad443044952ce21d948c8feb21e43fa54b181360c3407344af813a12baa57c10301cd4f36084822e8fd706e4451474181924f340a7473d81921cf43a0887710ce1c9c3f5807f001211ca259c09d096552b6038830f01cd52ae24a84f2a94b07ac04894a4a953034ca53c0e5067d529608b836b27e1528e15b8015037d528601e80aea93f034c1a0549b8982019421d949aa93b0194a4dc48f08e9526618f8676a92f0c6433b47478e8e0322a4ac6fb07e9524e166833ea92301940b8814ea91f033c070833ea91b1884254548b87ae0872a44c72b0ffd0b4e16992dca88b05c4a2254878e7a03223f3c7e710ee1f7c22b5481a902032242fc87f10be1a62a42c3b707dd520e20c8340a9031d0c3e5c84b0f954e9e06493a7044951fe0708340a8fb0b3419d547b85d60d0aa3cc11703d2024c1db836b037e515c9e78762a75f006c06493af0e2d51de4108798a76f026c9db5475823651c2a39c06f02c551c6037820702c151a60f5809128d11f8e43387e2a8df0934178546d823650023f8c7cf0fe1)) (q (ReplayFast.packedGroup 6 0x2aa252c095094911ce035847288f301ac23c447780d611da0e1c09103850a26034828882ab019c0aa414f80ce053a0a8c06702a1054e0338152829b019c0a644a3812a128a253c095094d02b604780ac8163023c05843618d5a0d821afc6ad06bd0d8e356836286bb1ab41ae42b781260ada254c09509511b5e35486d68dfb1bb437e43bb8de60eea2acc6f10ab11556378855487831bcc1e043bf8de60efa1dec6f307791b6e35486da8dff1bb437f42b581260ad22dbc6ab0b6d16c635585b08b671aac2d9484b80de52fa41ec86f1079202643788088f6f21bc3db478b90de1e2a419c86f106520b643f88648f3b21fc3ce476d90fe1db200dc86700351d36433874c8fe721dca43471590ee1c523eec8770fe51f6e3ee87da8f871f743e147b18fba1ec23d2c7dd0f491e3e3ee878e8eeb1f743ba41f5905a07d2415c82d1055206e416881a901720b44054773905a1dca424c859109120fe42c883e906b216441a471991161c62421c88b108520e644588388f9f1f3c42748238f9e208a408c7cf1021200e3e788028fcb1f3c3f248219042213240fc84b103d203e425880e8eff212c3bf471790f21c5a3f0c8790fc11bde44386f690fb221437b486590fa1bda431c8830ded218644086f68d33219434c485d90c61a623bbc8610d311c6642e869883eb1ddc0fa401b8e32006a38bc71700351c5638a801aa9470edc0f5830307dd4efe08b8067277d4c2602e9308a8db0784a90545581fe013c9dd542980e250a2a07c6ad281d507e37894548e031bb4380540980da50229ffc1fb27fd4d4604d9350a693026c9a4534b81364d2a99ac05d26694fe603092ee895b027425640b9812e02e2148c071052112c604e84b0853301c414c429580e20a52149c07105250a5e03882968597026c16542c381360b0a162c09b05890b1e04d82c6a5b3026c96c42c981360b220afc06f02bd059e0378166811701b404540b3812e02ca05bc097016d05860378160a587026496141c78132071a240c0730901120e0398482a57b0614a36479980a64bc23aac05501090b4e03892bc81070b4c04191d5243a439c90082fb0122090c3aa913f01f24fe47b582d1039e0acc3cc88210e7202ac01d803d008a53f475153f9a43a4fe4a7b474b8e5221e43a58136a7f34fe40c7923ea7f3013c03793f88eab05940c5923e82c701bc027940881070b4c041941f02c6436c8de91f51eae02440f58307076e090c15b879910421d9ca5192110eaa548aa71c18528411d5603781f90316057a0b1d4e32a4e1d540b19500aa2705a4a1044518b4211420b1c2fd00de090ca8a950502c5541e17e8e5f2a0e38623aac09105fa46cc73e910f1e820edc07a81cf007a0b443aa54e3a9c6544aa94c2cd04e1538ea719527aa32433aa71d3a303f20bf403781eb076e547ca9394e302bd549e17e8243021a519c14f95259c52074470c551f81263d047ed82d10222074415a9441037d4e8e0fc806f03024e8aa0fc2d3283e436c8de91f5012207ac1db830704860adc3cc88210ece4844a8f9523a24654847f781852a4250847f75521812204440e681beaa3f01bc0fc818b02be5476010836ea83f020ca0f951baa0246caa8bc5ab0071544e0b2818b23f554363d687a190b21e82a0fc08305a65434a0f95132a325456a8b9515030a5392a89c2fd1cfa433c88780f503d60edc20d95111fb606148e4541faa26507ca8cc29f1c9d507e0379517283e5452a8bc2fd04860444a3381cd053e397aa8ac29f1c51544e17e806f1cfa433c88780f503d60edc20d9511283e3f6aa88c177039a543e3b0821caa1b020c169950d02ca538e0c594e2aa1b0b4c0b29437831647220b2c1f9019301bc0b2408385a601bc04190db237a47d404881eb076e0c1c12182b70f3220843b394371eae528ca859123039e519c0888fef03060322a85c06f03f206240af54a38122043408d81bf03a23fbaa1bd4372421020e16994a3010653049e991faa983014c14d917ea7a7063c037808881934f4c0af408380de5304064808305364384863818f00a60222041c24305fa020c7b191312a0f03bc16881cf0e7d020e17e82432a0a01bc0c7829b02be033c9e980830f26014ca3381111fa55416086811b28ce1e4e3c981cf039a3b8a3c9cf2703a23f0a39fc093076e0adc3cc88210e72519c00280aa81930324a1b90e08193090c049806905fa07ac1db82b70f261e6443c88210e7e1dec3b3950528ce070c0868111286e0bf40378ffb2262060c07c841b0446057c06482070ac2497aa82c0ff00de50dca5f94f5a26207347fd54c180de07e40c494c0a98f0b441678f36a8cf024c0f583b728ce06faa51c2fd2366433c04981eb076e4bfc88780f929463d0416881cf056a1e6441087390ece53d2a51d43723911d86049877f0ef6212c43c87970ec2528aa1bc04f00de531a3aad43705690b4e169875523aa4874873920105f6024412193c5227e03e42368f6b05a2073c159879910421ce4055803b008a53f6801923f290b01b40cd8088a78b0a6c5b3d19d00a61e0e97e923e8eab1e0c86d91bd23ea41a404881eb076e045c034830704860dac15b83690f2a1e4c3cc886710f220843aa87c70ece13940aa948507ea06fc0b48419042615c48919231020a07f4116478388da4f143c190d720ba3d24077829b22fe) (q (ReplayFast.packedGroup 6 0xf54a8a82491fb64af482981172966478c0cf86e3075a0ec41b28419288952ce0f08df31be2145c3bc94878b22087a124d1732a2a472403281e11be637c404981112a3e53ec8f181930dc6414ca599527278e1d7c3c887f3290e21e4a3681c105661b0c233856f09ee0ee4124852910bb202c42e5527807e511e0889446a96700fc0f0807f0e4e1cb49e3877f2966087420c83a8a9f70164a938497092253ec8ee5527807e04443a5807eaa3f4724a8f90532a470df4a90c20501914e7601f81e100fe1cb43bf939d074d547e1ea91c91be637c4a8f94f323c5547e01f81110a2e511aa8ac059239201940f08df31be2024c1ea81cd1fb64af4829811706fe067c8f185170e4e54540038043056647743ca93e50b7e4f3ca30827710f212fc01b824f0a3a477c284847eaa2b126403f4517a78e145ca43437f910e4cd409e85bb02421a9c1bf86df075952968e480f905f252947a082d1039e539c8b9805328860be407c94a51e820b440e794e722e6014ca4294daaa23045c0f087350e621cdc9e7875f0efe05340df821d06ca0ecc20c840ca9b703e47a082d1039e3f6c088804529b5541e9ad85610aa5529607f94a528a9540e7ed8171257a414aa7ec5bf04e553ee8ef86998b7e10fc2304517822e4f1c3c88879056a0acc3618517077209241b887230d3153e624c850f23c553de273821ea9cf011c11e9435815650d415954b786fa0e9aa52c169031e066c8298fdb022e0734a5293d522e5529617c82cf047a012c15994c10f294f2617c808327923d0416880ef294a39f401e91c923ce52dc0b4818b032e414c7ed811703a2536e05594c38e6a53063a68136a96f10947a0803d00ca024ca5b92bd20a60e9ca2e81e906ca1b8c8f18175277e1d4c98e87330e5a1d0c05794bf89c201faa5bc4251e8200f47ed81d101561cd49e783a729670d941be905302da4efaa52d4571fb6074402280ab0e621e44159823d294a45caa55c37d01915296a6291c8a7934f2415091c9299239f2222c44508861a9aa33c1ed0fe54f261b79172a43b1094080875783f608b2044d4c92391020e04183650eae01a49e48089243a436c8fa8dfb1bfa3d5c18183b703d6024412182b70f2a1e5c9f293f327821f2c14483f50d72519c89181cf01da070c39f94610ae60b5c33094a18e4a1bf2a33d21d048612147f78303076e0d940f582b70f2e1f2c1f7841928ae53947478197053a462ca2e93318d92017499a93310739515e0828195278b01449dd448583a20e6a044d3c90eae12149e2920123f60224a8053a180ba04f2044cf492232435c03694c1274241740c78088a743073c077841b29824e829e2c4850eae0bec9e4806901060d940498243278a1e543cb947727e61f2c144829b053e172ca2b90e721723c3c8638e4f083603b40f283f30e8a1be432d84bf21ea19e406893d4a8af1d5c041836504860bec9e493c5053e0a6c3cb87cb090a5294a5094672262515c91f54a1aa0e3a8aa33d467031e52849fb919ca94b1d5c041836504860bec9e493c50f2a0a7c14d87970f964f3c2428393294a541ca7c54a5a8ce528483f919d277e05a49fb54a181de0b4439f8793293b066ca48c0512671519e7938f6b28af106ca5153c58566519c1688f0e890b1d5c242829b053e45fc8fd94c51d11312608d8160890b1d5c9e4808306ca1214624829b053e431c87094c51c9d312612182fb28ce1e5c3e5829b053e3124751919d00a65022624c29f0536090ca51841906560cc49838e191cde539439f952502364c22242c7572792020c1b28393090a439c81394572a31121612182fb28ce1e5c9f293c10f960a7c24293c51d45121614f829b01260bec03483b703d6528c1fa83310df2518425f84851c7e3124a7d9502890b53142429044a8cf0adc15983b705a23daa9e4c75701060d9423693c9243a436c8fa8e8f06060edc12182b70f2a1e5c9e793c1053a48448c5805928ce448ca368fef290e41a4a46c11b030a04f2a43c171277d519e747945b853a0dbc8c553c988da1d5c9e49500a86f1b8c30a53c98eae11b404193c929ee090c17d8365053e397c727841b076e528c9fac2b727ca1f1a9e4c29b053e39bc1b7c05906dd0e6e088937487270e4c34f839a8eaf020c1b290cf23aa46cc8de83b7060607ac3ab8f412a3e0b4415a87970f96528c20c841b221e47240cb82308eaf433c8ea81eb23660c0c1db91bd01060d942368e7d01ea1d5c887841b07de4fd43e38fdb27ca015c15a80b9859a02e23abd0cf0eae414ca1b90cf0eae414c0fc81eb076e0404181822d279210643cb87cb07dd502e0f994e6a7eb0784a88539383e24e4a39fc3030e7d4fbe04794c2a7d31bb49f453e381da4f8a23fc07308fd4e6e26494b6a6eb0c0ca3342b181260ac2996c0f729554c8e04a948ca5f30254a594d0f860e5292675c06b27e9222e047945a88231bb4208488780ba4cb2442c10925f1220e6878cea9103078ca6d408780e6021a43fc107273521e60f1949090ef130ca4e486f811e5282433c6f327dd2196379940a90b30174138484f8dda4dd2426c499264501fe032807e8c531bbc31446278dde189a312c6ef0c49156e378855a8aaf1bc42ab45538de2154a2dac6ab0b6906fe04881be815f023c05742b381260aca0e0c0910381071604881c488eb01ac23a40ab811e) (ReplayFast.packedGroup 6 0x2e490851bd8236059a8c5c5cb2a11448e01a847ca1b7087c05690698e661dea7f7c4370e2d02e604180b923f515be26f856e9ef7136ca844f57863e4c12747c4db090509262cf86388173020c8708e8f02d2092412182fb01720b44041921d039e556c9e9803b26723a62747c08321c2092412182fb01720b4415994770e721e5c3bf80ef012601a490e81e1039e087c7bd87449bfb522427940b9810602e47b14dfb887e184e26d847c8adf1c24a8f446b909641ca041c08307aa184c23591bd21b647d46fd8dfd1eae0c0412193f9224607840e780ed286a462c2b78e8f273a00f49e982cd05ae489c7f7805d04e648cc2df9551244648bc24b906900fd489e1808243039e4f4c16b803d273a03b4a1a81e1012201a46fe8dfb07aa0444a2083b92aaa1c543f98435097e41a403f8465244d41a6076872d0efe4b8c10e456f9eae46f418090db2246073c07694352316014ca428f57237a0c0486d9123039e03b4a1a918b00a63fbc0229443237a0c040f08243022251041dc809100d20f54aaa93c70ebe1fcc0e0943d0ade053c8348205031e03222b7c4bf0ade48c410485890e12131c91a543d86ca0df40a69068a86b0b54a7353f9a3ea436c7ab93ff1d1e4fe47f78197053a462c919837f80ba0dfa9fcc1fb27f205a40b6943ca7f30c041218111007a03ac0488069246650d40c581a520d248bc0f493f8a86b10940fd9435287b52ac8345435822202440f49435287a48baa1ac03d01d64fe624c954ea7a700f4075943488d7184c04182492a0211aca8c82fb21ae3c3c12193d3293a3eb29e9c0f903a60114aac446b853e11aa9b2c349077511ae2358e8926ca05a49fc93d320b953ee0109338a7f305a40b594911fc54d962358e8926ca41740c793d3a80200849e9536588d63d24744936500760114a428fe2a6cb045c2358f49039e3a240f080f900d20f5414d917f00a64ce40cd81a71fc648142c8821f0efa1dec3a693cf277204d444081bf068e3dcea07936507753db625e80ac88d711ac7b6803b1ee6510caae4f739eda05ac0b98f731c3238a475d80490a1e3aaa7b9c03b28853db60b4824305f6556c70c8f6d2a463bea7b6c2fb0486556c0b4816b29223b8a235c24303c2024407c82fb00d20a6c2358f6d2aba3dcc16881cf05661e5c9f294770efe518439c9321843e3dee27180b09ee700ecaaf4f6d80d20bec121829b08d6078407c94fb1eda0b440e782b30f2e1dfc199821c9edb00ec79b948500760784771804d1eda4fe40699339034e3dec99095451ee511ae07c955b1c323cdc029846b2abf4f4c77d446b80a60784048820d022e4f5499c80d3034e3dec2c8846b03361e4c10f446b8efa1de49e7801b0fe6053c21a846b08fa3dcaaaece191c7e011495e8e28a9f7045c04880f91c320b440e794fb0565556e07c81cf2ab30b44a1a55018492020ca8090b927fe5462a80c2490106487488c93ff2a01516e0e881368493433c12491b28c27020c23680b9237a436c8fa8e8f28b6448c9ce8612aaaf118401b8276aaab1d243bc8135043a554e1ae87a90fa61072aa8c19f06fd4e760bb81711fde4af4834461381e60784aa8906906fa4af47f7803f039a0a748c5923300b2184c03f939d0e5a064c3bf9487245d55460488301048601a408b829d231648cc02c86132a9e010c91185bf04e609dc166803705664f94a3084bf0986489e23e9226aa9f01fc39387f30e2a12fc26184c7086a489c91a954d8bd65422309c495091e12649119227245e16fc37186130bde140c9878276aa971e14144551b8b7e1b8c30b40b988da02e4a8d55498a1e4812aa0c1fb0a2f062ca5540b9aa82090c034846d0106145c06880d301d2040414d829f1cde393c72f8ebf03c2016417c80932a9202e41595549a7ca518426184c7098a3acc7608ebd0bd61c2433c5547a7da21eaaa2c43f08f9550e01b84608a2f5504121806905f211b4041829b053e39bc7278059243a078407e8516aa830924867553f8a4a0552a8fc31f0cf1145e04b80930a2e1d14a3b951e8a2f12fc26284c3098e3af47598ec1041201cc28b553d83364eeaa9cd445043d53ee0f0879727ca4f043bf94610382087c25f85611d7a53961048580a98f131476087091d794876124824305f2020c14d829f243a531c7938e5f220644c48ae82d101de014c15994770e7253040cd837ea98f0a7c14d8243298e515c73794e51d7e01740cb837ea98f0be4a638f631ff60b4407781d1008a50d2a63c2f9298e0acca3b873901fa4ffca7d54c785a2531ca628e18a43b0a7c90e846d1cbd487690e9538aa7705a4116553982025454a725537832e08b290ec101053e0a6c90e81a12a6639baa20c1bf28820adaa9ac3b3037d54ce02c80b4aa63131c262915f0e12456aa97c4dd0b05547ea8f82b2aa5b014c9dd552b884a08d2a93c43708e9547e16680b2aa2b013c05a55038236057aa60cf270f2653047e154fb9c325494a608e28a9b71f6c37b54c1808a02aaa59c645105952963fd84f2a7931c242c351e38e120c7c20a4517863e039a124c0832792443ca528e7d239209240bb95028493529473e91e7239203e46f98df105f20f541248f4129b60b440e7803d257a02ac82987310a2e478c0cf94f28493529473e91e7054245cc07c82f900b202e41245445a9821df2124d1c922e6)))) (q (q (ReplayFast.packedGroup 6 0x12fc9ee93cf277e0d949d491308ecf515491793ff06220c0412180690ece1534166820905661e549e7925d20e54ea607393a90819497608b814f2262497c28d81cd24ba06747fd53938f2e4f0408b939303814ffe0f081e920694c1698281631ec6062497e802128013b060fd842706220c0412181e9022e51041d9840d06ca3b049df530583f60c449ff90730602090c03481e90a9a3d8a760c7530ec30cec9f28561859a0aca2a6c06d0126025c9ef80e7059a12fc9fe44e3800e0c04121809300d2020c2a68107020604247278ea31cbe38648ee83b7039e1d84a2082b7260a087c00293e50e62518427180ac8a9b001c18080830ac2439c727854d21723b047879507204e547ca1a90c72676063c870551f83a6212c7d655079d823c3c2a690b900d20dac9d18fad008a074c440810f0ea14e8e02892ee9d8315346e9cdd321713756180824300d22204025810f0ea64c349f2813504ca0aca6e9c30104864f7c16682b30f2a4f3c6e99027281243826e9c06906d622047d694f921c115363b28f0f0a9a409c9838699885243822a6c36b03de1534a2b8fac8a9b0c04121810f029a1d4c9f282b305aa15322b0c0070602090c04980690106158434c91dd16ce3b046e98dd51d46397c1db93750e7e1d8415b811905ae087c3cb93e52782518443d950703853b0618094351d821e648ce4ec1860250d4121848528f23b044258ffb1fa6063c99d4ec19f2e411499d819b20e52d9e04f83010486073c3c98e5f227e0edc15b8795279e139442590348d330c04121809300d2498c34c8ea3076e07ac242873f28f20adc71482cd1c7e1e543cb93e527464fcc3e5946106ca0a24a4283f50cc23b04189833a8d330c04a1a869916cd5466189833e8d33090c24294790d32062499d94571fa5498e04f8301048607443c18ea32a4a0edc15b87950f2e4f3c3e584e5290a38fc54cc1f9030208b23c1ca99200601443c14a998602090c1db82b70f2a1e5c9e787cb09ca1a649838429290a3fea34cd4571f2d158600383010486024c034808315321a648ee92631d46386472f83b728f2025c3b082b71c7e087c3cb93e500de4f04a3081c3097e158475e82072652039c759831309a23b02931c0070486545493154d581ca03842c0540980da063c43f46999532001c180824301061a6475183b726ea51e415b81111c7e1e5c71481f903021f2ca42822ca4c73dac9ba947902223bec4258ee28d331a64a044df3a47e090c9ba81111ff52a660418007153253546f98e191cbe0734a1e8e289be70c041218df323ba0c04121809300d24f7c16682b327ca51849318340a9f301b40cd887ea4c7090c18093df059a0acc3cb87cb0f2a4f3c8ee841928aa498c89f81cd2006066c91f5263897e0c041db84e507e21be433b865b213e063c93154d59532001c1808243012601a4a048ea31c320edc0f58097056e1e549f293cf28c2139425f8e3f288f01bca6a5409800e0c04121809300d201b4a048f6b076e07ac15b879527ca4f3ca3084e5097e3bec0fc818901ce0f3c45954098602090c049806927be013c16682b30f2a4f949e79409260e4bf491f84e520e55026027809700da5154a04822901ce12fca3091e983d607a483f4a99800e0c04121808306261a648f48ea31cbe0edc0e682b71c521e541e78637279e2a642728e3f030a3a628f4c301048654546f9cdf31ed547760f581e1227d37ce3c983b710960adc77d87951be34f3c2724767a7be02cc72f8057039a38a234cc08301c208cc19b84291ec64f7c74c4007810637c48678df323661d9c73e80071e8200f40759447062253e4a8c910f03c2547c34c830523d20d0406991dd00fe222c393872d05ae0aac3af877f037e070c10f81190b1e4b7a8eec495091e479c8ee91df087e553234cc083219e46cc3b38e7d000e3d04a239519221e0784a7c80eb007a0194048943522e61a6403f87270e521cb43f987330efe02b4271821e8d33125424791e723ba477c0308698aa3f108c8e455198106511c213950f862250eaa7cc1cf03a2443c7ed8109084e07ec11681972391538618293dca88f1d9c73e80071e8203ac01e91b3219e4754a7093050e4e01fca238fdb092a53e48ee5447a60a511aa70d0cf000e3d0404181cf03a2443c7ed8109239210a40cb822d01c24bb2a42c4190852528c1b293a329c1001e0418103000e0c44a3591c8800f52148d990cf23aa001c86791b327f2443c8ea8303290a1d9c73e80f3076e484420c81e10ec2087c98287270106040c048807f2a1e51ec8b9550f80ca08f415b93e509ce5182a80d1d529cf0c44a55c427068152160418103219e4fe488781cd1fb650f602b80b4a7f3020c8e4842911094e76104840c800f00140039374a60b0edc181875f0f22489c00a82b6a463109c1889432a44f0edc0f581be8ecf433c04192272462443c3b391c8a46b0c4433b523386a20f423b3cf4101da073c08391b30ece4754917c423245d1d9e1818767286a3f6c8b9819b267548c691891c88ecf07440888303076e07ac24281bf047208f43b3917328ee014ca9482b4a463515c7ed8f41020e46cc21494c522e608f424291d5245f0c441a052278172020a911c63904a2167c13b4f5784123d5a33bc6790cee169431c521d8b2213ca908c1e12a1d47d621b84728173041ca8a40838106) (q (ReplayFast.packedGroup 6 0x1cdca8893cf0ebe1dfc104814f0382087c2af9206826b020c22d8e89000e48048fd90d703d6041c190952901723f8c7a48111008a07442338733261a4ee423280ab015a04d40df864f281e543416e44678ea6139482e818f011511960228733261a02ac132813488b7001c04182430602138c22d831108ca145c787803d053a431c87990e10846119c03f87270f22139a28bc46506220a7486390e1084650ca232c31108ca078428b913110b30424a55451788ca07840f4829d10b20c4418082430846145c7938f371ef9145e211846503c207a414e885903be0c44084833b059a145c121830105661e543958efb21324f4c0e88f9690b321648ca923122612166211831128664114aa0910288cb0c04121806908ca0a7442c8f63232a49847bf81092262073c91393d324960b34a7e4f7f86220d0418884272262073ca4993d290b32164211831101261d1454cd47709cf139c1594859a45e034c211831110b22a640e78f7da7a6139e166833c89c3139c27090da95330424069831122ba54c426384c322be453c2f5867890b3131c2628f7f1efa1c2491a4739898a1fca232c311053a5364211942f2329116e041873921ce116c0ef81e503de42e481381092ab2438222dc4e30e72020c00392711e1e00f487383010486024c034829d218e43cc87084652172116c06880d308ce01fc393872d0f221f143f9877f0566131c26182cd21ea43b42f58679067a1be420c821d07e6074c1b58fad291a409a233c499092a43bca8d90e888b742e4879829d218e3c3c01e83010486119c03f87270e521cb43c887e10efe0acc1669551015209cc2d785bf08b643a2233d0e121e60a748638a9900ba0c04121948d204e0dac23382b3059a216413980330b7e04f4874819f092e43ba233c3010486024c034879527ca4f3c9f9946102a60a2425f84670b96120c8764a99a1723c3c01e83010486024c0348fad03a64f4c16695510ef61de439987f309c202b2232d0e721c20a748638f0f007a0c0412181090852462c232807f0e4e1e4454c82b2a31710a49984465a1c20424787803d1f5a47a41808243012601a41b5810f029a1d4c3ac931d0e2e1c6c3a1843508ca0a2425f918b21d949c614e942f218d47a6aa790268e73138c00380830e72040c08491e91ed644fc0e7922724e2090c18093d3059a50d48ce94fd24fd489e01e8495097a01fc908d459015947a68ee83010486024c03483b7056e1e543cb93e50e564f3c9e0877f28c20a742728f37244e0014088807f23d2557c908948d29ee44c2908d4f7206947a6a7b8fc29e6f1e4c79b8efb039e40d239cc0830e7207ac8ee91e92a9e48fa39cc4e3000e0a7418082430106484439c919d24fe48fc7b5803d264244fc0e793d3059a09cc2df92712aa21df4395849500fd4c86214932120064cc60cb945d26620e9a990c1d127a62a6616683428e73020c00384e3053a48441808243012601a41db82b70f2a1e5c9f294770e564f3c9e0877f28c21ce42728a9928f6555479b9227000a01fcaaf948d1ec642748984f379e6e52349908f62a91b0174a464f379e6e073c88155559df640d401e81cf043e139c03f547b8f26489c002811100fe3b8c7e1909d815a13ac10f4a99800e0c0412183b7056e1e549e784e50f2e1f2c395808309c60a74908947b290a2a6484cd09d20e63bec01e945d00fe1b8c24c9098a8f751ecaa7854d8a9a3d8aaa7c1f92ab13f4e79b84851fa551ee77d84851f2d4846908942f233948461808243012601a41db82b70f2a1e5c9f2872b279e4f043bf87cb28c21394aaa955b2aba489c0e1810d000a044403f954f24221064a3d955fa9ee440a908c3b724220fc4a5191310ae60d940c2915b040e057aaa7cfc31fa60874175954eaabb50bc88181cd287a3f4aaadc1f9285e4654aacc429031608b2aaad42f2089554610e954f88320d0a982d36f083915362428ffa89c7001c04184e30a9a393c0838311260a0d02aa6d4e7217154f68709529820e4972982c42321c1153618082430a9a033c08381030212386472f81cf03c24c14a63ce3f1d324af49c98e2907660444a20530583c20c441808243012601a408b944107664c14206841306ca4efc98e8743098e531a982c4231d3115362a69304aa3f38fc74c9507840a4af49c98e2907660adc3cb93c128da145c72f5305a45e3a62911c42303f63b04a9b95248ec31d84a3045618ac20cea2a6c3110a9a539c98282052802541c91181e12261488e180943500da090c0498069232a014c898951f0ef2087420c833b059a488c159890b27ca039c25f9460aa3f1e449d45507a64250060c79401298300849dd5305a9ce0c04121806927fe4c1499094350f3246529d5d3c727554e762cf85c0a643073c8985305813e0c44049842324ba0cec3c982cd05661e5c9f294770efe518439c932129811d9e0e8822d032a3fea2a6c30104864c143b3854d1e4e078442587931dc60444a2083b31ec64e4e102831108460df4206454d840a0c44180824300d2502489881e10a991d9e180824300d24ffc3b38efb1ec6045c188809308460cec16682b30f2a4f3c9df836524ba1e4ca20939307664e747be525d80a254f23b3d3ff245e1d9c839809700da0c441808243012601a408b944107664974104925f27264ea6a4982b2a4bb0c04049806901ce) (ReplayFast.packedGroup 6 0x43c4262854d03f2409a2a6c301048601a404981ef0ec114b60f986fb0cc6175c2e785d50af215ec27b885d0a5911aea3e873e88cf0c041218069076e07ac05c82b70f2a1e5c9f993c10f960a240e183f50ae6198495541858106001c04480bb030a04240b4846b0212119ca3f953a8a2f51dc2b044e5898e427a233c301048610a4272923e88b70424a1e4185821205a40c2845b03f2119c213822c88cf061422d81f9021205a491f822d0486119c2a644e3a006405c80a81eb09a602e222dc45b20e51386084822c88cf090c18083b7056e1e5c3e581eb08320fbc1b294df03f254740af445b82da3fea1cdc4c52029058e262909a817702241808243000e020c0b180bb1c9e397c1cd8e4f1d32116c751816908464af471f81731d760ec43718ebe88b70784121806902d202e42628ebd08b651d471f445b84860c041db82b70f2e1f2c08b836b26ea084ca51439b9cbe0784714845b02d6531c1cd40bb81120c040038083017654f427140bb82d2041c9e2816926760c0412184e102d24cec083806d10fe1e4c05d922f08cd138e0b4933b21723eb4863816b204e4384a048f0f03a650d2270d3870f26138a0b1c0890602090c0038169010604240b194571c9e145c1168301048601a404981df03f607e40fe8ea31c7e3af41db811706d6502c1b4416382c6061474c416389c205a40b190e08a2f109c75184e5876e4fd4a4244e39ec650d48ca44e1830a05a4084938709ca11ae213875688cf3daca1a919c81774dd47e98111286a3b8a044c00702d2020c86780891cfa01949fc910f01e605dc0b891c91fb6414c08d92bd28e247548f280bb097e133c8ef947308fa112e1bc83850507112c22486a68177443c0f080b9002a08f405d9173285e3cda0c2c42929d1058e21482308177024c18193b08113020c0449529239102e60498303076e4fea044c083000e05a499d9173047a041c8678fdb02220224887816b039a4724829937528024752044c083000e05a499d91731fb6433c11e810701123d042429500800f020c00380b90176058c74480eb1e920a74a17917e82c702ec05c80e902c6446407695151e91058e05d80b901d206148fd40bb817203dc05c80e9000e020c05d8e4f02c6439c28b8f0f01da55320b1c0e902c63c3c07690b9030a43820b1c7651ba502ee05c80e9000e020c0b180bb0506119c70c80ed1cbe3a6495e92231c7d119ea94945708d50a0e05d82831d3203a421184e309c10a0e07494e729f203ec89840bb848602fc07480bb0506549470c80ed1cbe3b04a8f42838506119c23544e781f603c4793446b9ec603b489844678506109c98381fb084e03a47b187671d8241ca05dc0e90a2e38a4a73845b1d3203a405f80bd0176539c72f8111048651041d9831100d2108ca8394331c7e39bc6ea804b06ca103407182091d7a119c9e7801b029e10d4292847d1d65119e05f80e90f2a1582141c31101d251aa0b1c0b9000e020c0b1828308ce139c3bd846b1c3203b472f446baa5211aa273c4670506058c00380b90106139c270475186ca51ca273d4f9247e11ae074947908d5119e0b18083000e02e423394571d31119e05f80e92a52553c27342838106001c05c80e9017e058c09782830ea23a6405f80e9025e0a0c5b3884b08cd1d46a9484e181f6397a141d2630f06138474c4163800e090c05c80bf01d2020c0b1839b0506145c3a8811126ea1dee7b580ed227d1d467e180ed1dc5145e07495148507001c04180b901d202fc0b182831be5139691f82430a990a0e0038243010602e407480bf02c60e6c14192fd034207e4010816087373a8c1cd8e28850702fc07484e7030b068404541638486058c3c98185076e0adc3ca93cf09ca0a0c22d940929e9058e93184e108ce3d8c0b18e9888cf090c23384e689c3090caa784e729923dac2708efa89cf090c7518e3f09c30edc27287d1056d119e7b193df059a0acc3ca923f1be241ca22dce29039a397a141d035039a3e5a0c2d003039a44fa05cc0070106116c05c8185050647ea232c3110212109c19d42838622435c211829d22fe4824a198f49007a0a0c7f184e7244e480c2df8273059a222c24c95488507108c188829d22fe50cc7a4803d2412435c0e89227240601842df828320ba0df427085170ec64ee49e091190e561dec39b81e1213a01fa141c29d22fe4824211831128663d2486b81d1244e480c2df806102221194048806903d24efc1b282830a2e446423382cd04e5145e18881fb081a4d0c13b44e78846073c88c810909c707eca9b44e1aa824e4c88c83b328d9061622d91fb08b6435c90081eb000e0c1c05c809100d2020c14e917f241250bc7a484e1030a138c272948d20b9138e01e8753263a1ccc3968743297e02b20c2c1cf030a4464214819728ba4cd41d386c9073913868bf942f1e92435c0f58307012201a47f1811103a21194272905d09c6042488c9227240601842df8467059a138413a821f006616442c79205240e064ca3844e3a1ae45fca178f491fc60744048954f2232119c166955109c30744088803d2889119e01e888b01561cc427087f288cb00f43a8418583a2073c7f19119030a04d6084842903f208b205cc45b21ae020c744813523f60c440838423280254a405c833b20ba3f8c7a494e7059a07a408b804503a2446405587350e62))) (q (ReplayFast.packedGroup 6 0x488c4c6523586924d8a918c03d00fe5164437522384922612904c0d701960cfa903c72110c53e9e43a86d69e133e9c0e98f08a40b07340e78edc9e5307447945203862a094c1495201a73e05328f4c30f2365479632182af10f64fb41dd51df84b2096c35351dd902a209c2c951d581260be43a251b384960a4a8cec06904761c528c5c10908520cea8bfc5d708ed45ce08b8740a2bf025426587f2a2bb0c1c0f993dca2b7456c2c585912291456e94a858f228d45668ad92a70b1e45628adc58b0b22456a8a7c10305ce02ca89fc201078e4b2a898c6b90dfd446608481fb01cd443e08490f583fa039a879c495249943c626e8482a1df0c3419f50ed861a0b94874c24d0585439e0fd8311084e1032870c1052a59435e7b480452001433e3228f0e9113222443450c7a5aa1b5a85cc4b7096a3b7a84ec32f25c5426e341872110e10e6e1cd8472a1333b940ba8ecca117505c2aa507f807a41ce25b80aca0bb153c2515053893212548455045905621f2813c04d026d405e18d8290a02b043c08b8ece8e83019c3a0500380c23fee2df82769fc7018401c45a78b4e3f6e36786a69fa70be411e82cf05653f0e07280d31f5b0a4c01192ee9f2f07fc09181669d4713547514f7f83c64f440a94f7d84020f1c18b840c9ed7189c1ea881985520f2a1a1c81b1126206442486550c4a1a2437e433d8686034419e4f41a6a61f5279bc3f71e4f0d441e54f0f8b2e16ca760c5dd1d7b20e44174ebb8caa1bfa759c64510f53a8e22395089d1320cc4234e7d8dca1a6c2e14e6f868e1ec41ae4e5f8ac6164a2adc5710ab50efe1ed83be9c9f191c4304e3f8ace14cc2c94e29857e0f426f9c59f0c6537c61ea83cc9bc7158c2ab4de190e61b526eec6970781376e35886d49bab0c5c2094dd38fc21ff2521c5a30b4200e23cbc79714852d9ea16841e95330cbc16f4a019092218a43fc2bf0c69212e37b86870da91f4615f83ca8f2f13bc500479586920f023c9c24d05891e0ea1286d48ef702440478777842e07623b3d41f0ecb205c43686d48ec30c5c1e3940c8eaf025c08080e68ea30084138473f8bba20fc3bb4699843a41a4055467780b602d2330c3b707e917d602e82768bab07a40f681eb2105173e39987e88ac30bfc1858f508a9b011403380ed0a2e2204296d3c70e61145e0e980aa89cf0bf420d83ee89cb169431944e385fa106c3a287cd07dd121607784b9009202ba233c043091611d41cdd4b900fd0dd6091950a839707fc0e5422d815641a410f4185820e04d602a92ee823307bc1b5814c811304740fb92ca810703c402484bd015d001e0418007011246cc08c8e89026a44640bb817123f63f8c82e829d291a45fa09ad1fb021204d4aa7905c826b0464744813502ea1434902413582323a240b48fe302da04d482e411982d202ee083808a8113001c0448079011203ec044800702d2020c08c8089000e020c05d8e99270e061205dc0e9085251fc05d418581e23d8a08cce5f09ce01b443f40bb81d205a4214822c8113022400380830176061408c90b921c205dc7d68171204e4af487381e502d205f408d947121e2378c6f08301048601a404984c50b1e1d143a194771042207c15b82b3076a0b3429690f506263124067833e8233061405d8089000e0464041420b840a05820b1c5ad2a2d0466180824300d2024c08c83110416033c0ef820504120e6c0b8907302c60dd21cdc3110126158489883758e8a108c28b420b82320e6c0b4820b18920c44180824300d2024c9ff846702e241cc0b1837488cf0c44180824300d2024c2b0913106eb1d142118a9884170e6c0b4947502320c44180824300d2024c9ff820b0e8a51dc15982cd08ce05c41ba907288cf090c180809300d21d14a3b82b3059a0c44898837588460cf2105c311041605c483984e508461c2420a841306ea0f42105c4bf2a62162208cc39b0602090c034809323ba046407080cf0416046c103846724fa13143a294772751119e0b4875108cd082e1cd811923ba0c0412184e304160edc15b87970f9650fc20c93e688d717d42fd86a6823305a4624811888cf0c041218069076e02e415b84bf0f2a1e5c9f987cb0512528c1fa85cb0df2158410992e908cd04668ee8301048601a404984e3076e02e408c8163022e05c41b583692816456a08cc2430602138c1db82b70f2e4f048ee8069017212fc2ae8485083215340b882131bba376c27293750386130c1898119211e11ac0818efb0e7e0b5c96f446b80e6039c04b846b1df515361218301076e0adc3cb87cb097e40d41b594eb07e9138e89f817120fd1216180824300d20edc05c82b7097e1e5c3e594ec873701a4121830109c619842a68169296e15348ee85cf01721214103839b02ee1586262915a890b12fc2a6806f0ac205dc2428f27098e025c081915f0626039a2b0c4bf0a9a01bc0b4839b098e405ca388313005a52bca8244e38cc215340b48419084647742e783b70172158415b80e1040e1e5c3e583f10baa1be425f867709c519867fd817722611756088817706d215cc8ad45cfa00605dc89f4561883201bc1db80b9056e12fc3cb87cb29460d940af802d0042541408180e7066e02ca2a6c54d206a05dc7cb454d82da05c47e141858112001c041818502d21a642a690e703f613822a6c69902d2138408480e103fa) (q (ReplayFast.packedGroup 6 0x2a44b742d7a54e1efc46d83e9120628a435480d7012e026c017809903720d3c37990d51e0e409416b86f70f860ef41b58291219522ce15784a123f50fa646d83e90d521bcc45986f70f6223dc48388e104d6503a47bc8ff0d521bcc459887b26b6027404d8249121623dc47d84a1257522ce04e809b0c8619344858249120d0fa646d86a90de60fa4911887b26b625ec0dc941f12e90fa695387bf11b61aa437983e90c9a20b443586f70f860d3c45983bd03724b042998a0c91674a9c3df88db0d521bcc1f4864d105a21ac35b88b303722442459d2a70f7e236c35486f307d21934416886b0d6e22cc488ca0d0a661b52459c3eb07aa4a9c3df88db11661aa437983e90c9a21ec9ad80d901aa027404d941f144a1604387869b0c7122ce35486f307d2193443d935b122228cc459941f14352446379864d10f6210c1a780d901aa0abc2cc8f211bbe189c1ea81b90ca249c436cc5810e210fa635b86a90de6027404b808d01360264324882d10d61b6436a853307d2286c1248a1487d30d3c1578f2121aa416c7a391fb07d20f9c05084c122e523ae7dd8fa5039e3b6a46dc9190f7e4a9c06b802f052224ac1a786a90de6026446d8923037224bc81290cb0dee0dac91f4867845e085485847bf90ce24443df88eb132a246435b86f31246234c497c09d013624ba4fcc35f12631ec443a86d4925f192c320892f049224c24cac6f3013a026c4b18321084627e471c8249131a18f44ca4e398de6261432289958d52234c41686af0d62214c4ca86830ca21c324fcc6b70de627fc4694963812e026c178493b8b66247641a87ac91d71efc48e893b254e219c488896311d61adc06b8097013600bc04c82910dae21c43c690bf04be0bc4190842308520a8c78489f906d63e1c0e681d11ddd26961a3813106bd24ee433891112c626ac09789a510d61ea449d8953868e0d7a3dfc86712221efc4a98962934b4b0429989a492a71adc49d894d84ca229e1a393ea893f3ecc0e78ed2893b127424f93ae8f7f4a9c3df802f059a007c1388953059a253404c809b2182035c01782910846462c453495381ae00bc14882cd0196026c1328e4d12a638e473b82a1067e46ba71cc0d7012e026c14e8fb71c72384c211918b1d0e395c1b581cf11cd254e065801f25fa49744a988e09c9b0b3406b80cb012e026c04c8f1b1e051efe06b82cd01960cfc3df49f9812e02647768f088f7f0abc433891101ae00bc16680d5013a007c04d8e4d085e0f5420b89f91e0a430c13a8249131a1adc1a787bf077927e6157809d013622cc31b86651e623e544fc4f318d6e1acc4c44e4d859a025c00f802f084a3cc41db8f5104e23932798c2cd003e00bc7984fb7853a0a6c7424f5185aa0b3c7a84fa3a622503a4a6c09b065a45e2453c8a7129a239a4fcc8f7037227e27cac64f12893e3e4358f358f52503a798cf0504e2430a78dc2d9067e434a782c09701320b541678f049c9b3cd416891869c931adc46947bf8f7e38c643686d6936b16642d9495381363e8c4a981cf03a23eda4a9cfa3012e026c76b81cd1e35253604b809b1e62073c87e49458de6234e35494269167479448548ad89421892453d17d207e0dac8b548a38942154a433c0d7005e0a441d292a7136a228c43388ad026224da433c02d074a007c09e80cb277603544a288a71166231c0dc88d3129a219c117927c91a7032c00f93bb005e02648118e31050e0a7446990212052183413b486786d60a74433494d812e02647248e0d06d6074c72684251c8d2516098893b12a606e44a281451299251604c8e3100fa2512451c01f01964eec4738f8f114526d601683a5003e04f4953809b013226d447388eb114623841a7835f0f4e1ecc47d834f1f793e3e47f80d901aa23cc47d8581120601f40a2855f1c8526d601683a5003e04f406b802f05224a9c7ca8f8f136a22ca7c7cf95005a0e9400f813d01ae00bc14880cb27764a9c04b80991f1e26940a28f8d1c363e1c14f84291f213e3e7ca802d074a007c09e80d7005e0a4406593bb254e035404b809b01323e3c0a2822f1f7208545094f95874a258c456893706920d7c3d787731f2a08544c04f9583ae06e44bd4f8f9f1e3e1c2128f949f7b1b0c0a28f8f06e53ee67da8e1f1f120dac14f8fbd08463ee27c3cf871d9a073c7c44f8f9f1e0edc7c3501f8d864d824dac34f0132229c463835f03721e9c7c38fa127da0dac1de4911a54e26d480f8911037228e2861c0970136026477f90c105a2430a80fd01f24fe256c1328866a03f49fc4c880d7005e026495e8291203e09944ad52bd859a4aae00f802f04e149fe4c8834f0de6027400f809b005e24cc4ad86ad217e097c13b835d04921ec493f8a5aa17f025c04d82f2a03f42fc1b590209ddb49f41b58f87203e074c77652a781aa00b40b3527f8c7a1bda2f1c5e30d4d49f604b8099215a3e840e98f009bbf1bcc04d80990782377caa3485790ae218a857c863106a16c27d1c0970136026478190af03a63e8a52ec98d07d62972938ca3f07d625ea902c2f101ae032c1a04a05803e00bc13b4a019402189a4ffc09d013618f43238645140a09244ff51e5837228ca859c6f310593c8637991e49e13025c04c8f09240a3ef40e88f209e133c248594fa78f623e9a931c72310e948fe3e183bca447027404d86430c9a) (ReplayFast.packedGroup 6 0x1c47e8858123c13f4606f80db00e201bc4ed851d1f7b160482b4fbb80e601c4036848d093239ea7dbc2691f6d28663068a189f730a6c14e8e909f6f433c7d2c91d06b93e8e21b84569f2b0f541ce4f8b80de01b48238e7102e244127c3c29f02f63f3a7a8ce3b02de38927a3c07100de01b473f905502e24442799cf331e8e283c29f89da9e8f14d429c89e49e67232445c853111793bb606f80db1dd93cc606f80db0b013c8639487e108ad3c6e4be828714813c26039806f00da3b0c721851d1d6d3c1650b828712e13bde06f80db1ded3a1e06f80db00de3a1c78281751dee41da782c0df01b6499477bc6e91ddb1b142c34e8781be036c03686e90d8a161c74e4e779d3605cc71e4e4d9c723934713806f00da395e0b58e3c9c9b01bc71c806d1cb538e671c817102ee3e4a71ccfbb02da40c20aac2890f0a0552716c171226937d6037806d1c86398c0b58e2c9bcb47bc95185d72569377e039925696cf1b243734a5d8cae1bf252dc3e1109e295e20e8a558fb62252529c29b1d2525964be821912c90f768ce83dd0fe529464f288b9043226ea527ca0f04322702526c14513b5291606e80cd068128fe1fc842e94732294a0788ae946716043874a2980e201bc202835107392896039806f00da41c474b8171225d286e14f829d230928664b4828713d50f761ee8370942b01cc0388a0d8b3a181a412c80510492826038806f07fa0e4a4d5c0230521265639687ed091e11cc004807e89cf0794273499183d207ac9b8498d85960d441e6498983fe06440b041c181e207b40e8854f1eda53740e04985886e1224239498180aa4ce24bdc025005600c401b92bf0a2525d63f187f692df1374a84495b8b4a18ea4abc5f3236524de14f91149267199c2d28602925f034c06887090cf524ae22084ac838304440e881c092471b343864919a70a0a4248bc54f038924460f9830b2929242e0f4811702a9241e03381f10e89240e22786a6830306040b048ff86020a2247dc12702cd239e5b386da91c31364315844f096523367e88fd50a3a3e2a463c071052600bc07348c18aaa204e40981d891671b2c385489f8d2a0d82349c5990b610d0e36683fd0e1d0b5e31e856305ae1a4c345862527321bf216bc5630c7a0d0c2b18552855b194c2cd862485570f8420f40a3855a262405189850556433c134893685571efc15582ad01462614322898905ae20c4429889f0acb1b142b2489f8f7e035c06a841708561fae19086828147001c4c482d701461bcc04e8097013609244c682f1126e18f419086ad10ad0ab600380a30de6027404b809b055a1fac1248a5305e6255c31e825f113b1ab47d147eb855a0aac06b80a30f7e036406a8a190aca1b1420b8a570b0e29141f5856724850ab6051834f0f7e001c15580d7005e0a4437980d90196027404b8031005a026c3608287055a092433a87eb05e60d6c37385bf27aa16eca8486a709ea2274329859b1bea1cfa44ec9ef10cf39e48e2848b238d0ab614387bf000e0aac15685650fd7036406b86750f7e028c155802f05224a9c06a803101361b14a8484170fd61b7444e8a5d10ce194c8db489da0a2476c8e991d70ca6147450d486781320fac1db91cb144a408c28e90cc8fd7026c04c91b521a20edc8ec45658c221b9a156c2870d82027404b809b0c720bc417986370b2a0c8412f86510bba21043c782a28557035c05180070f7e036404e809701360aac30782490cea0bc4179832104be0ab224ed1b1239218848e842ad81ae00bc14882ad14aa264452d82870ca64742156cf310dae21ac43887a90f1a503c49b92b912ad0aae1568f31000e1efc06c80d7013a026c15591ff24c21b5c4358831093a19d4529862124d9127604e80970136092431c8a4f05e61654322825f0b650aae06b802f0522001c3df80d9013a026c15585650cea092424e86451309159606b802f05220aac16b926c893b0b5c04e8097013609244c282f105e60c8412f8683219e0fa6419885485af027404d86510ca618dc4c642ad81ae00bc14887bf14aa2644155c287239d06f636386e6836f152437440a7a3fe3da41689216800f001c051c9ab09e2266a050c8050a55001e16b87bf013a026c00389331472282405088b314b5028616b80070f7e282451c8933113e027404b808d003e026c0178099049229444ad827904d64314799919522f606ec0de80a701460aac156849c800f001c05087bf11f6036406a8099141a1604473400781421efc0db83e9141a2384374809d0132026c003854f01aa032c04c8549142623ec43388c087d32834492809b01320abc47d81b921a906de3628a0d1426158c51240a5896e12d477b40a187d21efc06c80d701aa02642c080a10d8a105c05290e324860fac93881b9122d02960528a290ace28fa052c55f0ae22932050c0d901aa16041f487bf254e032c01880990dd2152423e822f0fd6231c0a290250142240c2af88fe814307b404e8097011a026c0dc81b7125622745148565042a40b4777903520660aac15680a1014a10ec9d748c7918e157c46647eb8132438c47b87eb118d23de0a2907691cf06e487148e181ae236e017829087d325ec1f488e6903741142c943e98372260448c92230de6036406a80990b0225d4a0f855f1036379443e42d78f7e236c16b88e712f606e404b80991e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x21361e882e52681091e123884d1d89091e247824687d30fa4341518785ca16fc8c2c24d04e945fe07884c727dd45f635384450b5200e287ec6b121f945ee21c84b5094545e61e88416a2e717ac4b7505b84a64d227e8c12b25952ba67e8829f20b52b7e082808a8ce719cc56f826915d119ce132826715ed19c633880e50ce5433e15f82ec907b195c37f888f0f6e20f41b886950bb93b062cb90cf0cae3b028b8c69b0d424e146e9c30f05251f9e24984bd0092130c21b8dd30fce26126e9c493097a0124078853508ae374c279516b8122045c0f493aea27301549dd512b81164ce40699111804a11f2866c1d3219943f696486fca08b011482250e3a89e51dc8ea50db83a61a6607686989e23074c0e68f10a1ab07c4869c525029d434606d80cd2a55433616c80aaa18b07c40a650c3892a4a3a860c10f026d425635a8de18a52202c6f0505b853a462282ac1d301da02b2828c04528b5070602681c0a08b074c86d4e0d808a03b4706503d9d72121c758503585b202ba816c59d0b8140863d883628af71d6c411857a9d2b3a5474b849724913a5624884891d293fe635a86d49f7b1b5c9be835e8b6f24742db4fbb9112506a7c5c6c50dc928a63668a28926324c4a084f47890e3a524fdc4f109da27ea798c68d06bd091e24c929e848b091c12287189e4b1b5438c88689e371fb49ec931d27ba003c0a74f0d8b3218fc2d94eed8b3a170a529ca531d052436486821713993a9630b86151c8f16742e34e1d81224f8a2d8c5970b61383e3d483629c1b074c0a14a4f949e42dc0e88f24949f074c0e68f0c878b0f141ad4a418d621bf2512c36b060e3dfa4e3c3db26fd260e21d84a292fb07a48b9496590d624de3d4835c919309a4a0748b99172387c70581cf1c3922e645c8e0f03a2391a45cc1d3039a3832304c0db019a05a411a89828287530c056402b81b60334036802b12fa182437181430a9208d445c848f090e3a542878983119122e62a486e3144a232238ece931d2d050e01581430a9222e20a1c02b0c121b74371897d01b60334038806f02d208d44c1812f02860e4c1cc83d506a226644dd8a5112821eaca08414381b625f40668169046a00ac30486e300e601c4037806d00c6226c5288969225e443472d9031226a130c1b580f70286051489591e322720c2438e917e8c13036c4be80cd1d4a05a411a802b00e218244b289c702e205b44dd89411f92143c77b83630f521f4c49b8420938f182406d897d019a3a940b4823514a201bc81d496581b625f40668ea502d208d47a3860912fa3a940b48a508c13036c4be80cd1d4a05a411a80df00e601c403789c71dda161c78d8f47149e3cc40a289651482181c30486a30e120e72798c06f00da391278dc07300de123c84a817122a9290679880db019a05a411a807d1e8e08645278f1b14813d1e0368e649e3701cc0368f1a9e6301cc03689c1139601f478dc4691d713c1636286e69def097c13485c913d125f64be8ea5805639362a48a0e9bbf010c03f84590fc21ca2507c8c91171260e037806d1c9925f6037802b13061b8c038897d07260f54504852f01be036c2c38a0f13ca276c4fa8701112620ac9c188f0941f377c036848f1d3925f601589830dc625f4507848f092a01cc0379071249205b42878ff8941f00ac4c186e301be036c037896913b605142c0907692fb260c4be8969141e276a4bec02b13061b8c278897c941f051401586e300de01b471e497d92fa283c037806d028a38f2749c48f092a4922743c5cf01592936322881a9307260c50cc6c907421b9a4c1c02b130628640378a4d091e01b472284871d6201c474186e1003a00a47438a1504ee39d4287829b1c5e3a4c0b584291cc93a1e0368a4d00e2123c78d8e82949b01cc036807d1d71271e039806d138e4a8a50cc06d0dce3bb46ef89c7891e3b1a4c1c96900de293406f80db00e23ef44a0806f003a00a414389eb0d8e28544f4827704d2412a015c06f1e0a3cc401589c726f2260c37288b912d23bb44ed81452141260e4e3937900563cc4782807100de22e44b489832042293482a4983938e260c7828071003a00a4743827714323d1c8ba8429054246fa50cc29d053e3e2c214918c938f3cc44c1802b1e0a22e406d80cd046a03747a3829f14a20d04892498380563cc478280db019a01b47618ef71dda1b944c1823514a239824c1d37900e201b473f806f1c8200740148a1904ee39c414d8e9108463a941b5893504d2260a015cf3100da3c140398071005600748168eed0dca271c9bc8fbb1d6a39fc2438ead204211827ddc07d1191271e06d80cd046a3eec066806d01ba13c44e3834106663a427ddcfbb119140b6039806d1d86123c94e4fbb80e601bc247909102e24542464c4f111913cc67988f0500e201b400e80291d8647ac14e926523524abc1d1902104ed3c16039807100de3eec9bc8f33074a3bdc8e686e924ae41dc3638f049f773eec79986c920530e8c3744f058a3a3c12811c3472aa53eee7dd80dd019a01cc036801d0052408c13b9029091a1264736829b06823a32814d023137625044f2896913d216441a3826906ba1ea43e9902586661082811c07300da40844268969050e27ac3638a14a043183450c8f1b89e23c6a7eac51d2079119e21b84669fa345c415091ba9f773eec06f80db00e6) (ReplayFast.packedGroup 6 0x576460f855f182d57662b38563181d575e600855f17fd4ec635493b0abab0f341e7809b2b95574e04c809b079d574626f9300ab9f1504299853d154d5736ae6853b0a8634b2ae6caab0a6e2afa8a1c58b0b22450a8a0d1410b1e4a02ae5c35706b200e29abc3cf079a026c34f9356a6c71ab49b1551faa3e56f2ae4c3f90859341e37886ef1a0d571e37886ef190d212e43a884aab8b0cbc20e55c3861a0b129abc3f926ae0f3cae0c3190e1956fe35a86b718e94d461e593510d4d56f61fc870ea59f21ec9ad92ceab77128416b55b98a920e9437555b784be0d82adac5330a7a34da9ebc06727ad44c632a8a409ed7166c32e8f6b22612e6631e8b9896db19245b64cf98ace33e2ad9c34506b956c634e85030dc956be52b86feaac70fdc1a89562ab5b09941ae55ab8ae22902ad4d09b2835569e30386052b4b137423e55a38ace14cc87e55a18ae21bf26dac6ed0de236d2acfc1b52b3b0d4420283ccab370d4420283caab330994a9855178d6e545aacbc82d0fa61082acac6510d05564e2b39382ab23085440d558f8f52201a5ccc6470c922e62ac6c5292aab202440b53d1a7a2555249bd2d710d61a5449b558b8d1a3e92a2ed45d0db556261ea871eab0f08540eb5585923a3c3aac1c5330a7a34caac0c4f70aa536162b18d84913f4d4c44f557f8d9e55f62d486a6aaf715c42b18d92aaf3416c1e555718d421a74ab8557787a20f3418b82c4aaeb0d1c4fc55738d661ad46ce5571851a182aab7c6a90f05511610b9444aadb1a8c1e5556b80be1182ab4c5371b1945f6367917ca6ff19046ab4df1a6fe06d46f84e6f8d5a39baab3c3e125c555961a886c90d4d558e95a839d073e058238fc71f0dad55861a883d2aabf0f8481150c78c7e431c3495313a6261a4aaacc7b12ab1557632e86b90df93c961a38f24aab715c46c655598d1a0d72aaac3f9260d554e14d8ed4aaa3159c37e554f907221a2aa6c3470d821c625e8c6b317a1552652b94beaa8f0d44aa0c6cf073125964b292c0aa7b085c1098a84aa771b1438555378d661b5aa98c34706b9240e2268902a043408437b552b8c7e54aa737ce6f0ded35d61a883f707992ed65da864d0c962e625dacbb50c9e35d2a95c6430c822e52a94c9fb12d15496320863f1ad1547e34f933caa3b1014366870eaa2f1ab43c145a786a2169a939d275090e49ca983d3070e1d54561e89511879608040e3550b8dde166431f9507a62616ca4b2c34712c95416363860aaa03085c1098acca9fb085c8b04d898a663622a7cd45d0da92a7e54f8b0ea9ef038c20a4a73842e29ca9a3c593268e1b526c2c5671b0953d629e85371b2153b64fd89f4a9d327ec4f849bb93f626eaa73c9fb13d9537e75285c8a9bb1aa43568958a73f1ad49cf54c9861a0b2aa63c64527610d861a38360a8bf517c36a54bf8d7a0f8437f54b7880a1b3438954af8d96167430554ab8de61ab491a535987b6506c9ac9364a92b1b2c305444f889e11042e0425b84b609342e1549394ba5026a04888ea91b0e5ca42c1ff0246071aa2cc33328b14f461fc93d0a8ff0f549b54f31905a218443593531e621b5aa3cc60d0b3a51e2816c60d205951ee3718e5a94bb1ae452e52a78b324a9aa3cc6c70c055176707886aa8b715c46c7545992a6515e7a08420a88b1084a1686d6a1e743cc74d5441804a09daa1ac1f7085d50ce8ea81b0a84b4d1c36d488991121b52a06c6b5182d502e13785c6a81321b4a0d54078cae44c27bfc0671efd500632b90fca7ff0e7c1c953fb93f625029fcc6ed27eb1ac446953e7861a0d0254fc215153d4f8e9aa836291e327ec4784a638432298a9e9c253062a0b2a9e8c7110e1e1b2c8e953c98d8a1c3a9dac6ed0d621e0a9d8d4250db54ea635886b70d5e0e745ea4be38de61bbc5f14c318dda1bbc618539f8a661e0a116c0ed045902e60f580b8a19b03e4866504581da41124cac0f713294576034915c8cc30c0c330539b81ee4e6a953c645254d4e660fb81c6a0a304448285035808e40d216bc65505ad245e0f689169edb03c47b651198622446228bc0450a2d156e27b855aa44f03c491342b186060ac2991c4cd26454be626492f899d70c14675488b807a222a208c6a9082148fe12a923ea30f01848c3517b898245ea9c3c1a315bd4df610193b4a6eb080c0e35055808a4152976c31325d906060fc8180836f0e940db498982462622156c63d05594dc61f0884ea3c708248f1488180ce2202043c107010d21be075886e9fa3080c7e851718bce45c29b0c20325854d463169350a5b30c5496c47958122024c3ca534989be4d0618c80e6a6631bb43788a3ca6431ab43798862a60f1a7c1e552df84d60b8296ac60d0dce1814301831b06f6136caa285c52593092c14852bda5a20b7a95ac35107294a9e13485b28ecb1d9495d527f87f21c32491c3fd124549f6133864d1e1d49c61878296a48700cc01082768e7b1cf40018013073548fe1bb8294a447092c14a51fb8d46181a8f7c59f0b8547963528398a3b74e7c03f51d780a6501a8eac0c9237a06ca8e9c4d9063218bc33a51b789be46d610493c891ff090c47f50bba4c249b431091fe9e5318f432386451ae93c467888f292175374635f86b50d763742861c48f218546be8d78d4d0ca635428d7c6570caa35228cac6cf0b3a180a8c5c1070681)) (q (ReplayFast.packedGroup 6 0x230ab77c34f06e15bb632890fcadd7175c87e40a191120dac0508ff8add301bc1b59076adcf2794b72c9fb2dc15b8e4f289fb29d200ac36296e193b6159c4fa56df94be159c50e56dd92e2159c4c94927945e269c43f8926adb705b40b58e64adb301c403796d78d461a6c1cc56d58a4a0e6ab69c34f07ae0dc2b37c59d00e601c4b3756d1864210aab67c87f057e55b24f2c9fb13c9593e2ff967e9d831ae476050cd808a4332330c1eb0cc126560b58994a62718fcb2750358c7e4c4a349c63f0d2503be07790348a2f03b428b4cd38dda334a66ec6ed19b9060608d8180ad9b1bc42a84a4d8d562932512c06914494f2e03393ca932307844c844e383ca138a78dc0671e353e1e14e8f86a5ab1b1c96a499583c65a8243cc495008601fa1cdc171132a123c98e8879002e00141cd5457a8ae5042b65c339066e039ab64c6c50e160c7c9e456c782625042b62c6cb0cde1c32b61c4f7037215529c0d38126aa5042b60c70d063257041e78129038d5afe21596bd8626443ab5dc40107fe039ab16d62d2d255ae610b85929ffb3ff474d816d20e95ade17a82f3066e0b2ab5ac563109d5ace1728423079d50160689404ad63168422e85c0ad1b0f6c5eb4699808a079434c45fd8bfa1a9ab2fc2090825181e36786069f2b1b3c95f968c9caf168c13685c284b7096c165471f9f2a1c7a6e8cdd12cbd0b7615782dc9c7338e472d8e571c4d57161a496b099bb1bcc3778cdc99a71bc43798cd2a6fb026404d83d0a3030f6cae24f99813a3e622c2c58526fa3d2e10483cc9e733ce48fb8f5905aa463279ccf39059e0b647a54f399e720b448c056b187b60ef2b57c30d058d5ab618683130c695aae0ff8160ad07167c2e196832d5301842e053a581c24e92b53c3e118cd3db60248f6cac471a8c1279622ad4b0804965475180661d42b51c29f246d3e6622080389c575a7c7e28e2b02e23e62b50c10f029d5a7eb4e8e4102ee40dab4ec16b02da3982abdc31705950ace31082b29b4f1134256420b8732082c1ca4d8baaf6362c2b38da68f571eac1ae569b9d36484c14f91caad330c6c1495697863e19eab4ac52512f95a4e1ed841eab8b57147a0940ead234584940841b246d5a3e367968dad021a9ab3ac3db1865573e01f807e943759d47358a1b22dd5736ae795ccad170994151568984ca503ab43c3992d0b049c35356838b3e18e4a3185c2ad030d4cb40566180e20374b30567b81a2034c33d5675acf659d2b40c355007159fe18e8292acfb482c94183b721f148568e68e9d053e4852b3dc2a1053639e2b3cce9f242e59de14f91cea4830f6c1f08c36958f4904909841b22652af655e8ac70ae22afa565cacb158b157c5625675a372286c745567386b6111239ec06b0e79223e3db888e8243047c09086a6ace3034c0718234acdf18343638606acdb0d541ca566b86920d1c61d56699f1e506a9b3d367297d599e1439344accb090c05c5663850e36fab30c06f01b6104c1c955e38762578aab9c6d7283655cab2fc6b31b3959761438bc0acb7191c469565989e213bc68e56578666215aa04d4091481367e6a885371b3d595635a89daaca716dc1ae565181a2033c20a564f8b3218929a6c57109ee4d32b08d61110f51e963d282e2aaab13dcaaa508b8d7615c427b908b0df9570620395c1079514ee566853b1b195936299854115814e7e354939eac970d149b152cf8dde4b3aac5d58b0b6537c62b88df0a263502489856498d2e15526f8c86b10d220549638df10aa9222635888888143028443447678a661d9a1d7c169075d591ea1c84f2ac8b1f7439850e385f2438a792c6b71e49590e10c8e6102da40daaaac6c32aa95906b0887a6aaab0514aaa563f8a920e9aaaad5550aa955261f086552a91563e1af958f0a5555e61a89579256958f69e496270b0157f632a95fcac77201c295563984d22d7ab1bc3a30dcd477629a91dd257558d69b89367a6ce54c2b19c6bb0d7a2f2255ec5630ace2af267cc56319f14c4e2cc8626923b09a448e52bd8dde4c4a3d2c7a5106d26d619792bc923b54c448e89b497531bc43778ba89f4b3e944da5631905a0f54429959526b936ae37886ef1b5558be9b9962d9e820d7a3aec7a90eb958ae2cd86c10ca658a614385dcac4f4d7426f93c8aaab5554295552b89ae16025dad52b176958961419508aa171aaca8556238b82018413847678d6a1d9a96ac59d25a9588607283190db1587e26f8580ac3b049ca39561b86662dd2b0cd55525754ed635493b4ac2b1a0c429961510a1585e1968682ab531954ad45615908a4b1c7b55613865e215ab08d35b0aa9583e37886ef1ac958362b38a5cac171574015560987aa4f22b03c4f70abe4d3ab02d05b2c070dec1e556018d7234c2affc83910a157f63298dc0abf70ccc5bd535787f24d5aafcc31d052157de1a39362abeb0934ae155f38aba1c3aaf8c21908413f6e37886ef1b4936d62ce8fda90971bbc6da478390961ec41ae86910d1a1e0a5d7cbaf0c82190c5c94baf9ada193c5d755ef865a0b7241ec6bd107957b613e95eb868e1adc1b855e98d9a0ea2af3d1630b1e4abaaf2d5cb0795578e0b08392abc313bc2788beeabbf14cc5f855dd89ae1364a9d55db8b36194c3134c1d8de21bbc60e55d98d6e1ad45e44a83950629fc29a8bf0950714fc2988a82983f) (q (ReplayFast.packedGroup 6 0xc1c29096eb021e07bc0b6814d048a552a1f1c19729da0dcc05080df01b6161cb7389fb00e601c4037806d253a47ac8508ec3203243f444496eb09a211dc08781ef02da1fb498e814e86e75bfc0cbc9e529da065c2b383e2832f2874b73802a814307d4013801d014225741b9813d1442065c09789e500e201bc489852b14be1ad44fc8ff9068a0d1c43a89930fb60e7c1ce947f13a114ae4f2802b036e0e8c4e896dd042e51620cbc9e500e601bc299853514be235c015819709f7146c28c858d20650dce0508a2103ea2794037806d06e614cc29a8a5f11ae06dc11b81b086e7028451080df01b6161c1ef84f8814307d44f296e7005602844a4837314390f96b7491cc86e70dcc4b886b1025e3e9c4a943738d6204bc038806f06e63eec1ea839d06a2268449883db0a8227041cf88bc86e701c4037839307aa3eea050d6e70056537406f80db0b0e02841b98a3501be036c2c38f0900562794066807100de13e41f288d50a6a47ac850817122c208d421496a287cb037c06d858709f213dc4f286bb00561bb409783e5131e0d1c4a987a7258e4d6c38c86fd2576165430f8651093618cc52c44f980e601bc1ee907687cb00ac06f80db0b0e27940cb839f121a0f948b043dda4ca147492b437381423c2435d89e5025e01c429991eb053a53e2050c6bb005627940388959129e14cc27b91eb014224d446e894f13ca036c01381c721ee06e449c8d75046e53f449e41f583ea0f7401541f593ca07d4b7e837313ca24341b989e503ea14bc037806d046e287429a88d5036257a41f2ca1d13ca037c06d807300de5b7c2c390390a3a454a10dca552d2507d60fa821b07c700aca74421b83ea27941f1821b14390f8e1ee81f513ca157c51a43df80e601bc92a852520e90f764f2821b8d8a5b920fac373043607d44f289c30abe270210dc1f513ca086c2af96f2843707d44f2821b07be0f8c1ee86af0daa21d43ed886b0f521b4c1b98977068e54c44fc825f025e0ea4038806f00da06a410684210642286a1f1c8c30abe22f21efc1f507ba1abc4f286d510ea1f6c369837301b60334038806d02d2086411a84210756396c14f910c87bb1b34b73421b83ea27944a4855f129d07d62ea89e506e61abc06f80db0daa21a496396f303ea1b3c36685870436272c52e89d08437086c36686af0daa21cc41596b91225086e35786d504360844367836510d24b1c0b4869b111243f41f283db07c619441ee80dd019a00740148a2d134e5574517892710fe0cac132833b04e2463a1eec6d510d22014435881509ee1d9c95d852b012213049eb421b8d5e1b54439882b2d7223720fac9fb12d218240fa86cb0d5e1b5443492c713f64dc44fa41f593ca1abc36a887310561824b5c96f310d220143d9886b0f5227ec2ea816927f625a44f5889b068e54c44fc847103ea0f74108c8750fb6086c07e842083eb08440a583df132207d2238c10f09f614aa1eec04b13f601cc038806d00c604dc3a4874f0e5a01fc1ee85291cf613e48ce43dd88e211bc1ee460986e626ea2eac3730c12175437c80cd01b608d436980df00de01b42c388d1075641dc7168e9c91a3175406d83730da601c4013888907aa578a304c5d506e622d444483e1280222a22eac6d306e6175446883ab11ee182445e48f78baa2344357812f129255d44b848d18d9a28822eac373019a036c11a89e50da61abc06f806f0b02175436586cd0756234449a9077028a2292468c6a900e601c4037806d1c0a41dc92b91cd1d3a44d4290817111a222a42e88f248bab274446b86d5043250721b9c6af13ca5b8c9fd96f906e65c042ea88f7144228ec46b84f7258a1d9c435886910e606d43d4880510564d3c2958593132605ac6ba9411136d23de2ea970101be036c1b985872df24fec4f296e30da623dc2a58a1691ef1b4c20c86af13c24b1444490fd10d20c2c40297090d9e23dc9a6970691ef01bc47b8976ae13222487e830b0da6106435786d106ca5c1c32b8a2cae0f4b14439882b270621a4402886b0f5213dc3b385930a5605040b5941128d1278634f88c313c25006367940111a15c1624d863293c322a4444876707aa0fac0da83cd115d1756b8083732df25b8cb7980df01b6161c4f286d30d5e01c4037806d29da27ec36a90fd11122784435886906160f5427b8767102a20148b585d5257614ac29486d112d2172c1b5939b1d01285e039807123d64a74b758a170d9e25c4b7a8888ae035bfcb7156fb8c8e4d8ab7ac07100de47ac1b590a091ef0eb447b53ff8c5e12ca8b5c07100de4ffa1b9c0df01b61604b7189e527f65bfcb7c96f506e526be0dc941e86e71abc36586cd0daa21cc41588690f6621ac35496fb07aa1c142c980fb2e020dcc37888150f7a1abc34d897112be13dc95d834926ca217c24d8623055218ec4c543738de220143d988150f7a1ea43548063068e0dc41b98287142e26bc27b92bb283e5044a0793650a52091421d84c900960c048b5570380e601b475b85d71d915c064bb935f14595bee35786cb0d9a5beab7fc9e52dfb14ccb7956fb8da601bc03686d510d621cc3d4882b0b26083421689fb075a5bec0d5850b0c2a266477b940eadf701c4037812f033e50448f590a125020dac4af56f993ca5bccb7bc55f13f62782b7ac0db004e071ca8f56f393f6276ab78c55f028a) (ReplayFast.packedGroup 6 0x4dd250ec4df2931285e5858a1714392c2e0e98a1c9537074c0e68f0094e3346465583eb189d29ae125838d202d297e338867509be1c3a52cc3190595295e36082872da50aae52a82aa9477479c94d85d7255928e651c81d1039a3c8a51ccf0b03a642d2516ca2d1dc128865108ed4946b3b947d781cf1f8928be7d481cf1f7d28b67e081cf1f5528867d081cf1f69287678f81cd1e0d285e0e890b094133f2477481cf1f6127e60e981d1217927861328267185527464e88bcf04ca2daa4e8c26904ce2d3a4e6c0ed03a64154834822691b7236c07349cb808201fa4e1ce7702fa05c483a49c1938205f40b8906a9383270c71d4141938205f40a049c382e63a424e0ce7102e638d24dbc29705260e0c9c249b3806604f24d3c03108c1268608b814e932f048409e4993a61e17d24c8d1df0585263e26b892a9317094c2f68292930f04340e349858da6185a4bbc2fd274d25c62f386a692bf0c1c3f9495d8876132423a4959807a01fa4a7c6b70d6a315249ec0211279252610380c884f3018401c845d04f124f601a8460927300dc01a9672926f078c49a94b5029924d60b58eda8fcb1f9439d493180a6170413b4927968629c410c8b10922703eca43490da286450247bc59d282923b612983150521238e964805301a24eea46ec6c7052e038406448d782465aaa46ac051265d23460649473019e5302461d4070666295a45ec8bd0432085c53548bd9536085458548b5891a487232dc4d30cc515ae32d856b0df922be18e8296915322a4344958a915324dc36b48a58abe164a13cc06104f1226626b84ac912f3aec1ea96d08aef15dc3a1480584520fec218474f80c23e623a4c55d2c12107a38cc25f05e9182603795d5024600e22eac54f219514b62eb92588a4307ec9d644fba70a0a5227cd23f2a12589401b8383052910f60f8851b2d410f96267898487c7132421d847287bf07c4a9f43dda0aa14b444043d98c5e525a1d5c0b506e7009425642418b3e18d211ac39f141108462a492fa8293083421395f30b2500ae01596f2828305c4823402b814207d44f2807300de08440a0802b25f6157438790d109f6434401589e50b1e0dca0a0c9e5048208d40a489e502820904108836501be036c03983ab07be16041ee414993ca05041208235028a23549fd86ad02910906299853511a908d6108814106ca01bc1d690748423152c01596f713c905260a08149029602844f28ff910e620ac43488050f6621ac40a87bd0f5222941a388970d8607d406f80db00c61604b7888c30e1e56f437884f725760f544578a390b26217c29484c9087a57ac9b283d9048203ec180804b275d065e1ea95f28283037c06d8581014227940a0855f032e0d0c4bb4197832e27941088215043223b2108c141019a036c11a819700e601b4013801d0422149472e816d027a3f02108c141019a036c11a80a1032e0844037903107621b8c81d421193ca14d406d80cd07c6084449a8343127a08d410c837287c707d41f195bd0686257a1f1c9e50a6a036c066806f00da009c00e8235027a38aa1b9c07300de0f8a108c9e50a6a0f7c0fa80db019a01cc037806d04220dcc11a969f07b2273410c83e3a06e14948a843d98d6a24c21b9c06f00da0d0c387898f084a1ad4b4f8930842327ec9e483d5042226ec9bc896884230d244f280db019a01bc03684192c5e08d4b21419793ca05042af88c2828327ec05089e501b60334037806d0056050446a88a5115214cc35a8ff9068628a4435886910e608d445a88af0f52201441582111262503cb5c8471009604dc3a4874f278e1cb403f8e631102390a0a0c0a103ea279406d80cd00de14d40a084f91e1242840b89161046a10943874141805602844f280db019a01c40368141032e263c1a18a29139a08d41b989b3043204bca2b8e63053e444a0cbc14113ca14d47fc86b510e620ac9c188e310d61ea44f280db019a01b41a18a29046a0f8c0978931132e08641b1945f0542398a0a0c9e50a6a00aca6e80db019a01cc038806f00da018c4ac8899126a3fe435a8343145221a443a893d046a24e43ed821907c61bcca2f841f2072398c88991530a1e0bf407a83d90a420504261914928c209140218fee81434fec0fa80a1032e5bcc4f289fb07ca27d429789fb0ace43f432885d487cb18240fa80a1032e5bcc369854b07ca14bc06f80db0b0e27940b4819f034a53b42b396ed13f601c4037806d0ace43f445e905722263a0438c8fdc917b01cc03785d72e06454c84990110e3303cc440803f23b518260fa80a1032e5bcc29789e51ff221a496389fb0d6a1aa406f80db0b0e01cc037834729da1bb42b3870121fa19442ea860906d6175c849460980e601c403791e120ae173429087188bab1ad4039807113d6182c2d2859d0b2a27b44f4863d29ad0f9629789e51ff221a496389fb01be036c2c385d507ca27d22eac52f13ca27ec06f80db0b0e27d47fc8869258e01cc038806f0ace1c0487e9257239a0f5432896eb0726261c30585a50caa262a1f2c0710ace0f94380452b8b4a21fa1f1c06f1bea0f8c7e381711f350f8e0b6817720710dce0b489e501b603340378235139a37d410c8fc702da40e2050c0a101be036c2c389e500e601c403794ed0dda065c35486b106e6376c43492c707c6159c3808f09253a47ac85093032dea)))) (q (q (ReplayFast.packedGroup 6 0xc1476e856f1dd55c3601b80d32a115c2e26084c32e133b8c7518ee0ae0f108c8f1415f82d205c40af8eccae071494b4f437583e207b40f38ecd1d9e3b441ba96bd1c155c0676d93c31da55bfe30c82caadfb007c06592eeadf3172c33c56f780da041c07356f59da2565c032807501d206cc1c0839f06fa3b5476e830703ca1fcc14e80931da63b5cb78c2e506795bbe0848ed101d2034c0678edf217221e424a872f100613cc2c796ed8b023b9ab75c1e505fa1fcab74c09306064f72b73c18b1db5064e0c98edaab2f130c26095971dc15b9614f8ed4adc70a7c76c56dd853a5b4676d83811da93f8e2228fe2a9073b6c1c08ecc916b5b4c07d806b0982025445a8ed913165b449ee81e303c23b34a428ece916b03ec21d84c100da041c0c290b92dba3b9c05d948303ca078c0f08edd1d9a3b3c0c880991dca3d5c45a8eeb0ffe4f6423a85d71f2e0e3476a5483817605a40c290b9020e520c77294071db5520e07d806b098202542c888b50ff620043f9877f05ee520c11256dd830a42e407d84c10b1e13cc3ff93d907c6149428c8ecd1dca064405d56d1898210ec9ec84750b960f8c07d806b012a262cb6e8ee703ce163c29285190fe61d0c7668ee50ff6207c0c896d111ae19fc06880d31d9e3bac33c854f0df215e2b6ed6dd03c607847668ecf2a7e235ab6fd5c927ed5b764c5806b012a130407d87f30ff610ec9ec84750b960f8cb6f95c92db95b7e07d84c11dca22d428e90b90cfe3b344c081350c2a3bac0c780d101a64bec33c56dda656022aaa9ce8f0be6554a4c5c2f705f20bec17f8ed71daa262c77556d3890e3b7c02a848d1dca572499c56d1898613cc1f190b90a4a146489c8ecd2d7f064477256bd85423b62b59c67f1db15aae08282a11c155a8e2118edaad3f059c766567588fa034c977567385363b4ab16d62d15bd590ea1d963f88523b6ab1bc67f1dd558be0d192e4ac5b068476d562987023b6ab11c4d71f555826476960186f63b6aaf9c439026a3b7aaf4c3651dae3df476755e3824644faaeacee52b93069c76d5597a5ce3b8aac5c1fd09b6161aabed54b1db555d69018ed6aac30a84769555d831e064c70584911dc9552eaa5818b1da207847cb8eceaa97077c0645543820e022ca9fc18f1db554e60d393f68bc717a42f14ead890e123c7564cd18dde3342a8fc5910b16441a50bc64d0c962e72475ca1711d529c65388cdb07ae3272a7ecc9b1a2e0f5c66c4c4da9fa31341f58ca8a9fb0f841ed8c3ca9f329c41f083db187d44ce8998e5b02ea40c2a6ed2c11935329e62583eb194d3e260ba817b02fa3e22778cef105aa0b3c77a4ef19de20b448204cd18de21bcc66854d7897a12d477154c189ba593c2ff80372a1152e60f1851d02a552d608793caa46303ac918549986ca33aaa4bc26917f5522e90191e905e5521e3a08f1b28ff005c239545fa332473c14e8e9ea8b30f4410083ca9fe7588c1394c3b87b60f8461d4fdf9fe638bc14f8fdea8470f84b3a4ccd999a31fc1eb8d0285c3193c170540b8d7658029dfc6c92c6d06fe08b87350e621cdc9e7875f0efe4efca4581bea80f041c9b8c1a701154b3e32092ce9e9302641cf96b30f7d3c4637986ef13613c0e109887d0ee6075a157c2af013a025c04d809901523d2478184a1037226c251acf1114690aae1559370a80315741a14fb38d8e1b924adc09d0136256a7cfc64921393c661a4962c893f127c7cf4f179e2e42ac0e88fb29cd358fc7c54e1581b203542c04e138de6085cacb4a4f83a23c62516ca4f145938467098e691c220b3c70a4e6985a20b54734400781ae0354003840ca3f71a7c8fd52338136026420295609d0b026c04c92329ccf073c10f4e139c26399c16c8e84a75f0d0417753ad806e00d41ad4faf8b3a3eba9c2c6ef0c8220b248ec63f12394d36365957ca5ab167c01a82bf10fe092495ec4d909594ab604d809d04914a6e22f940aa4c70afc867921d85e6040c05a51e78dde18f4ab751c18c8a1a0a8cec18d072d22a632588a882a3043c0a8518f84d22d2a453c6b7114d45f6610826716b12eae13482651755210634a835c8e471c8c4205143a76620328a0d4b907c53e6e3268f9aa2270afc79b50fd8e6641523efd3b30fbd43de0f796a0a15f165c85750d181ee21e285ec6450c8e355a565c63f25792af655e8acb15a542c6367839ca127169431a5077857e0b0413a506984d259a282bc6c12c5140e68e7907906d6491281bc1f727994046a11968a9fdf07f40fb951e9f6b0fe4b1393c91f6a4d727eec3c926c24d427e2c8390f4d3ed6b5f95c89f63169433286349ee70d247b94faf91da182a7d5c44d09653ea609080389f4f0e541cc82052d0e05827d0c3f908553e6e13588a89e971a9c3058f23a70a3c8a792c0232a853c8e18d838705213c7e13488a89e1719944914f09820a08ba783d35d25aa54ea780c4ed15653a4655984ed15553a0e26f96bc9d031994a9d4e7787d61adc6fa92632835397626f84d709c9390e1018f4a9c5b1b2c33286049c0b5a048be4df5850e5bba529cdf514a639d26facdf5053e0a748c84df5a2ee0a848e04d1985363a0a111c58f044532ae03280f505f21d0a627c10f03c654e24bac439094a25d422c4c2b87d60d3c1dd48a389ee228a5a7c05f02792c4635b86d696170afc1e783cb0252) (q (ReplayFast.packedGroup 6 0x3b5c11c82b3860a0aca224c5cb08923b5445ac30f29160cfa224c4491c16172c261911100d601ec2eb8eeb09be0c4c33a92e90ade186437c8edd0f9252c40738ed70132090c05c8ece8f930c1c0378ecd03de0dac76d92ed148a3b4420c817107e61f243e593cf2e361d0a224c07b2c5a3b44b7e88b51dc6135ca5696f71daa0c4c2eb8eea888f3c6c23942058c263ba408cc025010e3b644c5962d1da203e42238ee3012a10fc76f8449006a01eca6b84c102323b942c8849309e627543fd87f32dd6078c0f08edd1d9a3b3c74781670b4e5a9208cd5532dbe3b4a03dc11900f6081477080e3092a5cca03dc07b09823b8c10292e71dc101ee03d81198232382a0aec02527750466102815d1dc101ee80a8ed1222201ec76a8dfd0122000c0078ecf03fe08047668edd02e2476c08c4dfd9dd240547689111040a3b8403d8ed501c6546c77585eb0b063b7c84c830706023b7476b82092e6e474c773887929ae163c6fe509981c60814770951b1dd617ac2c18edf222201ec76a806903be4f7439588791db650dc84c551ba2220814770807b1daa01a40ef80e32e6a0c249ee872b10f25cca80ad11100f63b540ef962d03f207dc0fd8e0b1d9a3b3c80a8edd01220c1c1b597352795444607b80fb22214dc6b168ed0a1a7038c241481180fe002423a420580f63b544088ecd040a3b7418381df03fe3b3c04881f91da203ec03493711c16123c26193dd27b2434ca8d85d72c123baaa8dc475053a10dc7698edb1dd2546c76f560990223b34102820701c603842e586791dd24f2430a537190223b34869819126e152e624391f4a1a7204476681f91da2081c773858f1dca123428c8d2c9023130c03d8ed503be434c76880fb10221494773820904063b747679015060e0dac04893cb02d205c47059371819e022a408d0d31da2130c07d839b1c16204477280cf26e23b6a869c4c300f63b54b1681f703fa07ec7058ecf1dce3b7407b85251a1d2046261807b1daa14744088ed12c5a07dc0fd8e0b1d9e3b7407b8d0e90231474246859102e6434c3ad88110a89434e0b9807b1daa52e48699608ae77111c8b9573783f6081476881711d995cceaa28edeae17477c165560986d63b7207ac0f901ea4446768962d1c15434e0ef820504020824766901521a63b9a7d6d6011db9095e2f9829282bb038c067911125dd01ee06780e102ba3b3412b807b1f5a0a440119483aa7e4eea7d6c15d2905095e0ae8ecd019e03840b497351c164eec01196290521057612b815d1c165cd403d4f7f8eb61fc423b4257819e0384148802304ae05a49dd97351c15095e07082910046033c977807a82bb05742e580cf1dd217b42f98eeb1dc25cdc06781351dbe0d94b168ed109a210dc07d84871efe11d476e87ed0402082498e901507be3b9a0aec0cf01c23eb203dc1df01c2382c03d91b324060a5c76997331dae0d94b6e8eeb01260c147668edb06f6095c768970b01ee07dc80a93ca80f73ba4705806503be033c07085cb0bda17cc2f88eeb1dc2134403d8ecd040a07fc0fc8edd1d9e3b44185809101e6119ca308edf27ca057414888ed04723b5c15882cd065a0cfc76c415d81b6035414696dd071605747f18ed280f73ba42f68eeb0be63b842688e0b2e7601ec773820903fa5822b9dce0b019e0384148824b1da60a8476c83411c163b6c1508ed90852108cb04c2571da101ee77085251dd6172c0ef836502a61d6c3f8972f08f201ec009801727960c2c18296091db95ce698f8152ae673b4c1508ee92e663b62b9bc16901155cd6a7990999dca42640be81f91da153ce0b48ee929e63b6ab97c52508ed095e7748e0b01e63b740ef80e100ca5cbc1b292c9052223b414b8ed304ae095476b85cb0be617c42f686a71dc23bac26896e908ce1cac76f89cb0922140c772572f9dd2382c0798edd01c65cbc76982a11db23b6cb998eeb1efe3b842f984f8ae67033c2f6951924060bca7bfc1df061613447bf85251dce080c767901501224f2a7bfcf1b1efe024cb98c0131dae11e42e59202ae5f3ba470580f301c2092c4ab91b31dc2172c2f68eeb09a2119c8018edeae1b0b9419f534d86ca0a427d5c5f31dd1051e1298ed70126092c7698ecd2e5e0c6c2928ee7041208e42e580752e1a5cc47d581471dc53eae069825304aa16a47d5934d299d3eae31a8faaae633b4c766851d1dca14947738239005e00a401180e709ae3b8c0a38e0b2b924eea0a3c43b00d60104a4d939b0fd2051c38b570dae1e094c76b824b1da600dc017802912de3b842928ee709be3d5c384970d29e2042ab97c2531dae092c7698037005e00a41828eeb2e5e3d5c77385251dc217fc4b7572f860a3bac17c8ed92e1e5c32b96c20502cd5826b048ed6ae5705a428e814d1dca078c0d28ed0ae53135c7734ffb84963feab93c30f23d20a5cb6e8ed2ae4b0424a23572387165c8695f86a6ae3f130421c84a4ae3b0c7426e8674ae37003c0a65719863e45cc26e803101cd5c5e2c38ee6ae2b0c3c76c9713863a58da0aac1ef00ce0dac00893dd27e24fcc00a82888023003c008815492170a243c2890aae233b341c6c38d1db95c3e2f68ee8ad0b0494b42570dae16041c705829d1daa0344b878ee12e1a0a4ab87c1091da2041c705817103c6024c03280e9091e0e6c29289cb1dce1c9c39587f32dd2) (ReplayFast.packedGroup 6 0x24405f87430e8e4f043fc81c51dd619fc76c96a3068109d625f80d308ea21dc2468e0b2d7e4eea0e2c4bf021a00cc26e84df09b23b847738ee30a9e245c21d87688173030c76a806902463b3c0488125017e043401983d503d609d4888846b278202e425f84dd09be13643a38ee11dce3b8c3fc854f122e10ec1db8811095102e613a8127024a02e42f18ee8817309d488881231d9e030c76a8127024a00d449b907701723b8c9998786817300d413a90772222048c7678091017e07ac0618ed500d2049409389370e8a51dc23587cb27820f5408680331bae18b4300867b1dae1be43818243076e198415886a7017207141b683670b2a190cb66462d80d201ec30c934b0d4e18b4876534b8e06162283bc2752222048c7678091017e07ac0618ed500d200d40928127126e1d1c3fc846b27820f5408680331dce4d2c771854f122e0edc76b86010c3212a421d9076a6973b3c259933380d2186431790edacca3b5a49bc9371dce133c83bc96f1dc124de4b78ee1126e1324771446b84ea44440918ecf03d6030c76a80690122049c09280bf0e86130c2608ee11dc611ac7514fad9db2263614f8e0a926f19d433c862b0e061a9a13ad11104e9204630c86011dad09d6775827502463b3c04880bf03d6030c76a80691baa1d14410871b006a204477389370bae120477049378df60f540618ed5024a048c05f803300f6196c30c86011dae23fc1b28937019120466ea80351ef63b8476d80c31daa175c03481231d9e024405f81eb27ba1cac9ec898d129205a40c7955d1022382a4c6c0c31daa175c03481231d9e024405f81eb0e8a1c6c1ea8127024a00840198365070a23fc14486a71dae08ec33f898d1da63b642cf907721d9375626884cd2e1109d677580c31daa01a4091807b04ea1b2c36780c9126e375425f84d32e2d375630c85cb1dd63b3c0f58091017e1d1441086630df63b9c72e807b0b1124de0918ecf03d60f540618ed500d2049401986011dae090c49b82b11db60b340c78e0b053a1d4476942759dd6048c76781eb07aa030c76a8069024e049405f8035004200cc35385a50b3a180476b83d304860edc49b82b1056e0b343108ee304ea3b4c3c382671dce1c4c37d8cd8926f024405f93e528c213442668ee126663b8a300c3cd0595030eb1480c28bf317e430086a68ed312a41d996fe8bfb00cc14940c380660a4205fc0bf05ee00cc06182908af3245c77140c3817e030c775830b1f59148624796d31c15030e05f82f700665c3c14940c18bee17f205fc2f7006a0084013802d00f63b5418382fb06023b7476c8ed701825bdc70580bf2b960f1c061884d053a3b4a061ced5060e3b7406083091dd6030c8da8ee681873b541808ed706123bac3178ee30c320c1c76e80bf078e3b3c1d980c7021a00d42a789170ed21fe4254843b2b4a3b8205fced505f63b6403d802d05ee0304b7b8e0b060e3b7401391191da2039c1808ed706123bac06380bf006a00cc165934b067210346ea83550e1251ac3328ee7024e25bc76696d51dc1030676a83011dae0bec76c83071dba0c2477580bf05ee0434019807b09be3b9c2bc80c1082e148420982cb06ca0d547688419084618b42c79687072224dc76640c186123bac26c8ee309ba3b8421d84df1dce009c1808ed705f63b641838edd018e030c060810d006a008401683b32b960f1c767854f122e1d8c3b487f9095245ec30c8edf109a3b4c11d801b00820614705457986123bac26c8ee309ba3b8421d84df1dce0c0476b82fb1db20c1c76e80c7018a030c06082f7021a00cc37c8669058a0b2c17283b3078e3b4c767823b0a9e245c3b187690036208c02085791c16163c9b8546b8e0a18b4353543783e6552c1be8edca77b00dc24040878ca208e4019802300f6172c2d4943706ca1b3c14686051daa05840438309051205a470593bd0e4e444443c829d1dbe3b4c2df8f24a86f00cc03d8166a5db0d4cab8957e92170c2429285d71215476e0f78067222205c48ed91e90e4e1cac9d993c7029a003c00b90991dd6530477084c310ee5ba42e59574a3d3444443c8edf088a01fc2478ee11dd217cc24051db83de019c888800300120014020814d1da61d6c9e791e90fe2172c43b8ee10bfe3bac84cc4c706164f72512c0691dae024c39387f31db6261e76e81ef1d9a07ac767812303ca3b4403d818b02c125f604a84c5222258b4768806d00f605cc28d8a251dba25f476c81072e323ba24bec51b02e602540f384c5222201ec17d897d0e82261c76750158b9650dc7744f1b863e041ca354dfdadd23b5a4eac0f302fa01fa1f6c3ed03e6079c76e8ed12d46543a1f6c48f22221344035830501261d0c3a3931d0fe20fb44ea85d71daa49c41b297271d9a1494a3f83de93ab024c18284d107da01ac88887450e361d1c3f887f30e4e123c03d88772e5e0024766807f2e4e05a476a949901910fb603591110e8e1fc43f98727091e01ec2e588772e5e0024766807f02d205840648355024e5b746da92431da50ad6187833f059a0d0432891710986118c26b84491dc6526c3f487ef27ca1fd441089d50be237f476b83050c424be49cd8663056a0ecc1f681bb1dba3b3c7e88f4a9bfb0c3c16684d71dc6526c3f493e513aa0b9447682531da63974b5b83f71dba5b741858ecd03de4e6a4ead2030526))) (q (ReplayFast.packedGroup 6 0x138c07396f70212382c768817109863b6cb4a93cb1dce0d941b597071db9138e0c58eeb00f23b340f4809106da3b8403380bf097e136426f87471dc63b9c3f884e288d7062c77580791d9a07a4048836d1dc2019c05f8ed901ea15bc3a387f108d6136426f8ee31dce138e21d85250a4211ca235ced901ea01e476681e9017e0244033856f0e8e208c05c8ed508d60dac76e83650a4e062c77581b5006a0084013802d00f646d4773857909c60db477080791d9a14940f480350df215f42a785d9895a3b8a2bcc36d1dc201e4766807b03163bac76c852708d60d9405c8ed506d63b748da8ee70a4a00b401380e701ea07a405f809100ce15bc3a3882328c24ee408680350af21be42be854f27fe3b8a2bcc07b2cf6105c31783b30af115be03c8ecd01723b54235836b1dba0d9476c852703163bac0da836d1dc200d40108027005a01ec25f84cf0992039c7738ee30e1224bc31784e3882e572c8bc446b86da3b842618ed9038a3b7407a818b1dd601e476681e901220db477080bf021a4fc4292856f1dcd071629380f503163bac05c8ed500f23b340f4809106da3b8403380bf00f6138ca308d0f08d64ee43fa85251dae3b9c0e285808a4f03d40c58eeb01723b5403c8ecd06da3b8401a807b01ca0c7c18c8edd1dae0dac23584cf09923b9c77184b30cd616220c5d6b3031603941b68ee101723b5403c8ecd00f60c341888ed71dba090c1b5890b2dd9062e88896b300f23b3405c8ed50a4e3b6c1b58edd06da3b8426881e9017e024403387470fe21d14410818b0bae00d403d8423082a1be433186192316382c1a080d309661746a4d8ee28a4f0db477084d100f23b340f480bf0122019c3a387f10e8a1c6c05c8ed50bae04349e58315851219fc00c823b1db211d4769807d0f32382a0c5c36d1dc2134405c8ed50bae01e40da8ecd03d2024403380bf021a375c6ec836506aa04b427a91110e8a1d1c9e593f10e361fc4293867f0512006411d824508ea1e2403e82a6817300cc0c580b901ea374c76c40b98316138c01985d1062a0c6c1878ed71dba3b6405c846a8ba3062c2fe44e386da130c770418b8066062c18d960105210ee620c91e28317444477485e7006a0084013802d0066062c76c8f952851062e03c8ecd0b963b7477485ed1dd6179c0c5806706da3b8426881e9017e02443a2810d27e21494773882108d63b5c1dc83b327a6186472e866300f653aa1dcc0791d9a02440f4810d017e4f2c0b480670e8a1f3427183b907dd11ae03c8ecd012207a408680bf279605a403387450f9a0edca5184e3077310641188ed083170db47708eeb09a201e476681e90122019c05f810d006a00cc03d836503163b6407a829111da51843a280e51dae4ee441083b70c6a12cc7718621122e198ca758ee686db1744705836d00f23b34013802d0bb23b541b58edd077207c40f18ee71da2136c88c96e2877301e4766836d0bb23b5476d836b1dba1744705846b0772172c1b28067017e00d40108027005a01ec30e862b1db2108c20a840d22221be436595cb053a3ba476985e50bd61a9c775812b1d9e02443a288210cc61864426462b8ba2263230ec3112dc517667d583b88ba300d401096748953034c23e447fae2a0a42235c3b91dd217ac2638eea877300d4240436da246136c77380791d9a12fc0f89111021a02fc26a8ee3012a4fc428d8ee529e64f2a13ac78511fd062e1878033269902e61b2829480f3008405c80d100f23bac1898ed9063a3b5414f94831c1501e613a80b902463b3c0488127024a02fc33f8ed9061e0db403c8ee903164c6c770418b9daa01a4268911128c101e61b680b90cfe3b641878ed500d2048c76783111dba0c3476b83b7024a0f4c13a8091017e3754a3083b91dc2175caa18edb1c1603cc03c8ed103162a5a1dcc0b901ca00d4a84436d82463b3c05c867f1db20c4476e830d1dae0edc1878ed50486039405f803527ca0adc30c862109663b8a158c5f112e109d605c80e502463b3c013802d03c207ac7688edd2c5a446418d8e0b2dca3b62061c3b3122d02e613a8127024a00d477480b908fe3b8205cc02d004e01ec13a80e701d202e476e80c31daa01a40918ecf012202fc01a82b11dd6175c33f84d11db25bdc88c8e0b1da2078476d874527360df421188211dc6594437c866306cf186425942b184ea3ba405c8edd024e04942f182b11dae19e409281270bc651ac33a42b1806a048c092812704ea00b4013807b01ce030c76a8ee90bc624dc07480b91dba01a47678091017e043415483670d4e0db43848ee703da1d0c3a393c1103e1fe41588ee30c5612ca1b6c07b22f20da61be8eda86cf1c141c89178856307b46eb8dd90876153c48b84a907721864311861d2d2e1be4a5d857c84eb02e476e80c31daa01a40918ecf0122049405f810d0042375c6ec84bf22220ac476b83691dc20db477584df09b23b9c77181ed0a9e148421d874327ba1d1c9e093d90ff2245c13a83e309520ee42e885d906cd0db633f8ed91db60f449c9436981863b5488882b11dae090c25f80d301723b7403481231d9e024405f810d09b6135426e8ee71dc63bac0f6854f0c421d1c1b487f907664c8caf98e0b053e3b6c9c98ed886cf147c30e92dc856302e476e82b11db60df4aa542b1897e034c05c8edd01863b5403481231d9e) (q (ReplayFast.packedGroup 6 0x172c45a4375884e3b4208cc1191dd10db676c8ed304ff0c34b86423b867e0b341594205ae523b8a08cc27f1d9a0db477582051dc217ac8b98ea3006e009408c8ee32c9e4ce47738ed512fa5752102c36d1dd6081476c898b222258b4768827f1d9a078c03384c304ea3b9411d8169126a26049fb8edf1da60dd49ee93d9202a095a1bac0931dae0a6c76a85ed240508ee13f8ecd00220dd42928ee7047602449ba8ece847758b4768827f1d9a44441028ed91316130c0f1806727ba4f641bd823b27ee59cc76a437b840a3b644c5827f1d9a58b4768911104ea57521bad62d1da209fc7669111040a3b644c582751dca130c0f1837b06ea521a1bdc2051db2262c13f8ecd098658b476881e3222209d47728013088e0dd62438edf2b92260213ac4c303c605cc246851d04ea004ca43436d840a5aca13ac173091a09d218ac5f31f86120a102cedb030a3b7c13f8ecd280e3b9418a851d0a363b841028ee6862b3b94249962d1da21644696427f802201eca9f816084eb078c28e844684af130c24395268477130c04589812672034476f8023090e10dc14985cb08e907161908eeb09b23b8c26f8ee70a4210ec04a823900d6444425f801100f6375c6ec827d0496094c7698ed705f20b3c0e2874527ba438ca3b93d91fa611cc23a86232e06148c28f85250e7e3b341da838c838b0dd40f881f32e21055677493bd04ad052e938812b821202fe76880b99db60d941c0837b07060ddc76691db1db901e62cf85c680ef0c742f688c6804f10fc8b9401983ce457a008c03506da3b8400884bf09921762008c0771dd604ac76a80111dce009c01680191da258b47418fac803301dc77581c5222200641b68ee100f23b3405f810d0042078c1cd87412886382a03bc0111dce0ebc888801906da3b8403c8ecd017e0434010802d00f619fc76c80771da2078c1cd8e0b2dee041c26b93bb1dc605a404a874080ef0ebc33f8ed9003201e4766812b1daa444405f836d1dc2175c0aa4019a2220db477080791d9a04ac76a80111dce0434013802d0032078c0f7814b1da23b74b1682751c1603d47758ee30bae10ec03b829f10ee3b643f6910f084e4c74b38972b1db501de0729300803301dc76e801906220c7cb1b8ed8803300640e2847f1dd5006603c8ecd02563b5400c8edb06ca01dc76e836d1dc2147477280b91d9e019c05f807b28c24f9413f823b1db2108c7be840d1dae0ecca2782cd067908ee14d829f0af23b4a00cc0771dba0044773846b062a3bac0e284df0e125be400c407786da3b8403c8ecd02563b5403380bf021a0dac18a8eeb038a51849e5801908de05a40958ed500f23b34033810d00420a0438b80772672382a00cc0791d9a02fc08693cb02d2019c9ee93f327b204ac76a836d1dc20a2400c823b08ea3b4c03e93f71c150c56235812b1daa0db477080791d9a019c05f810d0bae11fc9ee93cb27b24fcc18a447f86da3b840958ed50bae19440088ee7006a009c016807b012602543cb8ed71dc6135c25980e7299e18c4a4a446b82563b540088ee706da3b8401a807b01ca11ac04980951dae3b8c18c84b31dd6162431885d7292a1e5a235c46b1db203440958ed500f23b3405f810d00424f2c0b4829f2776382a235c12b1daa0db477080791d9a019c05f8313061a3bac76b85d701264e5c47f43af80220ebc773412b80223b9c09583af81ca01ec2c0412b81723b3c09580350042009c016803305220a4cb4785e71dd109d626f870929e103d626b9300802300cc0088ed501ea0c6c9a68274871f22cc3b0427580223b5407a831b00f23b340f8836d1dc2149405c8ecf025604a405f810d00660f7c3ad87f122224fc4049809500263b5c7718479078e172c9e982990c620e3c35340f59dba0db4770810d00f23b3407a83df0eb61fc49e780111daa07c42928067017e44449f896e92e6103d60088ed506ca00cc23f401180f23b34008836b01ea3b72008c36d1dc211ac77585d700f23b340f88525017e0434888801127e103d62708ed101ea3b641b68ee108d63bac2eb82750aba02e476780791d9a02fc086807b06ca3b6c2118f7d082a3b5ca9d8093075e03cc8c58e0a875f07c429283af0e81138607a8ed906da3b842358eeb0bae138413ac36d1dc201e4766810d061a0c4476b8edd06d609d41ef44e1a2220db4770846b1dd6175c07a8ed900f23b3429280bf02ab055476e8edb084650ea235c0f51db201e476681f106da3b8429280bf021a01ec88881c50e824fc4235816906d63b4476e842709c1071601a81c488d703d476c911100f23b340f8836d1dc2149405f810d0e824fc40b8893506d6382c78d8edc81eb01e476681f106da3b8429280bf021a008407a829f1c1658b4768867f1dd611aca21874088d700cc04980951dae3b8c23584e38c5e2962235c0b91d9e0db477080791d9a04341d983c71dba0dac1ef94ff09cd071604980951dae3b8c0c5c4d927fd02e61b68ee100f23b3403380bf012207a405c8ed50ade3b6423580f50b96062c7738525099e5a543a381690fe211e421b8edf053e2604705418b83163bac0e28edd0e1200b42b78ed90a4e009c03d80f509c6533c0734579aa72382a0e2c56f1db202e476a80791d9a0dac0e2456f83163bac05c8ed500f23b340f4809106da3b8405f810d004e00b403d83132222) (ReplayFast.packedGroup 6 0x3b54b559700800b565c00780051daa0026b00807b1d9a01dc07480d10232382c148829727223b4c1508ed91dd204242f98ed11dc2051c1cd4005801e01ec766807701d2034c08c8e0b00ca0a7c14e8ed91dd23b4c76d810908463b440b881e302561fcc9ee872727b221e400a8edf001200149e5828710ee0042095c07b1d9a01dc0848ed103c60464705817101260244af4815e802b01dc07480d30232382c43c807f1dbe123c008d5451dc1003e03d8ecd00ee03a406981191c16019476e81ef00223b640848ed102e2003c76a836b053a3ba400a8ed2801f004476c800f1dba010608c8e0b271e3b4c0208077029601ec76681091da205c40f780e900ca50a44768ee904aa3b5c2f896e90e5647a2008c00f0232382c150829f00223b4c1258ed4810f0344148401180ee034408c8e0b053e0a4476a400f9dba021c76a8193001e3b7c00880931dae094c04a8ee300ee03343a78ed30232382c09596bc801f064c007800306ca01ec76681ef00ee03a408c8e0b02aa3b640848ed1092a05c4900807e82ab064c0498ed71dd20554901419380f63b340f7807701d2034408c8e0b00ca4f749ec812b03263b6476f82a11dd23b4c4ab91b31dc2172c12b41938232382c03b80cd019600440958ed91db60ddc1c1956104963f8a095c077023204ac705408786ca01ec7668edd03de01dc07480d30232382c0328087053a0a7c7698ee91db200560af87f327ba4f2c39393f3000a005443c807f05123b7c24785cb0b063b820afc07700f63b3407481191c16024c0078ed7029a461c98e8edf0e5a21e2043c07b1d9a01dc08c8e0b02e23b4408496e280f7004403d81672da2021c0af8ed8810f004403d8167010e0da476e408780ee042476880871dc2004403d816702c2565c0b4836501d20464705806503ca064c76a829d1da606ec2e585d71dd63ba40e28edf2dde21e4771872b23a637f20e2c5bf0c2106ee03b80e90232382c14e8ed302123b440f2806508ce3b7c7749187040a3b5a0c9c01100f658a40b34087802201ec0b08193002201ec0b3816100ee034c08c80871dd606ec76c810903660e141bc96250bd63ba2043c08703763b62043c1191c163b9424c801100f605840b4816700ee03a406980cd019604240d9838506f25bd4b1282830e4e021c01c803b00fd06ee08c801100f6058403b83212dce042a05fc18d02c101de03b80bf1daa057e08c898c817f01dcb898ee900ee02fc0aac5ed2c6d02fe0aa8ee100ee0c8403d96b30526071446340779db23ba403b80bf1daa0c3c0aac5f302a902fe76c807700e601ec0dd80bf098e13047758ee30626027407340bf847606ec05f8ed70602024c08c8e0b1db6444476c807700e60dec032807b27ba4fcc47f836502be3bac18994bd01ce1efc21195d282bf3b641bd80bf1dae0c0488881191c16019411d809327ba4fcc47f8365037601dc039801100f6057c771809d01ce0c441d78edc82bf3b641bd80bf1dae0c0488881191c16019411d809327ba4fcc47f874528ee1d1c3e7824302be18841888663056e0fac76e423b9db63b649178986837702fc76b8243060204647058edb22223b6403b806501ca12fc26d84d509ba3b9c7718eeb02be50dc0f88ecc82bf024c3a29477047502fe08c8e0b053a0db203bc0bf1dc20dec03d815f1dc601dc76b809b296252b476a830900de3b3408c8e0b03764e6c183838c8377078c0f7837480ef3b841bd81191c16057c771949b0fde1c6c1da80771daa0c0447f82b527360d94abe8ecc80ef0ed41548ee106f60464705815f1dc6526c3f487f5017e3ba403d807122e20c3c46d8077295a18ec79b8eeb01320c1431092f91d9e4e6c0dd89b0876b057c7718ee1076a50c476a43b586f60464705949b0fd24f941218301273652f476d8eeb130e0acc188947c82bf3b8426181191c16444405f8065002201ec04e94ad1daa057c1848ed7068252f476d83111dd63b744c396e927e633ac1b283af86d65a7a184c07b148a52c20afc0bf00f60274a568ed51dc2130c888837b0232382c032815f1dd60c4c073802900de3b3415a8ed70c5e0f6416586f907f21f2476e42b589860464705911100ca3b6c2118edd130e0dac102d6e927e623fa0afc4c30232382c247911106f60194008807b06120a747698edb0852108c7688edd03ca09fc76b8a252dd24f649f9847519d600241b2815f00fd02fe77080e50682529c25f837b0232382c05f8ed52c7e3b4407982051dd6137c26c82b51dce3b8c9ec809522ba0e36b518edc840b04647058309053a3b4c76d82e508463b5c4c383ed2736081215ac1191c1613642e840bfa94e3ba4a4585ed1dd6039477481191c160ad477383ed1dae23b4b2180be86eb0dd476e437b871a4f9c774838d297a3bac1bd8ed50bae3b842e58ea31dc604647058ed7075e4e3476f43af8c421334021849529ae25d42d78610871b0dec76a85cb1dd20e34a8c833f1dd60394188830d0bae3b842c18edf0c2a1844751935d049204647058495235d0e361bd8ed5066e172c77481191c161854308838d1dc2175c2248eeb053a3b4c17296a327924ba433884d904910e362e5837b1daa01ec751838d09b60ebc26e8eea875f3b9c77184c1012a444420c81191c16019418496a31dba1bec0f987450f9a0a1c1f9438d80e6039c018950886f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1447d44e1b84ce58e2296d26d0a5a473a705c70d1d061c3a702c09305f24f726fec2bf04810ed6326832b04ce0ed26fac5190a3641f2464c2692b0a23226f8c64710f537862be860a9bb31bc43798bdc9baf1aac32290b294af0f5c9828a5695971aac5654dd5840607226e9c6a91e6132dea118cb69b8f04149ea49f993f23cb40e68f14934f007c4d3485f87b6371a2cac59510bd2a465828131152137460b98e1a9b8f107ca16941a9b87191c3228d789b5318f4485402d805a04f26c8c6450c8e32fa6c5c6450cc5360e0dc96412821353e36983a89a1b04c46864d0f9f925b6c81d4abb84d22aea686c2131e3131fe351860a989b18fc6c04af798422bdc10b8bea968b191455a4ad1860e0c0c8d84935926a34345a2821315a129060e6969291273134a7e480b8d3e1a94b85461f824a5cb2294c4f70ae214a2270c3eb109d0fce97395a50d4618cc1f9446b8d6e1ac463f43f39a321524687816907e6353c29784e1068a118c23584f70d6a1aa437885710a52201c405881510be224c520861f2b01353e29784e11a9e34b46b3c4ed1aa9353e6a784f11a6d353e27895bb1a35138627088a39b063642270c4630d6a13dc2708d671b89138627b86b50abe37821f9c3f31a9e13c46e143f38a5e118c27083f309c214bc231855f1b16228c2788d269b171aec23544e189c2364a6c1c4f11a65138669a84eb1ab90fce1f984e11ade1aec4514d678ae23782451c4f72b1a228a68ccd191abf596469c4d5389e236a268cc4f109da3582687c47d09b61204ad288b2827704e409d80389317056470247a583c2262a1c2c6b90f490d561aa838499d7133cb97427581f609d2655c6bb2aa1237636488dc85bb190c16e4c4785423462612c09319552a8e0708aa2930713244c14c09896a5c7a5d8c4c3297117fe2ff971c973706749e240bf83f202fa50ec709143923560c188d496631694716495981d6256221ec16f08790f9628c83e4900b0e7c4024a738da629ca589c4072d81161626b8584957718fc7d247838d5a1e0a558c64d25bd2a8e1ff9620952f05bcb4e4a738d62374252ac3532afd29166958d3b0ace34e2512c6330c7213749a049c384e651bc13b49a1820219da4c6c05d26ed262e0768e66930f07a44d0497d863218bc3c949718d3a479211dc23b091a3ab211dc23b09261264754423b84764a2a4abc69b0d46139a49bc31b052d24d649a821504322c4a49aca731545245e2a094252705244e2a49028921730242778c2491ff1b046fa48dba83a3fe245ac1fd29dd21e63f88256841f083c9f7425d851a0972426c69506e121061a7901e90531aec1ed944914aa4da2411c6cd2b3a0d44202948c903f06e4b084811a1361b5a3fcc65708211fbe32488608f9f183450c47c98c9257ba2fac2510b7617d2391cbf917ce1c8c5e247a58b3619742ee478981524b4417143d9865a0f623c3c66509c91e162d285a905951da631c8633063219e23aec09327f916262c48ef11de505fe0a2817e85830b0412e474f87f219949ae4747a21a413c0b88e788e7f04c4afb47398d8a06da2f8c5f10e1d1c8e1f088c28e370fe42f895bc8cc709a431d44578092115c3f280ac8c771ab443186f7106a1ec442085b28c6314cc7fc462d87b61c02315c9fb29d210444fa462383c6087a310c179122518761a496528bfb17b445745f1885a10ac741870c877b22343de88152c920ef22ecc4b71d55174605290888b13027c778903f05b241622c1c0f1007a3a1ca4d457d850611f22bcc101016d15be32a90348a4f133c2c6851908e6450c2a245238d961c3a290c3d707d633b2265c4cb20b9147e15f92d52a2913366fa872320ad11fe32586411b99047608e81c688d711ac6af8d9509d634da235c47f08d61434297857f099a359c6c18d7109ee15242af8abb042a147c638934f101220a4452451f9ae22aec10a8c0d02623f1c11883a11ffd1336266847f08d613b469d84a11aa615246a28ab10abe08548ee417f826205fc3ae895289cf0a0c24044e19b8e1524569447f88fe13366e284f11aa111fe425863d0a5e4ec2237c641276111ae59884ef168d11269208c46888f18e426c892a87e7362c6e343ed87da0fcc72c829d22150fce150829b1ca90fb687f8e53053e43ea1f4c3c71fa10f66324865707d249f21dac7a50b650ebe32393f887371ab4971438da3e246b414e8eca870b35d479b83f70246480c1ce43838d1e4b5a1bdc2130262515a1bad24523fe0edc872436d8c8a3c7a1b4d05b21610c4601a802502790c265d884ef17350b9e04e84d721e9005600a8f5b1e7a0b3c7a642b79b0e159c6d142b5840654aa12acffd04aa3e4c0bd8e3c84ab05d40b78e2684a759fc31a4243a14e3b240b6901c84773ab424a8eb4840b1b240ddc8d7072d02e626d80b88327270c899415f85b654341ae41558c7a576a0a5c6510481051e27b8df082574c44acc4119a1260bb432887ea817308242c3407b857e18e203bc6a30d360e52020c4c503e61fca00ac01523f20b548c8401585b20b448c1401181f61ce2007c6710cf2136431c400982060b9c8774005800a046470580091daa0bec1838301053a3b6476e8ed71da63b6c21196f08013003c7688005018e046470580091dba0bf476c80b90081002600280c70011003e03b81091db2001417e8edd05f6) (ReplayFast.packedGroup 6 0x69c7b040c782a6031c062805325de03448d993f70496021c76d85e70d9e05a41b280e91b8e023c2218fc122ae043c26393cb03d207bc0f890b7227a12148a9444382a6031c033805308da092c04393f725de03448d98edb1ff603140b4836501d2078c1ee9013200e131c25e80491daa4fba1eec1e3011e043c1ee93cb098e3bc20a9c0530496021c97780d123663b6c7fd80c7018a014c97780d123664fdc12580870b9603a43cc8dc708da054c221844d04ae1fb498e84d1033606747b244d186ca0014440867f1e5d1136221846d27ee3dbc0d38f5e8887092c029808727ee371c97780e901a246cc2e580c5018e130c76d85e70d9e05a41b2808f0716110c0ce81a7089a3efc08793cb03d207bc0f890b522764524242cf4b07d23f44acd94ce889b130c0f193cb021e3fda221c4c302d20d948a381e32796043c805819b24990e2e12b83870fd216bc39994d1059a020a0a9c05302a6067491d91251eb248940f1808f090e13420a9c16906ca09dc2d78153000a3c747a985611101054e261808f070e447c7f581e32969031e02992ef01a246cc9fb824b010e3b6c2e587991b8e11b40638153071640bc77a906b033a09dc7c885bf03a641947b685cf04ad0e2e02992ef01a246cc12580871db6031c0a985cb08da09dc2d785bf0cfe3bf48468387897a0124243843704ae1f7c22c4153a7ee1e644718191242619fc93440c79daa4fdc0639091034e41c2063d3f702d21e646e3846d14d6060c4718191158e403c7ba927522a2074c34c40c580a64fdc125808706ca1e646e3846d018a475c16680c702a60e2c535819124ea0bf4914415382a60bfc7bc92a122ae15340ce901282a748a48908f55033a3b72063c799018a014c97780d1236601b412580871db6179c8eb86cf01a6033c236825f0a5e0e1ca69860d018e3b840a985810e26110c18582ff2435110e6c992a48717425c17f9066870f14bc3cc80c500a64bbc06891b300da032c12580871db6179c8eb86cf08da031c77081532e420e2c84b830b20f9054e1258053010e4bbc06891b30d9e371c9fb8a6b27860e1c22681ac818f032c1a89720818b475c062805325de03448d993f70496021c76d85cb02d20d946e38443090a031c0a99165033a09dc7e585bf021e45342b0814c82a711b49fb805325de092c04382cd01a246cc2e5815303360674934415386ca09dc2df81530a9a22047b8856190f21d6a0a9c005201a3aac12b40c7818e03140b48152890b110c02992ef01a246cc9fb824b010e03142e5816906ca121428e848d1dad1216221805327ee092c04382cd06ca1e646e3846d090a014c97780cb049601b406891b3010e3b6c2f386cf0e75121617f830b0ac2447490f854d033a3fa2221d3f70f32121418582ff08861e945358191243d1e9602992ef01a246cc03680cb0496021c76d85e70d9e1e64831873ba57e3d2a221c48505fe0c2c02992ef01a246cc9fb80cb0496021c76d8f15059a031c2f386cf0b9605a43cc8dc708da14bc39d90631dc64f0c1c38f4b091a06b4713844d086a110c77080a5078e1e9239dc2ff061603149fb81690f32371c2368a6b0306158488e8fe90b2201140e9822c890b1e64242906f11c64862242d3f7059a031c17e8f1b090a29ac4719246890b3c6402992ef01a246cc9fb80cb0496021c76d85e70d9e172c0748dc708da3bf4842848d27860e1c7a581ad1c4e113421a8443213e029439d848521193c6e0c881a720f53c668528a6b25093c56166805327ee092c04383650f32371c2368f151e5a3c6478d88e3032249a2796cf2d060a0bfc88b8f4523ee15340ce8fe09e5b3cb417c920d1e9e446c0ce854d1fc93cb691d8f5d225206742a68ff49e371e6478c8f2c9e2b014c97780d12366092c04385cb27ee05a43cc8f151e323c6c796d05f05f241ba78dc05325de03448d985e70496021c36780cb00da5c8a78cc79906160c1417f905914d647ca78ac0c7018a054e1b2851d02a61d6c3f8848d08ed3b5e76b81529df707c4292973919d53be604893d6889b0274353844d1c4d3bce26b8da69de34a4425e8f789ddf453425e8f2e9dc318cc77040198b1e00626c9c51b0b1630446c98cc72cd23652235c6b508d53bae26084b709e650e40574d038666340a268c43709a13ba628e851b24553b9e77385250a3649d2773d2770a3a4a023e3c6a10a25134603584d127b519860f58661076e1f1c9dc81c29dcb01b40c1815912f600e276fcedf20c13b8e817859120d53b869e982f08f4b1e9407880fb1ddd1e9639d84f30ffe20049ec877f08ea1e948438ef9090a423a76fc67f20f524c602982770b3a24c22e8c6b511a5029605285d1097a3bea39dc7350e764f64401847509e642442c890329dbb15347f647a5a452448486c8f550b221e9276dc24b232a09da76cc04503a241ca76bc4d11efd3b5616691d69da7014c13b48e3831e0e044714ed1a2d245542eb91149d9f1bbc416487f80f6136443f4ecd80b209da765c5ad057a18d2764c2bf05e13ab65d88eab8b9e020a492c09705de2492754c09b26913a1e04894668033130407d8019294916d62cb82690b693a0e6138571182139beaad8dba8c4b158c2af8d36897712ec25a86249ccf3e3c36a4e5987f20f2a72ac6ed1cdd38f60f381f1207538b62c595e6810f021c9774e2780da)) (q (ReplayFast.packedGroup 6 0x4ea4c5c01d1315266600e8a2492d300747da45f1803a17c2173c01d05cd23c600e968e91cf00745214279803a09e246dc01d2bc922b600e96ca91370074b5d4889803a3e6241ec01d2d01202e00e95ca8eaf00743ab47ab803a3d5a073c01d01cd00e600e80388e3f007495f467b908a20ea318c217204918ae2af88da8bb34b9c30544078742101c62b45b5864247022c4c1b727611056a00881e862f0b2c52c83170e19101e5fa891d1a810f7e35a8d2e871b4a64949854f21d50dae15f956d00f50d3630a85c282c700740b14235846650ca0fac4070cd61c320a5c2a9029506de3788d5e81b7199445940a1878e0722038c5251d5901b6b4281608057176470b401d8056007403681f5036d01b6a74841500d901be31e93b080db5bcc00e89e50a66283c4fd806d12d245ac11a83d513ea5b84444406d93ca18c4439882b10d61ea44fd853327f607d4050806d12a62594097825f01b6142c7528ef680db01c4036806f12ca097ca2f850b1d490d2e32088ac829312d42a9406f803a01c4037806d03620524b4d40dfa3523b0c14e91ea81b7007406f80db00de01b40d584251465089e143883c84433f5c712829d1f9d02f611380bd04410d060a283472b1d08de71b829b1c6903761f689c102fa05cc0a0829b1c6d033614e904c80e7384479c81750b11018e33a870a803b007401540298d6629aa00ec237019a0e8c4fd89bb00e601c403794e927f6007413489e900521b3c2ce860b0666194403183d521620d444cc83db13ea202ca73863d2caa2042031c9bb083a18ac3eb880b0e42539c31e8682805308dc06683a329d24fec00e861513f609a44f4825f137601c4037806d188e170c77686a30d3627ac1ce86b32b11007611b80cd27f60e8ca7489fb06ca0074014834106d627aca9b86b310d621c441887a9107e0d74a078695068a0d2c1a68999145227d403180dd04e20f7c2ed838d0bb90f7e328865d1bfa27b21c6c9fb145227d44f594e901be01bc2eb87ab0c560f541e589db057e533429290a881bb037c06e807300e201b48d3917723de175c33d838c80c727ec9fd889b00e601c4037806d00c6007401489e904ee16d48d38e7522ee412c02184370f561c5c3a983de86d727ec03980710d9e181c50a85a513d2542ca734341937608dc06693fb074653a44fd861506661b3c1a0835d0f6221d4b2a86d6868301c403783450d1a1c7a066c9fb11ce27c44b480dd019a01c4036836b11e20d0452948f193f625a49fd834713760074014825f04ee54c4b3787a713d61ecc36082872cce0dc44fa83d52c164f221b5d3fb13f626ec00e802913b60dac12f82772a6259bc3d689eb0f1a0ccc95c436b846e1b8c4fd89bb01ba0334039807100de0d04199836b04d227a4b3788f113d50dae038806f2082408c1b5916c94d718f4329881094a31bc443049719dce420a4a0c53311b524c605e807e91e30a1c82691bb0a3a46fa473cd4f046d238e0f3821e8f57175ca04441582d200aa11bc9bb27f608dc20a94e913f627944738a511e66238c3d5896891cf27ec039806f00da06c429788f113b6085c46d90310a4a44ba471c07100de0e4c1ea88e68f574b0443a87db12ca108412f832111c510563d5841500de01c44b896d92aca598472692fa8f5727ec3d5894090f321e48c947ab93761054364806f00e20e641a2839307aa0374066806d0682238c199825f1d1641840b887aa882b54a406e80db14d610544dd80cd068224c4a764a6ba5f61524015493187c20ccc90748e380e201b450d48798bae466a405c07300e216943efc66529291e961508e7e83ff3b9c84041cb8396048c7cb81ff2ac50f2635383c913211c6e1fc95d30e351ceeb5d85f08d3318cc31c8319132117de18b880a8bcf430c81e45cf89e213bc6564561929254849e444d1a5ce37ca263c6c9122512a6b1595ff0d05127e2d1824b0b85121625b886e889b3a249894443975645f21c5c38b093d0f7659e8b330ae22d1a1c5cf1703a6073477f4315983e3a0c60c41539ed2074c89b40c78b22459a062c43f0951021e029824b25de034406991b3010e0c54aa28930810f01b4029824b010e4bbc06580d123661b3c06285f70bda09dcb9096b12d0103161258053010e4bbc06891b30b964fdc0b480e901a6033c3cc8dc708da3b6c0628ffb018e11340a983dd08860e2c33f906487170e2c33f8ef488873bf41c5908c87bb130c246836504ea147477d847727b21ffc22184f307ba3bba221c52f0b023cac1c5915a87bb19fc279911f097a3c720a9c46d0f32054c7bc867f1ea9054e02992ef01a246cc9fb824b010e3b6c063844d0f323fec6e381532066425c1ee85910cfe110a226c52f00a6092c04393f725de3fec0658ee4888705a48339221030612f48228fec87bb054c3cc83dd03ca19fc8338a6b24350f7602992ef01a246cc03680cb0496021c76d85e70d9e371cb91903282a71e646e3815322ae19fc890415380a611b4125808727ee4bbc06891b31db63fec062816906ca03a41ee81532026066c92d415388da014c97780e90496021c1b293f702d203143cc80d123663b6c7fd83dd03c6019c04784c70fe61cc40a9867f1fd9054e029824b010e4fdc97780d123663b6c7fd819b23ae0b340419248818f4fdc0a980c70336067492a40c782a611b49fb80c71eea) (q (ReplayFast.packedGroup 6 0x29642fb870c9dc311b40c282f4961f13dc5874edd8c7a20b276dc6ef0c7a392276cc2692a613b5e35488609dab13b45934bed842a2dea55bcacf09de2ada5bcc32d16f12d4617994c905e92bd6377806e953f0a1c5f6464384d2099c5a846018c8619045b143d38c020f4a531d53d14c51cfe57a9501153e3422201c4030e7d001e1fc8006924b026c4924ecd81e23b62294c6bb0a510e0e3438382844703ec1114ebb840202822d8c6450b6117de1e185f68c3f0e2430f4ead8d5a42ca755c3c71fb928063778a00888f111c31a420587420812266c6c1099906fe0f581be9627038458946f58c8a4b5a1c1c6f50705160e25b85829d5303e4b75401183ce0042587c6ad2a99088e0f382228c13574c304489d8de6227246dd5d311b52bd65878a6f04322d02531ca6315e93a46a258b549d13494424392589d071a744f44e7f82da428a73accdd276139be7248c8a9ca714f42a18e90912f1954429888d112e1a0a726c3f91641389e4478eba8a77593429d4e25819254840fc842c903f13dc2b8881e9c2306c4708972c8a470fe42914e198d6a1adc63b4e178caa372a708c1b3023606c260fcd85183d2a6ea928db894e31a947214a4fa9f229c2510ca211536293c8564bd18d6e2f426c9c6b31b250ade15b856328b5382e57e864116013786068822e993f1bb43778c9e9b271ad435b8c78988f311c1764d7b82020bc24e0c2031381357e1328964971b18f43248b8c989f16f46274d4f8d6a1acc60a4d4792de3dec3854d438482092433484ac8527480c149406d81c201b2506c59d141a10fcad34d278de259647ed4c6188ba3182392c72519552e5e3248647172d33961a88f6a99af18f43238d7a872b0f541ca430f81a219da149c293061e0bb265bc42d02120cfa630c59d08be2d1a129d20304a50fee06880b482b70e7c1fd815b0725317e0ac88e698b3249c1098217159d313e28186a6988f54cc17843998d460e62619d3f7130217221ccc69b07320e5c24f96989587034c07182328a8315042998ac2832f5ae40cb936a94cf1bcc5334c1f9cde36825fdd5831a810da61a883f71aea3cdca428368968f1c7c4784395872a063c1ce41bb86a206ec1e64b3d85da3b341784b1d8412039a582c34309be248a563c35107ee52346ba47898c9e1e22556c3f708592aa6a078f4128912a463238a509513235c1ce4a838cde19b40734a7f8dda4e22535c6ed0dde3732533c6ef19ad293608d839893e720f435347eb83ae1fac43589f30d5206dca594a15875a499a4f9cc59036e285472449f182d6313a4f2c7b32bd50ef61f596b50ac606e41de4933a0d22fc2432ca450ac615c469642ab8ac60aaa40dc1b91035210632293f8903721ec9f688648fd71b5ca0d86b718c114863f58c430fd6148465048138cce24cc26a84e48fd732dc1eb942318c11d3e2ec84e48593477c164473f86a2080c1e6462ba90a0e72203d533020210ba1efc5330c550d3e409855882ff085429a817e83af075c4f283df0e7206dc50a87eb0e7e1aac1a78a7f068e1bdc3d8826906b90d3e4f283df0e72075c50a87eb0e9e1cfc40d834f0d561b140db884107aa4d749e4855d13e2279c20385f093e31aac4f9440797ea101c33289f0908306dc43d86f70f661ec442089a517e11d3e4f283df0e72075c50a87eb0e7e1b14ade855d0d561ce40db874f13e7085437b8a4d0f622694541474f8d8a1c6c5fa8407068e1d3c4f8481b836e29ac5eb473f836e2ab439f8bf68fd72c7457785b5836e362a0ebc9e507be1b1450a85b50d561fac0eb83a107fa0d0c70a85f083af1ce40db8a8918ae2f1410a81310dee1dd40eb81b5103630ccb25933c903704c40db92348fd706dc4798aef16362bec1d0937907fa0d0c49189690a5e15743288b0510364c8410687210fd610c22daca1513ca0f7c39c81b7163a2ab462c8d3d17ee08549bc83430d5a14bc2ae881a882b0f54af643df93ca10541ef8645036e1aac37b87b10b6a27cc62f8bfb068e525c1ae49f393e615561fe85548b6b279420a83df0c8a06dc35588630e422b1c1cf85b48aab1b341cf85f0882b0f7c35589e5036e285453386f70f6210545578bfb026209a41b14415836e1aac37b87b110f64d6c469868b0d5e1adc35a8aa9082a32bcade855d158e567c2aa4415836e10545484aa9836e2fcc55481311ba516d61fe8923085619442da4b2194be1c32533ca1507be1aac0db8b2114ce20b443592c5162d290e4178843206928a6365871a93cb279467281b7145127964f281b7142a2cf43558a42967b06dc5fb86ad14870ccc4f6d63126d927961ef81b7148627940db8d8b13d92b1e32281b7129e234a1efca151a8e06dc1ef88d295232a24b638bc494d72a44afb4a438d5606dca638a339a8613bc6934a299b162f9a1bdc33306f5289692c8f6924d641e40389250942b191c3228d208283050450a910502ea40aa50ac1411ca5283e33f8ea09377109c4dd410b8216226a1a0c4f7068127ee4fd84b7096a3d7a4fdd24b097a3d8a015c02b096a12f470c400787fa001c44d49f58e1e574438649f19f6e34fa1a0c6c3068127b6aef8bf493d74eb42be49e98d421a946f049e59b162fea4edc3f92b7a587c38649c1a6c2071c1ac9350803b0074754473b803a1cea38dc01d0e35263600e898c93770074705413b803a) (ReplayFast.packedGroup 6 0x35827d6cfcb1f7e3eb27e5c6471f8613b47e4c1b72a2d2f365e38bcd09d62f127e1d5e11f513efe32384eb0b113ea67e18c0297473ea45d1853d1d2e14f40db8b911c912e8e7d48f7f17463ed66338fad89da315a5d1c6b70dae21ac3d495991f562e8a7d4cfad1f6a3ea27dcc6d710d61ea4ad6869111a52e8e5d1853d036e39245b04ba396d239243788ba29f6b3ed47df8fb89f8f3dfc7d44fc389da3f06af08bf49f7f13c42c44fb9971213b45c94fb584ca1e0a7d6cfab0c8e19242788b829f57191c3248b929f533e942c495e109da300a7d2c6470c922d52579cc0f03722bca7cec63d0c8e349429e8d6c9f33191c61a4ecf9d9e21aa7cad60f10593e4e354882d276a1bbc6c04f919a8a13b46b84f7f9efe14f4aef4f8f845208ac7ad4447857e111a333c2bd1d96092433384ac8a4311242908469149d3dfe608853717e93df60d981af03f2059a7bdc135020a06b27bcc6871c612e46324864717222e0a7bad1ef0da618527b8c49b0ca237ca7b7c62b07990c3eb5b830f05953dae90196028b8b18542e24b6d8c7a2db27b2c5352b25231e324864716e1179e2f381d681af035406580d701b2231c9dd8a529ec7032c9778247055d3d8604d80970196035c9d74f5f8d9a03842058b209ebb19941204f5ba55a3d52643cc8703ad3a3615a93d09cf72ba473d829b1d193d66594891715691d3e2d2874e96ff0ccc5bf4f578b3e1b2c332874e9e8b19247a24a4394863c327aac66b0cd2039a7a9c6471ad117662d286cb0cca3d4c2ec8786862f477c18b44a187fe5b12156c4a105592dfe1968b7e9ea719947a7c8ed21253d3636586650f0e036c38684d70802160242bc6a910ad19ee1338f2c855b0ab433d962a9e972c44aa7962a9e8f18548f74f45865a2042085c10b085d3d0655190e89e7b1924b0943d1857e0f4278dd6c90ce93b5606593ba947313c476a43978d9a0e5ca38870e945f350c2208248800b28e4517800484f74b6c13d870c9d7b22643854cbb92921c3a100c1c90402080c387476d8eda32ea255c4ab1d6f19a43194ea39d6e2882730c4ad131e3c6a509c5370a7a284a711ce610799285e50b8e2280c716040314ae784322b9a717c6b50d66365a653c6891e592b9e1098ae687af0f5c61d8ca69c4735e43278bb887a30f44a2c811c814b038416294588057388c015816d0149343e751952f0c652a966878aa51c5d3a9e753914502ee4012688c6490c8a29f266ad273092612349374ccd81ca53da2edc5970bb63af42d943d799aa34441eb8c92994b034406986788893333422483eb2482329277ec6ed29410ade15b8efc846b034c07182349e7357f46e24f33a43a0bb2798ce4919353cbe95b8a329aef191c3228d76968b191c5a24f2d8d56541a795c53115152a8662c8aa09e3719a43884ccf8de21bcc6674f19a8a636b278bc145214d385e3298e169e2b3a7c89b817120f13c063798cd89dff1924323864517290ade15b8db30abe367277ec2b71b813bee26b870a93af027404b89fb13ad3a5e74b8c52882f033c20b4e7fa03639fc7624a7587d629d214ec29d11713afe2a78ebe9a1f343c0bb81711f393bde49587689c47535c85c90089c43388414d8e22936f3bdc24984991d610c6e18d89b69c83414c7204ef7a52e12547624edb89ba1c2a552d6db1c89288655284ef15550a761c5829d1441398646b839298cb31947304eb789e23c02757d2e721e237ca74dc8ed0bfa090274bc4ef18ad397e72f8e789d2b01842304e93a39605d482747cb9d2a1f2a738d251097a3da217dd2af2bce3e0c91c91ed22c6079c262808f05f601a47084e61a4aa123c74d4e5f891e471a007c00f0c6927be97385eb1be5278e75784871d6d058e31a8637013a058a4cdd429202e10ba3d2c7a51f7239c414f918c8f4b46fc3d29174924339c424791a291e746a491b82a11d850abe4f789d71336248447982af13c5384607693a685ab45bc79f82d52361382e2138e109acb38442164d0781a203841174071a0ea49947b2925500e2493267fc2472461323e17295f4990f11f411d4c7b85064c642be4a45863e500a432c865148a18946a2444d889a3c32520c03f007a001238eca410e39319624c848d1d2d318e959867f2471314624c8e9c988b3a7c247925898733a3c878953a8f971f2c9264b01828a3242520ce931e8d25b61468fa692d70c4c33a4825904a581a3e5ce9b091649523bbce6528f639823b6ccb90abe32f23a1c6b30d6a33fa340c64718d91806ae28a4128210fd632593f8826704cc3408c511602323c63d821707be321a198d40f187104ce34086ef0266180468341338d0204cc1988c670a66318a198c6ef0c82341a099c2cd0d021bbc9d886db0c82382c435887310ea3114633896d12d62f1c3b6882b0fb6085cb5c936b084213140f982fd06621d0c02087cb0e62359409993ef0eee31940dc8e5f07e9359636d886b0eda517407781dc9a0f1aa4430886d0dae1ad4adf84ef18c5229604d809724091a064528d071db61adc3238b2d1ada1a04a2248a59a0e3b6c35b86d710e620ac4528edb0d6e1b5c43686a914a239246d284eb036d22965968d6d1ab6085c29988a51ac9341e76d86b719ea191c68388d29de311b473c4eef84be229a4f2c9e510d13b9e2cd865d20ad3b964d082f4972314dc5c84ee38d3e)))) (q (q (ReplayFast.packedGroup 6 0x1a8ca888e288adb0e54420856c8adf01ec43f84ac8adb1ac437688d301363d4c7948d851f761f7ca044119823230342778c268ad70e7c5564417a81a234a1fac0d1082e10ba08cc3950cce506c43492c710d6211441886b1059a04644858f0d0c7e0fd44a38c0304c6375c898856f2b5215ac2b643f59062242c34985990e8504661fa941b10e21c8443586b11bae19145ec90cf057e0c8408c47df87aa1944b67456d8ada0cd48714743908a195425d41198232204432b8c068ccf026c315c3af18090e5604d862b072a285c70d83838706329c469439d8d1a0e74429462b81360e545dc8c2d04ca285c6dd87830a66366a1cec7a92b590e5604d839485c70cb417143959dfe4fe2146c31f085d065e9d689028137026c0cb828d1ec216742e387df253611747e742c788ba199c63042c18e3a275a146c1970b3a171c3ef81970b3a0b041ca8743051a0b1c12e8cd101362e6419e86a918c2218446993530d6a3dfc315968912490a360cb859d0b8e1f7c9198405032e0d443678c61051a0e74a42959c8e871f7c0cb82c1072a2e6469393b0872b47bc95680790cca31844f792ec85830b04ae681970fbe0b04369809b07620e54367859d255a01e4630835312d90b061608b9914aa1d0c354886111a64fe49a9868d0d6a2e84ad68c1694ab0b041cacb9910964ec2160c7df032e167404d91ef255a01e463089ef06a60a3497682c10ca2334c1ca8b9110ae234c9fc86b51a050e560cb859d0fbe01e49568c6106a60a3416086cf19a6026c52a850304ba0aa419e86db10d61ef49d88fa5118e1e941ca936494e7191c5ce4a13a65600724f4c35115120f32473c0f11dd51ee6324864716ed1d0e37686ef1b3d065e7ba87b9100a026c0cb8742900b1bc43778d891fb51d0e35486f711a61f6c35a86b30e862cdc3188d8e8f731b6c0cb8f750d5220144368ecf14a213bc6d241979eea3e747ba86db0fbe1ee4366809b0c8e18f40cb48238d9a0d442028f6f1ed6208a402d60f2761065e43a87db10e620ac6b68cf5032e2cb23dccf750f7229cc7ce884b11a51ee67ba86db10d61ee47c9863d1ada13c469247b99eea1b6c43586a90f724e142768d508f73191c9da4713a9ea2fea315ccc70a7a32ba2e2c169130116263238d58873318f43238d5a86d31bcc42b430f8c663bcc38942c981ca1ee213dc343160a3d7c2c0425b9a0e10ba0adcf371aea480c5a3409b8fbe01dc58289231fa2026c4b5859d0c562c141a1948f0b01026e3ef815b00ee0ff458283432b9a0e7c980843080ef026c0ad8fd10fbe1b4c13d833929be19dc2c4825b291618541fb85c300ee0e7cae642938a7a150c569427b82b63f44157836927f1026e7e887df0da609ec17682f505263bb404d859d1d4a4a6c22e867705924f4c2e2427b82b609ecae642afab6a3f5c6a2427b8fbe3f440ad86d304f60e7c1cc82af061e537a1ccc6d30fbe14bc30a85c908be0e62157ca13055d0e66a6f8615271a170c1cc8f6318bd0da65d7853d171909ee402839f06a235d47ee92c31b69096e19b82f30b12185412d415b84f63f443ef815b0b3a0da4315c3390b8e19dc2c4c2f3013616742e386cf2536117416496b70a0a477a1b4c15b0b3a09ec7e887df0da60da4b57825d241218aa0adc27b1fa21f7c369815b06720cdca6f86150cee117c2e18e5705e61a6c165809b06aa239a0adc27b1fa21f7c4f48fd11732056c3ef85891cea0d441fb8f3720b6388a0adc27b1fa21f7c4f487df1fa209ec5cc8cdd1e6e35d4ae1905b0066056c0e34b47a90a0e4a4f4c3fd0d9a248c1898a5e861f167463082c704b909ee3ef830f0b3a3f4413d82ed05ea171c4b1867700b6117416493d30b8a4cac1a145c58d9e034ca02847d0c150b2615d8b4684f71f7c187859d05921b3c7e8836904f609745cc86d30b8a18ae63094de8b8b3c449d842c98fbe0c3c7e883691fc509761a9825c858f1b3c82d82c725b60b2407289e8861f3f443ef86d30b8a0a4e1768293061d17162e287df0c560ff4215462b8da63f445cc85c50fbe3f7466e45c59fa21f7c369839f0c2a16241fe86cd12462c84068831d0116294a2c4c7df0da618547e88b99073e16242e2862b1fc72e6473a462b86a20fdc6ba8f6b0c55171634d85c50a9626049c6824685270d341494cdd99ba29ccab74fe1acda51c41c94fdd87ee55e41a6c69b06990c3e30a94df1cae0c3a1ccc3990b850a4e79b82bb07ee0d441498f6e9faf14dc6ca4fd180f2117495687df08be167c7ba8fcf8a0a23c2145c28b001d3f2e1fe86cd0be1330e31e864719853f26aec88d28d0318f43404fbf8c7a191c5964fad8c92191c5b14af595ea242a5d1cf4b18452c9e08382f48fbf3eb46808fad17461b4ca6f845f1e6623b47e186a90d6e1b5c43587bd1f921f7c593853d1f2b06dc4164b278d6e1b5c43587bd068e1b4ca6f845f1e661aa45938fbf1f291f7e1a386d329be117c79982a91f3a167c8f782bf0c2a27bc3ef8fcb0a7a32b46158d289f973efc5934fc98c8e1adc27681b711a53eb67d68fc918ce13c46294fc99f5a2e8c7e18fcb1f9e13c47e44fcf868e1b6c43587bd0da6537c22f8f33055213c458a863d1a4a0afc65683c1037234727e5cfc3068e1adc7d686db10d61ef45d186d329be117c7998b271f7e479c6b64fbf85520afc65e83c10372) (q (ReplayFast.packedGroup 6 0x130425a932c9aa34f1c9d98525099e51fc86a4d4f983e3c62574d2371dd241b428c9066819b03345748d4f053639ec28e8e369a9f39b428e8e3495d32ba4150829f1fa92a5e0fd81fd279105d60bd8f8702ea3e320bcce2b1f12353c54b81791c65353e7c48dd11c3d05ce0b990671dea1f9c8324d4ba35248dc14d91ea82e705cc6a54c278506351a066cc270a3a41040668e3a92e337d44b84d4b9e3a447c3f391209a4f22f455f40dd81ba1e9263dc4ff18f5340ea39961d004200d45a34b7986662de267ec57d04753376332874e998f0394a4f4ca79fbe39fc0b7817b1c89325e476927105dd317e289869d0dc93166a2a8b270115029605281c72aed313638f8512984f39ec8c44c23926e22bc9ae4a2d9172123c516415d89061204069815c949b0c4409e883d1499308674790f10e15306699b843296ab1a745aa4c1789be532a608d1c7099e4732533c6ab14cd303e30686e684bb0aec12e4c039e3654ea5fdd6992cfe4d72002c005146a12245164b5180f22d425f4d2032d320f2a442c8851dc929de53b842c947328e458d4be384de117ca6f49e393c6123c24a928c9777168c13685c6974b1a8494d871e92f70c444bd4ba39c123bf25d0cd7b188d19f6376939f0cfa568a579d30f15e52e76378855f105a58ea5c8c59f001d2e3624d958096ef1ad43598d8e96d7192432b8b6a96e719245b5d2072c2d255e4ab938d0b81266626a899896b71bb43788dac8497092c129421384262cca5acc6571b9929563678a54958f0cf430b919083bb4d540ee415b82b61b3c5634a77a79a10aa52fc64d14bd099e133826914ed0e5e0198353072d2d5e49183fd160a3d7c590896b1bc210c2102c35107ee08146ba4b558d421a947d34b4788c2144a556c35107ee46745564b3786a21f42598c351151257042028b208e4b1bb432b8724928f1b344a34af3a3be3cca544c351080a1f42533cacb262a42bc485826b177513ae6be84eb1a95297e376826b113f1aac44f4a55aa82046c1054a178ca23cf24ebc65512151e164158f648c0f1e149e9860692db3dec0d74947880a4ad244fc861113e3cb24a2c4db09ba1c42492c0372881215ea98890a908309cc08c467b8c9a19ea2ebcf430bae3dda3efd2790bae47621c1cfb111da2cc21b6c5af06da0e5412f84e907050e5604d87df072a2ca46b4811919e6085c6ab83df1ac51f7e04d83950c8e1f7c35a885711a51f7e04d83950c8e04644208b350fbe18c46c648578de213bc6d0484199fa34249cf86f11a09206e59a862d16111a2e43588750f521ef43ed86008b574fe479844178dda3c021cac4171e3e105c3458119072a2fa45788c03042e1f7c40d890b0dde16aa40dc6671d211f7e35487d30faa3de4416441781363ca4345809b082d1a2e1ca86451e3e2f6460186f30b574e7c5ff44178cce3bfa1cac64b1e3e192c1ca890b0dde234c35a84ef18210e563258383082e199c2d586f1072916ae2778c18882f16ac20b890b17c6192c35488d30d161ad45ed8c0f15e64b3a20bc5ab082d1d9e2d288f08b57192c78f4417882e192c35485ab0de6234c37b868d0d6a1f0c6a78fb105522bcc1e045ab9bb2234c35a8bda882f192c2d586f327f2105a2d5d3f917c913a632284e88b33374c34386911f7913a63238c0489770964771425d8b520972255c5ab0955100e379881a86d3106462c42b983d23be2131c55d1c59035e00f80d681830d0c49186cd07fa444c7428f3706a235d42aa82b926c2297c06089e8823313a43228f1f0232098c49184e906d2100c32284bb12162f8c2cc89230ca22c141a183fd0d52215c50083210552258c21782ef0aaa07f46838756897719946a784ba8a77308c2778c0689d3046413189230ca20da404d840309d21d9c34393b110ae0c844b185550a751d9e66788d28adb13bc65f44e9868615747a989ff0c8e15547ac4403960a0d0c49186cd07fa444c7428f3706a235d420188ad057200749b0842f14be04142f180c114a5098e08c83690ada0db4131811906d215b4aec84bb8c8a37644694263813604641b483f908fe3ca42b68f1f013604641b483f908fe3ca42b6890b179a16641fc83b3059a1adc5888f4b218e4b5c4358263108a12ec4a38c03180e1b2c291870d0ca219b44089035066a13a487181df0b0112ee588886b108a16641fc84bb0ca21c3436584ef174515b604d856d199e1f7c04d856d1ea636443238b291ac606e43b38d568adb0fe423f8f290ada1bbc3efce490f13322c2778c688adb325c6d58e4888ff0afc5859306872b099c2e88b5686d30da404d8eff1e3e0e545ac84ef16a90e56133838286d304642b689230e86026c77f865106d20e54343847f113a110c13284ef17290e5604d86d30ca23bfc1b483950c1e199453388d2872b026c77f894507290da65ad8bdf065a0da23a1c34312461b3479b8eab1ae915b604d86a90ada1a1c35b8c6915fe2dac4e88693865a1e222b6c56d1dfe234c7dc86f1174915b660284ef18410e5604d839488ff2dcc1968856872b2dcc1328de911a504661ca856d0232026c3498f1f08fe3132349cd7914d636ec23f8692872b0e541b68118872b15b41ca809b1b76370c3338cd90de61a4e9cf8d9a8adb026c2b68841283621ac40a93f91ea6191c5948cbf1ac626bc6ab4667857e498c01080250ade) (ReplayFast.packedGroup 6 0xfe41ec8b8508fe34cc03b8f4b1a611136699827d19c20e7403b8d3106420cdc59080290d8a34d21ecc0771a620ed61968287202256621cec0771a6234dc32b940b0d5a219468d82858c8e3bf213ec27d1a6618f403b8d310ca61ab4140c1b72cad09f61408333050a1f5c390827d0d050a168128b17042e34b2140c2811a6e1ab403b8d31036e19441428b85073a34d49ae83d51f3d0e7632486b311a50a1607e8d2f1bfa32bc07e8d2f04820aa41408d3700ee34c414283d526ba34d430a953723de21ac12f8f34850b1eec9b2428180ee34c432b80771a620a041ea88c285030a149b38c55050232bc1a886ad036e0e743e88f3d17090e76142936718aa0a0465783511a6618f435681b710c601dc698884910320552167c3511ed627a2142c281195e01dca05825f050a0b3c37f95af111a211419080771a620cbc0aa8b85219e34ca167c3e118aa0f541428281195e1ab41328b85166e34cc03b8d310b3618f45004285850232bc03b940b05520a14ad783d507c23c9c62a42858552097c19082cf05da2e12140c07728160f6c14086ff112a180458b428180ee195c69840fd81fa32bc1a480771f6e34c207ec3b300ee16bc0eb8d37281634c42cb80fd1a66197431f82690b66290c22685db105e20dc15483e310721f6c3c787b10fd21fc477385dd27ca1cbc62a828505023cdca278ce106560ed41b182a7084205dc4ac40fd81fa33842d781d71a6e01dc698826911860f6415d83d5170a2cdc62a40fd84d216bc0eb8d3700ee34c407e8ec10c220a1c50c8c5480ef06dc03b8d2f1b162fc203bc07704fb191c68d407780ee194413e84d10c1a34d41ce885310aa211443686d728361a2469b86651a66189c154852b2b3632ba295c4d10c1a34d413e80770ca22fc429583ef9af6503a1cec0770ca209f4268860d1a6a2fc41ce8b850a560a2c2f686cf06ca16742e589dd13b21a0c1908333064e0cd42aa8d37259a50240f984c50e8a4f743e693d907de11dca07825f1cf63b842e3455580ee194413e8bf109a2183469a839d170a0ccc67083210bda1b3c4ef866d0cde0d0c1fe8555085e27a40fe8757195e1c6444e452b93be1eb43d8872110ea1a0c36d941b066634dc67085552b990e763248f45073a585a16ec32d05b913462ce84d1170a395c2e0827d13be3182268cbf10d5a06dc1328d1b0d262c5a13ec27d170a192462a81b717e204ae356812a84fb315413e860d1a6a2c4443587a909a2097ca988bf089a309f4306809b1a6909f662a859d00ee170c2e08e5704be2fc44538d350d8e57e4506407789a234d45f8852b170a01dc7cd8d2e80ef2fc42958b8500ee0904154885b0d9e1d3c13e8265065a1f24b45878b0f3d216e5f8852b170a315442d886b0f52566242dc4d11a6a2c4462a452b89a234d403b90930a560aa4657885b18aa105458886cb10d634dc3de8c2a90b7134469a807710b614ac6578ecb17e21b3c3a7827d123a097ca0796690f5a34dc3c68f0b05460ccc670491d80ee277c630807890b703f4268cbf100ee13442da8d2e882b424c476874e85770cccaaf4077857633846998bf110b60cd4193893318aa01dc48e8d2e80ef31545f88c171a6a01dc5888d3710d21b2c4f287b3082a1c3203bcbf10df23bbc03b4c178b3a1b1ca3c860d282a40b430292c901ca5512499cce10c7a2fc435689dd13b20d944918d370caa24cc69787cf1a6a506c208940910d607cc26287450f9a42cc1f7493384d24a9c521883705521ec479b940f195d216e15d8ce11a6618f45f8885b124634dc32a89330d0634d442987cf10624a9c697485b85763384699863d17e2216c4f28d370caa24cc3418d3510a61b1c41892a71a5e1674a0c49e583ae1b2ca57870b0e1a136c1fc89ea90b731545f8827d11da216c69b81d70d963c1c3868d3507aa2794588485b868e34cc31e86551266216c3418d3507aa0fac4298855195e20c43c583cb254e0a8c3518d2f04be505242dc6bd1c4e0dc215dcd3306660aec69b89331a6a1b1c32a833317e2106431e868310a6214442d8831258e1f6c95394bf289234bc62a8caf28f218341a8857d198e48f2499c63d2b510aee199841903ae3c1c69a813312662e140eb84191e0e34d40998bf11a6618f4365859d057632bc3568d2d1c262c5a15dc1d713be0d44acd86a705762e92499c1d70b3a1b2c6998bf1059a0b746578351296e566c353905b182e3a0a16ec26505ba5434b4446039e0e075a268c4d128f103f60eb8d371a6a34bc3f5861706ca506c438872101fa194432b86551a6234cc2d286cf0c064b9c27240fd8c8a27744ec841128121a0c0f984c501fa0bf419987450f9a24cc1f74de1891e29025fbc6ab0d5a2fda490c921093212347364dd78d3a18343724dd3803e3b52300c7db0f621f0c3004dd1ad1a2f9a6ddc26f04da00e26d8c10f21890ec61d386c907612906520807e9b5b159c4144b7d82e24342321c64317d609945be492785e60bd4186918a86d305a44938369042a342a6a7ce991d3a153c7254c899b620a1c6444c1f9a9e307c6cd47658a661d926d2c3f908fd2aa61998aa88783158c0dc86fd111a1ef440a9649078127ae4f5847c9b431ab48104d9fac563f144a94d899e4a400a6c2c4bd25d6095a6bec0d1019e1032145c5eb21e1094e901828b04a535ee12f809a9ad3))) (q (ReplayFast.packedGroup 6 0x24ac8e2478f86ce033c9ec872b19d6256482781690f1d004e886808f06ce033c0088727105d003600191c7239a040c8dc800d002617a633f91d08027472421d8101221a040c8dc80ff1cf201ac8e683670ca217a400991c48bd3010c6b484b50ffe1ff400c82a10fc61fd417c845914863022009d1c9020244340f38103237203fc73c836701a6034400991b105f24e6c2e58ca50cea09240eb401380b6040c07f80d114360ba43c991850b7e5a0a006c101221a079c08191b900d61314074867f239e474406291b105f2381400993d9001903160c591d30bd2240a009c103237201ac07480d3002610dca3091c527ca016c30b400d86ce040c8dc867f23a2131447080ff1cf2034c067847310ee14942e5904f194a369c25686a7006a1b340b34003a39a000c00687ee8083073c865400d898a0d9c067800d0ffe1ff439587f50e6601048dc81030212041c79f910d1cf212dc82a87bb12b1010617e82f9238646c402080c5238901068bd854f1d76432a006c36701d213cc25b84b51e7e471408191b905fe24ba001d1cd001a3cfc07f8103020239e48dc80030cfe01048e891cf2392009c6b491c4800739e4032910d098a0d9c07487fb00063a1c0b48747015f235c865400380ca1ffc3fd872b0022000c03f40418cfe4744b9d91ce801b4734262836701d2023c006904f00ce07c43f98880801b023c8e684c501d2034c06880cb001a443408297251cf246e403289331d0e010486580af238524be8e88027239d02be0918e79007a46e41b380e92cee25c44ac87290e6602bc33f892e92e305a446b493386ce03a43fd84f30cfe59dc497c4bd23a2009c8e2491d9cf200f403291b9011e13141b380e901a212dc47384f3059a0b443fd8a1b23623a1c02090e921960f1c8e1400d811e4734262836701a224743ee801100ca00040068e79020e46e497391c9096e239c25282cd05b20b4430c916f0f2646c248ec36701d222063fd84f3096e1fba1b3c0d306ce472c249848d238a55148e34367a39e0d9c145836701a647444409545238922560e993ab1329220624a8e79020e171633f91b886cf03a472f91c7020e03fc082806b0986121c8dc8f3f221a47148e7808f0b8a1ccc1b391d105fe218ea3081e103c60ee68658989209d0d9e08391b900d6130c082910d01fe3cfc04785c50e623aa48e187dd0f221ccc02a8863077247341b391c90876129430c8a1c86cf041c8dc8105221a03fc79f808f1d52470c0748441110246c417c836728c245bc0f193f7111f064482743b9820a44340f383b8910318bc2fb96230bc624ba1b3c79101a60d9c7e9486381a612dc8e486178882062c2598461236218642df8fd322dd171602a85c5096e472422086170f151716077905522de3f640ce93f68773015407f8f3f011e041488681072372130c03580e90b8a4724220898102d206740c88fd9209e074c08786170e6a1cc439b93cf1d521dfc44090d5238608741b283b92399185e23090cd0b7e45ba2e2c4c300d610ec2e280ff1e7e12dc0478105221a041c8dc80e90c2e45bc02380ef05b21cc439b93ef0fba3aa43bf84a52386186450e91cd0b1e0ca619482248c2f4fdc2df85490c2d216e8c291b0909f073c08e90ca909325f48d8483982d21d1c0bb94751fb120be73c910d103325640b487470f1f05dc3c740af815e0b4489f91b08fdf4b9c8e447bb82d21d1c3c7cc491fb11e2e2878fd88ecf443473c874702ee540c7ec449f893e57e23a7c6ab1d651d1613291808e8719c4936436986d22a8238cd6ad188d16168db85850c6d0dae15f96cf06d62c2c9e884d9194a4ba462341dd8262269410a81dc85c71924acc82650f5a1e8417144eb89d636fa37fc6ed2acd1a4e35d86552b4118fe31e86471a49033606687a483ff25c40ff462da1ae49844738f688c4f10e425c84cb2c8a02b2096c6a10d4604b20aec15d271a120401a94731c81180629a92b08be3008c4d945dd812653822edc65f094915ae0e78f6889a31b5c43686a911a61fbc53943f789a227841348b5c86ab08ac2b5415b87ee35d4889855506a24df43a181c72586008401a876706aa1a6c0ad94a90bb5056e1fb8d75222615540e3835126fa4b0c01080350ece0d5434d815b073e1d0c21793250bb712b43b44555a91e50d2268c9e1176d09061208df325ce3eba1cec6a90739133624d86511be6242a226c6492c2d111e35a807687b323b4120439d8dee556446942058d9208141d08aad26f10dc63638c0e863b167c2238078859f1af41b8888f109d09f62ce860d0d8e569c96480e5063a11f4a3c421b88fe2c8207ec21b0c5901de5f8839d04fa338407e8c5507fa1b3403b83d9195e0b3c38d43d980ee34c413e8ce101fa31541a483d907420e7c69a8aa70d663ef40988b1687b309f4670839d01fa31544ef8fca859f0e7c16740fd81fa0f645c240fd81fa34bc03b81b7089a34d472488a70c7a097c7a38d32889b01dc69885551a66166c22684d107aa32bc32984cc8aab09f4670839d089a134420083d501fa34bc657834700ee34c447f87b50f521ef41ae936504be0aa412082ed06723d6a268ccaf04fa33841ce89df0d8a17c41d28aa71a5a34ac58b8131042a4e02226c27d19c20e7403b83f907b22e1423f844d1f4210bc2688d350d8a14ae1d28d07164113461ce827d19c2) (q (ReplayFast.packedGroup 6 0x1dfc47140ff92b203ac90840ef8ef20ca2065d3b3278e11cc00b814e802703ec00189590e521ccc83f8012815f04bc00180af2396032c8e380ef209e03fc0818e7901ee046c21f8177155606c45fa8b1b041a047c2a2880d101e4f1c396898712b2272c9f181d4823f146c08f41778196471c08d843f015e472c2c5811f8c26473208dc1031cf202bc8e580cb238e4714062800321a21cbc4018d690fdd040e00093a281df02bc8e580ef01ff124c28891c481df02bc8e580cb238e4ca48e6858b25ce47248e68d39290a1752065c0af2396123409780770a32147428a91cd209e060410391bd221a16445fa8b1b0afe34e44a38d83196503162c8858b221a4cfc8e640af8a1e47140018001015e471c5cd92e71cf24724058c4950086434425a84391e4102be28791c50002121c21b80af030e06640ce943d209e443473c8f3f00862df425e8f20815f000c75140ab8a3201da041c0030afe2af48e64019a2822562001c1690032000ca2a8e788007000c8868169000208bc00c8003221a05a40fd81f9209e08c40b6842b08b63f6203ac4d900db19648e8404186261364a234019800205a400c91c5227239e403680750082413a03ac003221a05a400081f9045d01b60008169227239e48e58e9302f63f6408d8b4e803305a40008019092a022c73c4019803201b4001910d1cf205a49e681f9209e3a4c0b6850d1fb101b600c8e791e7e46e403a87e3003201b479f4075897a1cd43fb886f01de19fc16682d122de47448d8824d12fa0c6416291c90c325c7a036d1b91cf212f402496771f46471c33f828b23a1011e05f904e8007000c73c801982d20036000808a800708340b4807502ee1d1c7ec811b00060034a39816114aa434a006c075041a05f48e581771fb21d1c08d80f302d2471c00690cb0a1e47144338437027a015c79f81cf002312f422b400d80ea08344b88746800701d4106817d239600348e681771fb21d1c07981690d3e1a8c0088f3f007a011c1b2838906a20d4c28791c5010602c48e38c1100da02bc01e91cd03ce03cc0e786272392470c01e91cd00ca006405591b115a2000a055c08f0586138c16691d101560c2c9f040b191ae432c0e786270fdd020e28784952389011e03a820d02ee3f64a898746803300648e1803d011e019400091f50fd24f6439993dd01560bf4166833f2371004603a820d02ee3f643a3816900ae4cba001c3b7012252041db8091038619849e085768003032c06780030d3e020c88680011e7e03fc73c801102d205dc3b38fd900ae2932008c0011e7e03fc73c810323724cac8e68083221a03a402391b100220ba450d404783ce163c2628c250efe0ccc112401180023cfc07f8e7900ca040c8dc932b239a020c88681e70b1e131400186a30d3e1a9407480d104b20b0c1e483c32196470c048841b12ed000699591cd010644340f3858f098a0d9c074808f018a13cc3fe87fb10021ccc3bf811f0446087c05681690002011c01e801122de39e499d91b9064a02c208fc11f1fb2020c88680cf109d031625e80c52389047e99591cd010644342c784c506ce03a402281d3038a471406296470159031606984b70869020e99591cd0006034c06780d10eae042479f91b9023e3f64191876301060b3416880c52362432c0f6825905860744088953481070c8c39a80cf01a2034c3ab8f3f020a39e404184850f1d10d649591c88647047c7ec80cf01a2034c3ab8f3f020a39e400183670e5625640b6817b209e0be48e5411f819e034406987571e7e041473c803d0212000c34f86a506ce032c08f832308ee093c4c684352cf209dc13885af0b7e0b348e284bd01061f9422c4477820a042450d43238212041402e8a1a85f3049405f41c5897a591c7b6418b83ca078c8e1861f209d031600186a30d3e1a9406882cd05a20f248d8404182da1e2a009c98f2391003688688391cf1000e99580d3000600348e391cf0516120c741931a801b4734277800d2392033c06880d30b1e44343ab8f3f021246e400982cd05b20b448b791b112fa17a2009c0cf01a2034c2c7910d0eae3cfc0828e79007a019408491b9098a0d9c074886f0e6a4f64b3b8a1b064e4fbc2b48bb108ee47142e581c4801b163c88681092372033c06880d30eae3cfc0828e79098a0d9c21d84b7065a121439a873127b21f741f1855f0945000e8e683670006471c0068f3f0082443408281091cf246e401e80132392247419188e68027041473c81092372004c262836701d2031427987fd14361ccc43782cd05a22122062c0d3097a1eea020c013011e01ac262836701d2034c0f3804100224f74a3087fb0bb64f942798e79096e12f408391c9238a46e402a8617239d010600984c506ce206473c810723720bf417c91c3236203143ff87fd27b21fd43998041239210ec25b83e30996149486595e3209d010607480d10c5e062c077916f049a1e4c27182cd078e0104058418b897a062c22091c4818b0d9c07484f3096e473c06291c8903313141b380e901a6176c3ff84f3096e12f43c7c7bb2391176e03a820d06ce033c40c40198a1e4712009c06b098a0d9c07491d10cfe46e40848107221a39e400991c9087612dc27980190ffe1ff43c787f50bb5004e8e8867f2372041c084806b105e004a40cc72b103120be262836701d2034c32c8d850f77) (ReplayFast.packedGroup 6 0x348e491c70876132400180f700fe1c9c9d987dd12ba0134252404f801644340fe800d2392132400190d101ee1c9c23387dd18120136329961f23a101163f687f1263a1cbc49896a0808700348e4800b221a12dc25a8f3f13424712005c0671e7e010c0338f3f0016163c00691c90006040c778401389724112005c00d2392130400991cd009a002c8e880752386079400991cb239a00348e48095015e3f64000806d1cf200fc07989d5008a1cb4568877f003a164408f400b8016019c79f404580ca4e544ea400b8016010e02291c4801701d48e1830b03ca004c8e5800d239202540578fd90006010c73c80970016013c25c8e0c812f00348e480950026472c03a91c303ca0c2c0218e79015e3f642368f3f01da12e487e94608087019424b80f3272a010a03ac0132396473400691c9015e3f64001800100ce164479f80970f5647440368e79007e040c24c89d5238a1c9c33f805b0f2246e4059914f285e0b348d8916f047a0aca036c067009d01368e58493091a47146fd91c680274734009804d00ce397c027c46d1e7d013600180af1fb247340278e79007e03cc03f87270ebe4f1c00691c90026471c264806b012a019c79f804d209e043c0f1814d0fe601b410182092196470c1f3946c809b473402680671e7e016c04b80770026471c00691c9099210ec00180af1fb2013c73c803f01e601fc39393b308ea1afc035852f012a00046f68def040e01b40f0818b03ca432c8e181231f2e1eac1c891d1088a173401c82390e2a044c08a885d08e101b604b800d2392132421d93b308ea01ac04a80010fe60bdc07384df00d9013e0cc804d801a472400991c7099210ec8e2804f0e5201d423a806b012a000c86880fb096a39e443185cb015e3f64026800d23920bdc32c91d109be19d433c861903ae16bc4ba4075801a472400991c708761fa4027c0af1fb2013400691c900831f8425a84590b5e075c2bf4013841a136c23e80251d1e37ec00984db08fa009400080af0a964ca42c080b50352080c79f88eb030d004e8e280af000600048168ea325de39e40d48495040e075c2c3400d801a3cfc009809e801b004c88680af1fb2000c00080fb0082038c26b91cd001a079c2c7821f039a02d48658021038d010600083aa801b05f400180bf238a1df439590d11cf24f648e68bb1029e0032009c17d000602fc8e280131cf2434439393b30e5603dc03280410002095c075904f031a013c0fc80c92196024403a81ed03d647348e184d705ce1024a7840758986027400093dd05ee01d407340eb898601040238003017e47140098e7921a21c9c9e3872b01ee019400090d5239a0ad417390cb05ee02440f493dc808f02bc7ec810d021e011a009c0131e7e01040d19454802702bc7ec80eb2196074400940eb8082013c82780f5239a02bc7ec810f017e4714001817d090e130c86a85250eb61fc48fa40bf808202bc7ec8003008a3cfc97391c7002603c40e981d1221a432c3aa8e791cbe2904393804f209e3544075404f824602fa022c0010ced01060228f3f0082013c07f40418222473424d80408223135c1b980451e7e03fe00080b4808339e407b8040808b011404fc0672219011624d809f008a03ae07a91cc813f4b9c8e591c7091a027a056c43d263e0f9204fd1c7239602bc7ec800301e24bfc82780f5239a162c28e84c303e235440bd87fb101a13cc1d7854680cf02bc7ec81d30025011673c80eb0083472c8e480af1fb239e401f8003093201fc393872d2766203c020892b238a0f940be40418b16472400184d5238e14642a24017a28201fa009c1b1002659e400991b9036239e400b809f00c202bc7ec80670222432c087904f000616fc020888b059a0b4442d40419cf2018404c8e5f093210fc8e5848111ae3e5c281898a802706c400b80ad059a004c72f843f295211f2009c1b1015a0b3473c8017013e01840578fd900ce04448658099021e413c005810d01e20114001800101fe256425b872b239211044448899049a47348d884c500264434020846523a2470c0f985dc813f06c450d809f015b39e40578fd900ce043c82781112196005c001888b1cbe10fc240847d1f2e1b3c0e58cc680cf02bc7ec80450006019c8e580ad028606c473c874b12b1027e166809f0002286c87782d48363005c0ccc0010269050e246817c815b03c40578fd9008a000c8e484b70285019e07880af1fb2011400180671cf202b48e494c320fd02b60338e7901e202bc7ec8045013e000c97391c70e963782033c01701e202bc7ec80030eaa26048868191209e061c8e384c303324724033804513e1019e04e80f10b1e473426b82b5219613bc03380af1fb201140018001015a38740df82f7163a470a0ccc4b71c19061e00b8755221a26040c8904f03c602bc7ec80031bf64734973858f239204de25b9044802f02bc7ec8045000647149138f6d1cf21cd43a681870926472c00b8136830f471400180af00223f6200bc0af1fb2043c08883b880233db439a874d01e2409c00b8010830310fc2a5850307e61a9a009c0af1fb2074c2c7801282fb4b9c8e3417b821e14942bd90d482ef043c86a414f8a32149444791ca823f02bc7ec8003040e07f4101904f221a432c0e686228237068c0454103a1a252246b4404380862752009c0eb00062564009872d239a))))) (q (q (q (ReplayFast.packedGroup 6 0x36f217ec6ab29650be637283b10dd50b7654984ed14410b563778edc809f18f402742d1a6a621b41ae868d0dad04ae324812a818b06dc31e80c4858b35ec1ce42c38c7a4fd215cc45f0c2104f602f8311027a55ac2dc812083c31bb443087b703c21bfa0a4c4f70ae229744468831102a05242d842b5840e06ac09a8a710a250ace2fe849e84fb064446842638d6a1d9212cc1290789095e9118c9681ef049407b423f8c7a225a11ec9c11ba908e60478e1084671a7418742259cc212c2111c6f1103d087e3248a98841304c4ac341f982623d94707882683ef0d4428f41f191ee1834b58827c81fb085c07e41efa486071a0f5cd3d09de34820f4cdad00ed07861a38e5505364d120efcc8d1b820f8468541d5acc632420e9c59b0695073e3628b30839b3c143a1407f8cca1b2c93f807e83971674783860d093e28342e041c58c8a3d4a0e1c6ad0c9221f20dfc2e70f0d06c61fc95d30d961c34291866526ae080c5418a2906a20d54b0289e883532a941be8ea6833302ec9c38432831732f42768cb2830f115432582690b6e3b620c0ceef013505f67348f0482f70ea40014171850e000c0acd271126e10aa0a8c5d71f09053e07881c4829b34946568b8305ba2fba0a1d1552296122c732412dac32581a093c4db1db5048e44e8a94823f4bec21293c8823718347d94115a13a0f5450b935c8227097c1ca4111ad5a5362086c3a11f95040e54084ef150903fe0b29521085d03ee017801f12c609c207bc37928e503d6292889481e75aa42e140eba1ca15ac89b40c786a23dba062c5d100ed030e35a8e66817f193c43040b39c362ee41328c2c808b099c02240af8ce6110c10b864281430fdc8cc409faa4232ea04bc4ef18e101fe33284a101b61b2c03f40858ae213dcad58f710aa5020e143800280ff3d7472e92d91d06264203ad3f718b101b61ed841080cf07ec78440658c921ab41328b7302964b4a025c64504d2012a027c653066612a2026c3e12b5d012e78788370f620d74348863a808f31240b081270a25011653e8265150d0106020804384e60e52020c27316fe0fdc5634027852e1b2c48c401da08639ac0b89100803725bc9d69624800300049308f6923fe439483c84c101e20c0415c401784c6031caf3400d9f7e2bc444e8b0680130354101812d0071000e00691c90012471421c80af1fb2000473c803f000603dc24a90d1020612d46ef87270e5216bc3ee804103ae45ec31291cc8013000473c8017087e11f425f84db239a00248e584990b160112004c017087e006c23e95a5271a002c886804700120be40c6816516aa4c6c8e74009802e136c8e691d1097e172c827801d0012171200ec1f1000239e407b91d100ca00348e48095015e3f6400191b1093a1774182872b120e5184ae788210fea196c2b884ed094d002600b84db239a413c0f880011cf203dc8e880e301ca0194005910d001a472404a80af1fb2000c00487270e564f1c3af90991b62470c1b28427071e103406190ca8013005c26d91cd209e07c40008e7901ee02bc7ec803f00ca002c88680032b9e00748e1830b09da52a400482cd22fe3cfa00ec0e510b1006e00b91cf004e10fc0008e79271a11f403b85ef0bca136c24c91cb030254ec2a48082800306648e2800d239200048e58493096a005c0628d1e8003002c88680010235005e00e801b238e002c886800d239202bc7ec800325fe39e472f803f01ee005a00ed1c7003a472c00d800b221a4bfc73c8491015e3f6401f8519239a00348e48003009e03dc8e2807f0e521ccc0258f9721963b34021404ba38e00748e5801b0016443497f8e790922000c0578fd9007e03dc03f87290e6614648e6804f238a00040fc822f02b2010c005910d003607e400691c9015e3f6476681c721950116005910d001a47240578fd9000600fc07b810300fe4714397880309e612dc021c9a11e7d0076005910d003607e4000818d045d006e8e3800b221a000482780450036149428e91cd2c5e472a00dc0450086413c00691c9238e019c1f1801b0ea61fd44c1801d239a153c865800b221a07dc0e38021010a12348e5401da38e00348e4843b0992413c021806708f2006c3a987f5094a18643ac87cd0b96002c886800103fa012c00e91b100da01348e180752196071c6ea8021006a236a03ac3030832172c0f483b707e21be4338404d89be1c24b4b404ba38e00348e4843b0992413c021806708f2006c3a987f5094a166c4c187590f9a01140578fd9021e01ac04a80011bda37bc8e8849d0cbe174c30d865d27aa45bc0258717047e01342a890ca80db002c88681fd000208ca026c06b001a472404a80af1fb2043c21d804b0e2e08e4005910d03fa13243fa84a50c32000402691c303de08cc20c83f107660722026c3c72af5006e00691c9238e413c021843b099201140578fd9021e01ac04a800300025a840a890d5130e43dc0ef8365239a432c8e193d522de012c02684a50fee006c11e80a12361013600080990f56003430c804c80cf02bc7ec810f001a472421d84c9000600043f487ed0fea4c74252815121aa261c87b861906ca473486591c301321eac026c49d07d21d841e38707062d011682791c7001a47240578fd9000639e401f804d1cbe01141f1404d9cf2010c82791c70a4a473472f800b221a07f40578fd9007e) (ReplayFast.packedGroup 6 0x4e3408d8acc86ff5874a7180f71a060a762dc86a682bb14c429a8a20824f025c1d289808037110c02282150ce500160918389012e0e949bc8f8b0d8a4f24a9d95bd013e108c2fe801b019a260404b83a51f16048c9e4842307124de4362809f2a7617f4ade801b019a5154100811f05ea0334a2a94910a261a842e381d7000a19cc09385391a96411c29291a2824f040c53483eb14c9006e09385eb0035048e04b83a526f24c2c2bf94d50dca048c0ae8c230bfa17cc01382910c06141401193390475048e98586e5012e0e9499592e529aa15fc9bc894904be54b414e84232c7a589c9ae830f0406546413f83cf06fe221c492817902060b745a28c870246114c30e437f8dca046c2df826d04de2c8462683111a850a7604b83a52a5a54cc12f92e526f2252451f842f01f60f5444d837f09b605e408182dd0692503c3d393ed07760aa417882730b7e08ec510415d812e0e9499592e50afe4c2c9bc8949053a28fc3df808b02b90a7604b83a526564b949bc8423061e0fc401b802506220a7462643f1a616025c995857f08464d74a8c962729aa0e941f885f124ba50f42888c870236086c5a843f18afe025c2119627074a4cac972829d0a261a842e3808b190d0a7604b932b0afe108cb1e8203074a4de44a489810cee05bc14e8a6d09de29a21f5c18714dd0fa614b80e509f10f9e1c48097074a040c7d485350852047c18a88f287c74064850816b22c10f461c48097074a040c7d4853526f210a4683811f298a4bf418a89ab1a950ede4668921144204c4571407384ca01cc4908a20856f19cc02283b713a105761c4842f019a049c44d413f8712025c1d293790f4a10a406f8abd056e21940bc846900fa04fc0ae8eb487931b1461343c58712025c1d293790852341c992829108fa03321e1c3c30a723caa1e1ca210a6a315a1dcc6f1161d0ede0bf8baa87130e2403b416f82f210a40b743af820609a455a406980d2257a14ad65d17c1095e14a829704ae008c1fd42d385a648fc49b83ca875729d4532416f82de1e921c7c5a50bd64b9c319438989e2359a1b0c247271a26da194c6ed16d50c3eae987be850b0bd402989c2812f4de404b8e9709e20ca20c2c6471a5105c63238c6881fb10ac17283ca812f05c4374869b25e64bec9bc8285061e025c0c280fd020a041c21941859a7e363c3e58e8f0902120c8788eaf006a43cc071830b02ce314428d907a81fb4f542e3409789e24de497d92f3012e03f4142830f030a1ba434d869f18b601dc1c483d507d60d8465a43898e0222343d495b70b8d0d861e5842b085a042413f85c6861f03f404b92f325f64de418782cd04e60d8464e8dcb01660d1c326838886c31bb452f812b19290c3e07e809725e64bec9bc830f193a325413486ed0c8a227a187c0fd071e09a404b83610f5a20d478682850dd21a7c34e92f325f60eac5de8dcf0a262d3415b830f1b660f446c18cda87570e3c3768d8b01f90e4695e8638871f03f41a3809725e64bec6e586ed2df635ca1c4cde726c50a16979809725f615fc15b85111ffd03f6979853a812f0a14979853b050a4bcc04b80fd02622ada07ecb4309de2caa04bc6ad050a4bcc97d80fd169a2cac323809681fb0a1497992fb01fa06166e084ef1afd03f635686e90d3a04bc2898389050a1a6c97992fb012e2e5c66b86471dee21fc6b580fd1981025e14292f325f604bc374869d056e144c04b86af26f24fa41ea83eb085606147be81af0066008401a8609198213bc0c54389850a4bcc1becd8f09de3562142c09702e34bcc9bc8170812f4bcc9bc809718d613bc64640978dd24de41be86ad012e1abc1c48c751902319c2b8865705090e262788e9686fb4de45e64097a5f64de404b8c92858b0db4162853306fa36e437786b51f3a234a1bec09b04be0e2416285331a02229c7d442c59f3a0e241be8805058a3f221c4c389025e1c4c7bf863d0b31088611081d68713044c1c783911f5220141c4839c871f0e447d4852f071e0d44402809b04be0e745d78e8504de09b46268c610e262ddc41186410dae0abc6aa81471ac10df6402839504be0df21c7c38f072314f4299807686fb0e441ce837d2a164dfa1c8c90b2a16304a1c7c8051f52062c1ca825f073a503c3d888750dae1ad41cc4389953654943258d6c86fb36643258d5a86e713fc27e8dbb0135088629e8220846f1b34ace84052b3654741018a130e190886ab481ea82eb157c59f416f844205d41b9816f046d08861108e2105420a7c7e6437382ea3d421b3c5eb0c2654ea1aac32d2c3505ce0b9912520d605ac7f8434b87da0334693433f867e0d2a1a9d109222a0a6c893434b94c229e410b8a7a867f2b9c5f68ae0859f0d1cb1a83e114b60a6c167432989da319a192d40f03150c8e3238c66848313bc07ec32301fa0902191c6ed09e22fbc18bcd8b03d50906191824109e2337a120c31707661be43e78240864719f47974317864a0c5c191432589e22c5218bc1b92116195c2788d22848359642b3857f19a6090457e83eb09c222343de881505fa30ac95d83170552126c1248fbf165a20b432a8e09148a381a120d65919a606e41de89af21164d6c32886570caa1d3c6358c6d062e1b1c120432389e2347218cc59f0c6a2e446528718862f2ca46b18d7918d20ef465f430f9b6613dc6ce430babfa)) (q (ReplayFast.packedGroup 6 0x23c0af81d90ee61f64a25415f82be09940c382171f51057e0af81870656023c04982db0f461dcc3bd8fa882bf1ab4197808f0126057c3488250830f23f409688ef02de087c46c416f812a05bc0c388fd1202237c47c86ad0abe4aec27b8817103a4d4c3e1879511d208dc47288f52a624b8412f86671211061e0b7815d025a023c10a8187144e27143bd82170ede1dac3b9935327da1f643ca89a9046e25e40ee8953083e231409783d50a924f24b13963d26564c0415a4187825a08240c389c8841305bc378812d02ba08543568091012a096c50884f70412156212dc091012a1dec10b876b0ee64d6c3ec87490aad08560488095011e254449f8fa91296085c27b834e82df05bc525816f0122289c04a82150ab6284210ac16f1f521ab49988209a6b637c44fe416f82ba04b40488095012605bc477891511fa378c2b18215103a23943ed87c304b60d4414b8909057e1f442c283d504124dcc4504297852e23f20b7c12d01220254047816f147a274c10b834f09ee288a0b7d33101220254150877b0ed61dd49ad8de312a21ab437b816f0c7a28c20b7c091012a04b4150877b0ed64d6c6f1895102de1dbc9a9877526621ab437b89f70cce192c12f8a2b2a6207dc4bc42a1825a061a14bc09505ad096e0968091012623a41df88ee843f023c049821f04b64d6c3cd415d921e04b44e78a3702ba1dec524415d812202543b5935b02b9096e3788091012a0944342855884a3023c0498649136908561f08091012a378ca0b96b484130e8c8fe418789de26fa0b7c09101264fb40b789c5147a0efc4d4416fa7da4d6c04880950126378c2ac8ddd137105762ac84f7143d04b60b7812d09de281a096c0050a5e02440ba8215048604b445f8a2109ee157ca0f8817103a20243e1937b0f2a1e5c45882051156142c45d902d030e233a096c243012a024409685570aba4aec6f1808f14460d0c0ae88f8825b024440e87750f8608243ca88f9012a04b4472820511d1090e2788942842b282c0ba88c512a2024410a89a90f2a1f043b9820911f908564a88175118a08144bc817f11f905d62a4800482df29245138a1109ee0014297808d012202542ac8fa9103a1f0c3ca818b040a05bc4bf86c512d256f41d2855d2aaa232a0b7ca4b040a25fc50880050a5e02442b895550a92232a0aec1dd12e500b67f3906102da3a2a00fc01f005905060c9813f98ca2882017c01f005d04f6a3782f4824f4aa425b8f8282470d8c6d4411f806e048a017c02f255a047a091c5ad057a03fa08fc277217d03fe1c8863481bf515459393ba81bb0d747d440cd9f52040c531821515d9025e9d8869100e501e61928fa880e70d7457a40678b2e19ea015c42b00ce10ca002c097074a00149fb8005012e00ac03080730dbe16fc13b824f04a214143534073800a00ac030955700560014372851126f21b1c91181230dca1b1c1c489570d363e2c04b83a526f20d84510886500e6032407f80e312564ba43b48de5235e180469f4073812e05e42148ca68057001404b83a500561b9462f869b0b82221a015c005012e0e9436f802b0b7601cc09093a080e7025c36f802b000a16ec9bc83a500f225ec039811b0246144cb0e81791a0e4c9408f84ad0ed219e48d78865048500ae9bc8097074a0e24002807912f6048c44385131a061a940bc9325023e0dbc06684ad0afa00ac432930317de04c458a40cda64a33f203cc097074a3a8a039c11b024d001604b83a502460e249bc800500e601e455e80df0622524406680dd02362884093c481047503760818269157a037427b8ac881bf2af428984f50d4258742e380dd209246a4066851d2256469206ec1030d5a01141d78269151a2b345378ac915b20ef416e92e10cce2b5a066ce732352467c24b8a2080f301cc0028097074a048c1c4937900f2144c350961d0b8e049c06f816f02f223b406e842917420adc2bc80cc81bf049c1c48097074a4de4a2a912b019a09a415b8c1f05ea4c0c214813107c614d45a040cd919a04c406691a523523cec3f3919e80f3025c1d294910246025c1d2800507124de4a718127062201cc09e814104d204fc0ae80df00f21204338823b10ca46bc78b8e9681bf04f404b838926f2538c0918005024e050409f8269025e2d6c60f80df0a6a3ed40e295f682bb046c60f81eb0a72037a09fc097074a17c49bc899a827b025c1d285f106224de4a7183c4824f0e249bc8fa9062a14d4850814515d608548b083d107cd03361ee856702e901ce09e9379012e01cc0668127000a0e94091938d0a2204fc6818e7d0dbe0dfa09fc389012e0e949bc816f027e2af451083c30a622b3c234828723c104f69bc809700e6033409383a50d8e1b941bf813d02de3a8a066d2712852046c7924073824e001404b83a502460e249bc83bb019a23b406e815d0dbe096c08d813d1e4a0a440688d070cee05e41778103008a01cc1db425ba6f2025c1c480dd074a13ec14b893705a6142406880e11a0e07fc0e481790cee2af416e8ae9075622e4150838a82bb025c1d293790dca56c4363831b04b60a5a06ec3e90d8e17cc37240cd8776049c0028097074a048c1c493790f4a03340ae80dd157a288424c8e728777025c1d2937901fd03360b293252a8a03320aec097024e294c36f87a5074a0e249bc815d1f5209a41bf80cd01ba) (q (ReplayFast.packedGroup 6 0x3f42a685170832106c1b28731248a1fcc8f182ff24d9022690b8f6900d30b3416c80a728c64662009c1e30b1e03d2008c08d08da3da404592ef27aa04d40b4805123324944800801124d6004c92c84cf01121cd43be806924ce06440d190791c7a44dc0a9810f0a4a03b48668517043a1d0490b82cd08320bdc19d4069886e05a424480ad0a4e41e40c491368027004493592ef00a2008409a808b08da01a4800926702d23da4009818920f210f43a9930d20a24e648724013a4a240049338f69226e079c2c6801325ce4982034c01124d64bbc0289001026a49440128023011611b47b481a302a611f4973806924c20704872401188da4bbc0108051002240047b4815303a207f40e390e480234bbc01280f1002211f492c40f189b6004492c408982d24f649e783e524ce06440bb9078802304d492892ef00a24004045816908da3da4243801080d3023425f80e524a23da426a84dd09b64984936926b1ce210e40788f6d0e621f143ee84a50c3242ec16583c7076649140f9891100d20d944768002801f04f4769400bab72002c0448101001e07ec117400f811206f450c800f02b210ac175945e81130b34002800b001e06f450c81592cf20ce4adc8e250a164b9499284831449003e00581052b72022a005ca192b72389483c82cd083210cc89b833903c6002ca2a93bb1ed200ec028900102d6436a005c1bd143210cc938913700160cdc19c86e72b72389434d8f0501123c54a2f828704fe2a3c0078657039903f60b4846d033a3da486b90db20010226084833706723a7c0de8a1902b21b9c34d869f1c4a41e4096816d1e2a4004213903928be09fc07e808906ea30fa096cf0515ba517c13f800f15b619540e64109837a28640ac967881bb100419c802f11363d5431a86370d363bea04ac6cd0d9624dc36686cb0d3a49c401388af085e039498087108127399c661878281233ea4b3580dc803313ac64c8bd311923102000c6cb0d9a0564001842b06421b1435780910aba1c44328809506da00047d4801901260c8c40840938106204431e88a71b7a097c7ba40199b6e0a1c6454001825a1b3436586c502b2000c048809506da1574388842d085604241068093027e08a47aa82c50002183c0af818d24cd00062ae87110d961b340498229115a13644a281690d8a1a7c0ae80fd05ca0bac0e4861524ce063481c907924b200049308f690a4a3a7c6228018827f1b3436586c5000602541b6820d02ca057c36681650d8a1b2c34d86150b86170487085110a16117412a8481027d057e307903919060f7c63b412d812210ac2ae8711062632da04ac4eb191207542af809481231b2c36686c502b2000c0b7842d041a10ac048812d02be0a1c5e98b6f04ca06cc139919726021c0c4a2887883671b140b786cd085a10ac365815901222dbc106812d0006322427b810918de2c0c05b80a91ece2304980870309ae06d40dc8df326ae31020b7c42d041a10ac36586cd02b20244362812d128210b4106842b0d961b340ac80910d8a04b40af8003050e32047d48b690de20994633864f0739057e36286cd0d9613ac0b7815f1f520f7c60d416f991a0f7c642415f8d961b1427586af02be25345d6415f87be14cc6af8ba6825b05640b7812d09d62e7c60a8c7904ca229a096c003012a1bc41438b65179209947d6839c812b020c63e409182121b2c19b809506da057c048812d1b2d024610686cb0d5e06cc6c78091268e1c442a08f8f058906ce00186cd0d5e1a7c36b809b10d6097c07e87a903660a1c5e441b3a81e020c61b416f9b0e020c639415f8d9a025410686cb02be250464080831b45057e04a836d041a1b2c1ef815f025a36da0afc20d012a0f7c7d486af0d3e026c12f80fd05ca062ca078e670f4e0b149ad8b8d0491025636286cb09d618540af89450129057e980926a825b1b14365860f025a49ac4a2930082bb1b14365834c825b1b14365860f012b49ac381852c8127574c0514091841a1574173930109be37cc1629346811f2ae42768aae811b04b4046886b0dae111c096808d10d61b6c29e86d70d6a2842046c16f03b21ef43ca812d102a1ea40ae808d012202544ce808f1236024c1ae9531068a258445489a30366167c04d929b04da1c7c35386cd1372156c4d440938f7a0764096825f013609a40d9408f8f7a1e74096808f01262ac40af8d7b0365076640a87a90f3a024404a81d903b6097c1ae869703ba057c2ac89f683bb024404a85591251076e1ca812c83b304b4089815d0f5204b40d6881506ba1a5434b868d0dea024404a85591455057e047809305c105760ae815f148d057609681d9108e21b40ae41d98dde04b43548095012618f43148689284d070e2ce86cd01ca19bc147857d292906ce4aa8795135906b618e825f2b66147a0c3c2bf063105be1218fa882bf13bc501415d858a1b6a096c12d030e057c0ae88b702de04c449f416f830e024404781db0ee21e84096815f02de247c04780930c920cb416f415d82be04b449f815d12ce05bc48f808f05c505760ae8187025a05bc0af8091011e27240e181db025e076410683a30a9208440d681b313a615fc67c948527be3c4a0e1c12d02be05741d181c30422274a0e1c12d02be1bb449f8773025a05bc0af81c3123d057e0c3816f02be24b43bd87730fb218c20afc1870122) (ReplayFast.packedGroup 6 0x3e0c94f91ed03724abc180806b02d2133c04981c92506005c8b181e50471024e2118e0a811301fc05e808905e2026c203869b01121c1431a82c515ea02f434d80890e0a18d416280010136097c357809281131b4c05e81bd0002026c55193b7038602f403f80010d361b2c04d8aa3276e074c31982a904be054c2e0844f095a089406983d50a164bbc1b08077021e14cc6314001837a02f403f82cd0da60fe46d282c503a21a7c36580890002396499e8945075a3a340b4809b05ca0ba451f81a1034a18547c1812719fe3b120e8c0bd07f256f44fa89db265610bc10183cf04fe026a0dec0bd037a00fc13d41bd80fe02f4785859f01360ff436686d313ea10bc1728a2f033b18542e0407f80fe02f404d8f412716350c6688b99033901fe05e809b037a0fe438695bd2ba61b4c11e933d26ae4d0c1ac807f04f218549ce41bd83a202f40de86cb1eea4e2c7a08d4283a71c1436680bd0da600042178f8f0759074605e81bd0d961a7c1fc933d1eea1d442aa81c6837b1b3416286af017a0744ab78d7b0379074636686cb0de21bbc60e8ba92b8e0ed46d741cda84a164a0e4c429000106c638784df0e19047e37880c1872a097c3d486a9105a13a4a078d90817b047c060884107f211fc0d8869f267a39641ca8c8f017a07ba0d8cb131c99047e08f892306da08840d8411f8182261408f83951b8e24944b78e950bcd047e0e880c1023e19d4582836d09ba26140eb839503921e64123852f0361047e08f88410cd20e540e48a05115907260eb842f07fa0db466781b10a7a07140e6411f908207440608985019e038c33a90f1072a047c9ea81c904ed0746189828c83630e5412f8ccf02e24ec208bc113114d03064c280c103620fe41c1836d199e045c0eb41b183ae1b2c060836d0e1a19946d581179e520732060c6cb130a075c369841907fa0d0c4918f0b0aba07440608201036217fc858839309760e7c72981168363261406081d703a20d0c78583fd094210640e9839f24b200442478e9e818303040d841d383ae394c2ae86cb0da6080430381178a960d9494190a321f259f4905811703160b74181891728d107461a18b05264d07369d8853d1cdd072603085e682e313a44b2817083873a6c30a86cb19b9030e5838b2501862bc20e0c647027d06f66d4896516d906e63698a14836754c4a078c34834707fc1be87df251100ee01d8dc51b82074c6b840b5988e296401180b5027903c60d1855f01e1068e1be8bdb11fe2f220cec2c5276106461358100831b16741ec860483132a7c5e1418397920a1c60a416f858a458c80d8017024e27347c1414f89fa114201fc1830b3a1b3c1a886a7007e3a140c48ba4807f3f0c04d825f031a1b3c0c1859d013605bc1a886a709fa4aac01f84f50b5e172c07f824d28c6519463080f300a627bc280823b029d06365cc813e82df0d440b781c30f26566a0c4c26d04b9053e03b88650afe4a547c08387212900fe0a782c5255a060c2ce86cf06a21a9c1b98fc30136097c0ad84f50b96057443a87db10e21e3443587a910d21aa41b2818900ee06dc1aa8b750d6a0a9c151842128260d8c122803f13aa0c1c3c08288831314dc5bc8499054d053e0a78fc283073f0c04d818302ba21ac3d4825f281e231c09f41839f86057443587a90b3a026c12f940f03061b3c1368ba52b661a9a0c1d2ad1e2226c44cf82c508dd05de9fb89810b8d05be332859d06a210141198db482d719245394085810a05aa0b6c5712b561a4c266958082d7057443586a9105a4fe4378803a810b36a43238bff18020214606415f8ae22de20aec6d70d6a1acc0af816b182a0574609416b8dae057c35986b50d0e05ac717809b04be16241ce416b82be1b5c35a815d1b1a057c36b86b509de355a0aec6db058a05743328df31eba256c29786d70d6a1abc04d824d00ee33749738c61010e08ea0afc3950dae1a24322825f0b6620cc3438ed682bb506c15786da829f053c04d415384de026a0a7c25f0c9204fe1ce86870d224faa09ac50b000904b62e7818a823b0cb41998b80821f3ea47b9818a82133fcc1e541078ac615c463a41018c9a18ea07ec64d04d624eca9840f588da0a12078cbcb183623fc5ee40ef850e0ccc8dd40ed87420ff403440e98bda3f82065ca191e16184205ecfef147d02b643587a90121029ea988330811b191c9cf40898d3e396455186cb07f219d43888e430db10206390844c80d31b14387839717f63f82024c131295500ee6a98d3a8027065c256401188da3da400880cf01a6041c0829217002600ec0b48081011206740c18069226e41e493385911ed2012408e80ea8093078c11680492a8a4942044c011007602040b48013020a44dc083846d1ed2435c800808902a6145c39a874d011a430483c408d9ed2400428b87370efe064493385910c42079c9358dfb25ce4944249862c807744ac009c011020a44dc083921701d211b47b4925900d6130c009933927ee52444c0803b233240049288e711d120b640a98a21029e0c9c10740138022130c0829137020e485c074846d02d2020400992670b221234046818320f2147413a81e3019603ba046d1370b22485c7b490010112054c28b87370efe0ccc05e4013811a00440408169098601ac0829137020e485c074846d1ed206440ce90792002078c009926b0112)))) (q (q (ReplayFast.packedGroup 6 0x18c04485cb0d8a0ccc74b804f14ae3f0c017809307aa3504047818a8127018c02786c50b9600bc27783d51a4a32b4047c1f50435022604181b7011e0224047808300c6172c0db8c2306aa0cf40be8287000637ac37191bf011a2d4c01783d50126413403b8c390a3a03ba049d3c9040e58f2047c08300c606dc5e28c4316c21ab4046c649022902265f3812b16e9020e03181d70d8a00142e58739144203b404f80830dc630cc002850d000e2a92041c5cb00c61ce40768c2301063a5a040cbe70cae230c19983d51ba22cdc1a89615121501fe040889080d702a4171406380c628cc35481b7018a01ac62e815d10d618fc416406b836e18fc7244063946606dc03181eb0fd6057417e886a80c728cc031806b02ba21c4390886b0f3a026c12f8073889a052c3e4406b80d6018c519815d10da1aa45c38a91170501ae031806b1466057443587a910da1aa401f8f7504be503c0fb8cad152232c2035ca3300c6167c9568b5300d62ff401f80631466057443492c717f201dcb068fa880d7054c366809b007e09b430a871f2d6227ca031ca3300c6315c0db8077011a314a031ca33162221b43548181036e393c5f740498d5a078201ec6ad036e20b43e98630805f1b04a09936f26bd00b67d4818b038a3ab2013c86b0f5221b435481b31522029a00cc39504be205400c864715e22f645ff96c318010066354882d027e376200acda9281e330a009c9651f5a1e0a004c0010265001e3628007152e276a003c005270e1ce400c8015000a001c362800916ae308c0518949000626ec751802716421c2428680130059009e36280d101ca1cea00cc0070d8a0024212852a802b54ec003800918061374aee80d32792109409a8005270e0d0c87380b50af21c744fd814c800f2a5c36284a1002a54ec1a193c90cda439c21280071e0a0dc408285ed0bd6075c38e89391d2a286a00ad32b152e1ce4117400781ce258c003400980121b2c25085a501b63c2c332870d07f200640698015004e27aca8240278f0e3bcc0134015801200641158001002a023a00cc0db094206fa00ac0090d961994386842507f2256c4dd8f0b000200547d484ef1815005600c80151ab900660b4864702ca006476f84ef160100666658049167100566378d6f02fe2cba004c009007a0054031802f07f20ff449b80011aee13ac0418018805f0004215806b039200bc4dd406b84e60282031c03d0012183a00ac03d0012183c01e8009002a248c1d681a1034a0d840eb4015884a00541cf822904560c3c7aa40158cd619a401e83ad068607f43ab86cd0852002400a8273140a249492194c5027a00e40308d470bcd00563358669007a0eb41a181fd0eae10a400082f501ae3d54082830914a6480c00a403d801200143628a97007a08141fc95d30e36308c38689bb1eaa1b8c6d2810504e6294a01ec009019600f454b86c5000a002405188af13763d5408280630dc6294c3358a970cd21d5c1398925248604f474a835b0792179a031c0090ac900f6004935d084a1592009c29f141d002600486c5007a248c6f9935d2bba0fe4009403da55a002436289bb152e00142cf86690cd63e3c3ab803d00c625a41fc86e323de03cca31810880c7002454b92ad0d8a26ec7c7866b0cd21d5c01e86690b3e1b1400280ed0a02004c34c403d8b3e05dc3628005255a0bd408682f10496474c285939d0dc630844fd871d18a6020c69140099e5e000600480bd00fe026c043826f04da11b401e8001037a1b4c20c879925de371c9fb800d086610bc99581692af6069c0e182fa807b06f4162803d04be34044538f7e807b02f47a68f74801b11b43cc82f0801302f4004806300fe0ce4035827f01ba0ffca15826f04be109c211803d000206f410082c50db621ac3d4809109de003407588eb0b76265c2868d6480d7026c05e4063817a026c05e80630b3e06f403f806b12c600f4000808900260924174810a80c701fc05e826d04be258c004840107fe00f40498ba500c60b142ce86db0d4e21ac1a287a900e5024e03f80bd00120004136957b01a6311a044c66909563af475b406b8002002403f80bd04da01acabd8ba080d70224000820d04be06f4035800100120f540de8f4d1b261b5443588690f521ecc04880f109de503c3b640898012109405e807f04da258c01e8001037a14bc162859f174a1a9c30f835b024206bcae64009807a00244fa842e80d7073405686da801301ac28580bd013602f403f852f0db621c4390886b0f521b4c0de803d13ea10b41d6819f0e1e06c42c0833906421c34328800104be09bc13f809109e213bc341863d00124eb40cb8283029d00265dd870f040e1b4c00485c10c2a3d74692406b807a1c3c0d881bd0da627d42c0842d040e0eb40d58511007a27d436981bd017a01fc21683ad0e1e06c42c08207035604bc06a83210e1a19440008bbb00d60b144b586db1c8e21ac12f89eb0f52048c11d894f102101ae03f8339007a00040de80bd0b3e3d347ba8153024209fc01c8197049100f605e86d30d361b2c0ce80bd00fe1b2c04d85bf01120cdca15833904fe02540de82cd0f324e3428581d324163e0c94f91ed03723b140e8830100d6024c01e8703131e072494192b3024e458c0f2917e83a728bc16241d1817a01fc04d80890f320cdca15833904fe02540de84192416) (q (ReplayFast.packedGroup 6 0x4ab422e85bd1016147ca3180fe817b022405380a90b7e1174369802f026602f406280cb015602fa065c08902661b4c05385bf0b7a00bc68780be818b1b4c2df845d189e0fcc05fc3a9188902f60448133014e02a42df845d0b7a00bc1238d0f0156204caa240b587ae043a055c47d0bf613546f940a981560224053825f005e000405485a108d61b5c435886d0f52170405a86d30c2a11ac36b886b0f5213f4053825f26360d141ae8fc28153000404480ad014e097c017846b0dae21ac43687a9015209b405e80b5090211f42ce80d90b822e9462683f3263502d62bf8d190d52278c18a80b52a622a4463840bd827204ec98c80fb08fa3d2416040a9811211ac36b886b0f52029c12f802f1a3215fc37880a909a102b6053825f011200bc22f826f1a321bc4055800108d615fc26886d710d61ea4054c0ad016a4e7405489e2816b346418a9531020d02b668c86f117324fd2055c0890da600bc09983a9273a1c74054c9ef1d5d029e04d808881471a3435886b706ba2f52050c6a9005e150c29e829314f62acc37686b11c6202fa04fc15f023902261b687890112013204acddb29b9024e64d8c8b0cfa31da044cfc306da00bc1ca825f011214f4047c8a7191502261ca825f00020db4044896519350226376839504be0db43548ddb10d605c4416408385663d3a040c71d005d01fe22e845f107901de29f802e80db506c43a87db10d24b1c43587bd2b8a4d6442f89c7289201b40f6830501f2134c3ae406589da00ba031c4f1005d013e2f085df0df62132026c36d009a0e545f58cf304be1aa4a98935315223412026c1170d6e0db436b88750fb60ccc57b84208097194c5ac403d9c2e3722017cfc1005e013c01e8063009a339c1028cb5069201dc0ba8a2100962c7c076813106be35343c287ae809f01340278063007a1f3c47b860d0b3a40b44de80612d6256c4478404d809600f4031807f03ae131c51083332be21f5c390804d1e0e0194aca404d809600f4031807f098e288419995f10fa601340178cb50106073c3248b8a80ff02040f581b705fa223404081eb007a00bc026807f196a0d446a6804b036e01dc0c8870119562e2c1ea87d1235d020601e802f009a01fc65a804b00c61b24199808101061f4caf889131441020e3568f94810300bc31e86491a92061c5c5407f80961ab401e8063036e013c306833300ca4efc51094db2be10196031902d007a191c324863f13fe0b1c5c1404f836e0c5a026c04f009a097c025802f00c609a419981eb11ee07a46a6404f809a097c01e802f00c6075c47b84c714420dec58f404d807a503c3d487d30096018c1998aa90c6257c451083a304222c8a025c063007a3ea44f3802f1a7e1b2402581eb205a23dc2ce845f08ba097c68f883d0c8e22740c59565189e375a025c5b51f5100f6031803d02ea018c025804d03e207aa026c04d144201dc031803d000a14bc027886500ca315c58d8d3902620d02032c6ab036e019457d8c530c965642032c6ab02fe1b0c0a28b19162a13dc3258b9c809b28840278bfd1f522f1403b8aef17e620947b2403d809600f40278ce3009a07ac67680770ace1aac62186bd00c61b1c3228efd0ca2195420a8ce8809b018c0f8804a807b01340278bfd1a8a2c8c0c2803c809b3a5c02586bd07c2018c36381b70666504caa4804d0fa619443d482fd03d623dc306825f031a215a025c06300ee01940ba804a80cb00bc5fc804f005e353403b8c5b1a7e339c2b382ce809f018c0eb86c50396013a025c04b1441013e0178d3f09de348a025c02f17f2316c69f817f163d00be044807f0d7200bc025806305aa20ec11f962b00c9012e0278d2509de3502017c5cb009600bc391807e809700bc03f804f1d2e0d1c02587b51076599cb158ce8809700bc74b86ad00fe013c11382d5010500be027804b010233a431f86ad005e013c2e591af0501020603f863d00961ab416a888d036e21ec4218ce510a620ec017804f0b9646bc1c286832cae0a6c44e8ca08097013c03f804b121618f404040898d5a3f0a041c3e119d1013e027807f805e34a42778d4480cf0f6c0c5404f809e19140f5802f0096172c0c3804f0c8e347c025804f0c8a07ac32386570d7200bc2e58319162a173c68e82a90781013e027807f00ce2f5c577824100ed019e0338657005e1ae402585cb030e0dac5fb83d514fd019e033807f8d5a013c392807680cf012c2e580810e45013e017804b0b96013c0f58fa90d5a061c58d80771a72088c0c5406587423a5a027cd1f1a72052403b404b8b96018c0db804f08320224197804b0d72195c19e832900ce11346fb8e0121e221443718df9258e37fc05586fc809701fc025804f01120cbc01781b700ca2ff203fc04f01120cbc20c802f0b9606dc33891af00cf2dcc19e8e02809706dc0f5806716a6012c0f5404f809e2d4c0178bfd1f5201dc32b807f2c19013e0278063005e06dc0ba8a2100ee020c0f5826902022e3c5c481f915c5020e01785cb010602265c484ef1705020e35681b7065a2dcc03291ae809f2f9c5ba802f19da1ab4194402f810600bc6718083009e00be031802f0666172c0db8089011e073c4f68647195a2fbc0498a2106f62c52049c4c700c5023e0db8063011a2e0c5a986472c620e6a044c6ad1f8100be041802f19c6013e2778cde805f) (ReplayFast.packedGroup 6 0x32e200ac08902ba21ac3d48009002a00ec544800306da0e5412f8079281e15b200ac00306da005400c811718ed006600a800306da0e5412f80190a66023a00cc36d002a025443587a9072a097c00195310125005600a800906da05740ad802d10d50056044815d10d61ea41b68003002a00a401f8019195100fe0ae8003007e0104345818a8083057443587a9000600ec16680090c320db44828b09281e0984036403f90d24b1c1b6881b10e620ac1b6868b042e38fc664402980060db466c80198226503a00ac08902ba21d43ed836d001200ec59b83d5002a504c68b40158012022401d8b3707aa0afc0ae88750fb60db400884110ca23b2c59e8321083a1fe4689400f88da1e64007400386da0054001862b1859000e001801502ba21a4963886b102a021200ac00302ba21ac3d4886d001200ec3548a89002a026c12f8d19003201e454895d6802b0024001803b15120db45ef86f302ba21b43548e4f1809000e1b6802900062f3c61680010099000e0148011072a488c5e88041007e1bcc001965b1819000e0088395244600a4020803f0de6097c5e886d300020ea400181892cb60ccc6038015178d0106004859f0076004403d8d190936061c008839524461b4c00083a900063ea41318182807f00443698be5052a00040bd402980220e54911800904be2f4401d86d30df200fc68c8041030e0a545ec8be11782000ca9b8015075a21ac438886902d220543c6883f258e1ecc0b682a529260cd419384ed00510106376801117a20104b2d8c0680831bb473b965b178d00fe37c8009072a097c01d801106da30a45e79243002a39dc1908bdf1d920afca998059194a058a01dc01100121b4c01f800100823dd412f8fc705a21e7c3ea885500e600ec00880090da600fc00080411eea097c09f8fc6807f013c01f8fa527f100fe1ca825f009e59a40048043007e0044ab988710e4221ac3ce8073114e07045b8815b16c5013e008957310e21c84435879d00120e54021816b04be01cc09f8b5e807f0044ab988710e4221ac3d4879d00121b4c0208f7504be01cc01f8b5f177a0d74359869109a100fe008957310d61e74369804110e21c840048f7504be01cc43a87db27f200ee32387b915ca18c45c940298ae6013c2ba873c802b0a1ca269536802300a400480150b4a0afc01d8011124a15ba01dc009023202aa00ac01100760db400a8417007e370c2d5403f86da004400a8e191a3200242d2803f00de15c436b940910d6194440a80a880df0db43548cc9166a42f4201403f86da004400a86a9187a31a463b864704462bfa01dc009002a1762016c4170181005600a835102ba21ac008836d005a15b437980c08053004402140158022010c00480110b4a1b3c353815d10d613f468c856f023d004601f8010801301bc008803f002a0024008815d10d621141ca825f005213bc01d40159a3200440418009109600440ae886b0f5201bc00a93f481070d440ae8869258e21ac422814707320df467288a2802b026c12f80148053057443588450f5236046068d7f281e00a40aa8cc506660aa479b8cf680df002404182c506da3734535806e8107020c1b68db906da19f46cc408380120db453582c28013020c04b800902ba21ac1b686a905aa36e2041c009010600fc1ca825f012e057443587a9012201e204bc00901060b14056803f0136097c048800902ba21ac3d48015012d0246136835117d20242056c00902ba21ac1b686a9015a0b545a440ad8012057443a87db0c6200240ae886b00020db435482d51a29020e004815d10da1aa45cc808281570bb408882f281535c14ac040a7805e562c38e40a3a31e2be2050c00729e100ee79c803a81231b3420280c68107294468c4071a49e492c2a790dc80a708ec017403799de13bc67d4027881e068c22483d7149e157c6f2401fa20e42ac2a7910280270ddc8fd4011814e004c9fb801f014e004c02980830f32097c23682711d92004429786db004e3f0a008c0a70026014c977808308da1e6400f82711d92022401792ad1b8e024401b8d7d0da6004430a85bf059a021c6268f57071e2354a67807119aa14f44418c3b055d024636983a900020fd2041c01f02d2029c009879900a602240998009083211b41388dc725de258c06994cf006e066c0d38c4d095e16fc0b740379b8e1e64219401f814e004c043879900a6097c0448033049a093c1368dc725de0344067801f001204cc42581c722f22e64218813f031e4ea4469401f814e093404485a3006e03fa009c083011200bc0488089014e004c00f825f0db621ac3d48fc312ca1e0ca0781ad1f31004e0418013011200bc048c5430a7a040c0c08a8a8027029c12f80131f85007e053801f0da6020c1d68009011200bc04880a10b7e152c879401f8da6020c1d680a7011200bc5f1826d012216fc30a871d003e028c352854b0a25028e2f78c7b2635007e136801f266a2e9498d4091801200bc74f84990121020e04182c5017a020c0008091814e097c7e186db10d61ea44b280a3193e1a0446940838112029c05680a9017a000405f86d30b7e16f412f802f0106343cab98c45048e21ac297850f0a0606943d486d10d4e4c3c048835b1fe613bc094831905d228b40614083805e022405380a90b7e117404180c50156142c12340c58b7e11742de95a6817f))) (q (ReplayFast.packedGroup 6 0x2600084c7000a00240318001002a131c7d486ad1a321bc47d5801f1f3e3e4403296a6803f2da40248bb2802b00040028d190de200540318fa90d5a3eac04695fb13d900560008005098e00260318b7b1f522c34678806b1895000e00092f50002000c0168005046234644bd801f0a260054973847d0c26034c071912b016e4b0c02381790011007e0008507005a04bc00280031dfe0e9c308949d00a64c6c1a88084802b0004001897b005a00141188d190de2144c029833d08da022c06780d32586011c2c084ad001205cc5bc8041146a0f8c2af8050801300041398005046201141c5801e800700b42888009007600e4001800101ee00141188981074e05e41bb801680070004004803901ee1a8c01680050a2214141188d190de24e34aa2843f06ce01ec4c083a702f2559400a80028073141401c931b271900e600085110a0a002436f8445168e015401d802d000a08c401c81790c220ac400bc001000a0cf400b403980020154002893d0a2208c468c86f111ae548ca39816128e20f341c093a500ee005403e401f803e29b2004c001005a1ba4363938d00023c94374869f000a1b24363869b25f624f42298eff0072015489c888901a2033c65296510c66071c1e9806d001100e600080050dd21b24a3980a8805b00b400080050462003427e8507007211f40718075008e05e4751403980ea014a016c5051e4a00b413b8001007a24f44d38505005a3c9401c843f0106001411880df028100f62828010802f0004002823106950046000802d001a001400b9557110a000400685110022131c00b80570cee11b4067803d0355015e000800d0022131c2888017000a249c17a81ab287e00f649e8166802f000400884c7005a003400288a50a22117400b869f10162bcc372835b0b7e049477088850355005e0008011098e003408d8257271a05a40028d19007a1b947c58e7d01561a6c2bf825f27aa11b4a62818f01a63294b28892b0ed2068c00b805d03be37940a88a3b1da2079c09b401780023e2c2bf8016807b000436f829c802300040068005114a00444c080ab074e0ec42dc807f0d4d0046016800d1d46000400282310a2226040418178801b144c008805700021ba436486c70d3e4bec2bf825f000a017c9ea9491032a003406780d32ca204e415481c709060f3405a800125f6001448684490a4200f492a40578002004412f8513025e34640168005293a014c97380ab05161b7c2fa8633132604844cb811b2612131c7478c390906331c666805d00c2242c6d4805700b5018600086f1000a36841cc868119ae00f42af9691011101763788fa906c636843d383990d02335c1dc80890b360aec6e240118002144c02e86eb0dca1b1ca4e801080bb0004289802d00ba1a6c36386c90dbe171c02f92f101e9017e000800500a6120424182350621017600085130dd25274029805d2636139a02ec0010a261ba4a4e805305164b9c68c812f068a1a8c2e386330de23ca49b18fc280b72f5461782ad1819015e2b1963313ae2e8a028c0bf1f5100b60008025000a00b4289805100ba015c02f82f505e611f4186949e805b0004030805b05e60bd418680550a22117c2298d190de200840128005015602bc2e5943f198e50ec0e3847d0b0212b4047802d017a028c98b8b4a817b02f47e1402d80024f2474088b30bee178a00fc01f005a45648d4854f219102f637880bd017f07143318b40817b158c05e803d2a3e09a459a40bda2b24a7476185831f0102be02a82b90157000437286c70021017e02f805281070004230893d28e61b2404183790dd101de00093c900b6018403b80410f4901de000857f000a00dc0538077146a5a442b18b3a814f062c7d48b331a1a3652037c06f1051001e05e80ab000a04d43718175000e029c04092e7015e346460c9037015902f6002850b000a143400286e302ea02ac040842d0a024c6c30f8e391d4502be00286e302ea02bc0678a76815f034c05580050dc61b1c057871b040a533c09a808125ce15f468c835704b202b2057c0ab000a1b8c363850b015d02ce79182b0815f034c067808105164b9c23e89eb124600d4a6792cb1a3202b6038804d1a9d02ae00286e302ea0662054c2310281026e63f820a812f353c0278095a4ae437c2a79252812700cc1ab9343049a5442048c643088602cc4e880af055501b65338acb0dda1a3c0488c308013224c004927b00da4a12048cc9f01fa2efa047ca35008622e2044c6471b3e33d2042c12d29563f0a00ac10304ce344431d4003976a00542778002810711144bd407d84621cfc1f6407b81c6034c06c899880f33b1c75f8e5080e745540278e6480df15c468c402f890e00ba036c48d005d0166245802e809f123c017404d892a00ba025c07d005d010e24c802e808314e4017403f88d200ba01ec531005d00ee2df8d88805b0834a8f4029a25e1b8c8a84019828600ba00acfa90316110c44e401186c200ba000c0011e5d0026025803c800735e465f8b95180a1d146794001802a000c004803b002200b443587a9035a0e5412f801500060044354801900020b4468c87d5152200a41f787b110ea00b60ae8d930dad00a60c58ca30c622c1a00cc39504be000c008957310d61ea4a07818b00320704662401980060e5412f80112ae621ac3d4940f10da1aa4376867d1c9e) (q (ReplayFast.packedGroup 6 0x15fc7c8801900b200b405a8037004e017c03d80010026001401f92a28027006402c80130d4e36d42d2808d1576023a000c52f09ee1aec378805908c655149c680010a5213743028595100d00de0128033804e006494c804d005e3b1c89592a28063009400c8022804f00440014025803e0032010c02b00190076007800c800302bc00040138026000200dc1a9000100660308000802f0174000401180720002007c0030a16000400880390a1a00040058091001e11f422580610046005a008c00100c200e4a2a8adf0116524499c80cf0042071c00d80b6801f19b426d8078801b00ec000400b8002014c01c80108003000428580028003000c015800100da00cc02c800d001601a403880e900d5003604c8031013a036470a8dd31a3211f4006400b818a0204000806d012202a427e80010066102c005816100da0164059800f004a02a404d80c11505003e99c800100da009c040400b800201b40108035267202b40404001800600ac00580bf0002008c062804b1cb60234051802d04d239ac9218d1928e202d474e400b801e002a000c023018a002c0198059008200041c995472dae02ac0248085063e182c05c8036800303140058001007a17cc05f8023000638e4443850f003a0064046826901450106062800b0082000400185f30a160202020c00b012a038c0708023018a00cc1c99547010e00de90a8d19018e38e40044001800200ca016c029012601f4109400b800600ac00585af00661844000400b80c63e44016803300b2002c956859f1d5e05dc1298fa700fe0202005c0370ce202f4005804500aa012c01f8ea12256496a005c00b066600cc02c806f2b5e062c1ea81ba806f00b4014837d00c62afc6ca8657006e19c402583331d4202ec90c403780c636541be80290066167c1298b55118601dc033402d808200b45608ad9159a00fc2b3857f00b6495c973938d24be02c4927402d8082011c6cd802d1f22086402580370112020a01bc55d116a00da023c041012e00a4023804b007e159c2bf805a812f15fc0208c1f0105022605a8d188107008c89a82191b1a012c01f805b9d3a44ac92b404186fa36dc0208dcb15aa08642b3804b004600de89a8e5b299e022a019c0030056030ca3980350192038c019847d024a000cb0e805b0d4e25247cb80cb006e169425980971a3100de0619473006a0324071803308fa000c092961d00b61a9c06586110b720202019c0c328e6049401a80330192038c070952101123e5c01b8057053219e4a8483cd0a5a020c92240cb818609f400140c3818a030a060c0030056031401180d30182031e062800300560c44287847d01010316001802b00465154a48808b2672033c01081c711d602da061c0c30a1a000a061c0030056008c060ce39017f000c0158ea2817b3e4432b830a816f018c51c40b58abe15c47c840af86ee17e2056d1730c2601e2000cb6700010016002836880d301a400040ab800a0b22054c3670001028e00280cc8143001419f409f800a249a04ac005287d024e0028d26812330e4000408f800a24d2046c0050e7d02262b08000810f0014b2f4085800a5142041c005149d01f600288bc80f756c40004079aa76000203bd565000101d6816800080e34f24000406d9e0a0002035d35d000101861d1800080bf1b94000405d8dc2000202dc6dd00010166364800080af1b1c0004055800a342a028c00519e101260028412808f00146844045800a2a72020c0051a2500f63068000807700141d340398dc6000201bc6e7000100b60028d16805715240004029800a00da013c0010d8e0a2c1b3870b0e1a11eca724019800214bc00c86e300521ddc02c912c80470014118401f80021524001401b93f22822005c6b90d760df2003c4db0b01001600080050a16000400285490016001c05d86e30055001e0008d190016001c00286e3003615fc04092e7090612040718035038e02b200dc001000a002c00386e318720202005c001143200142a4800b2672008c04580d105224fdc8958adf0176515417a85c906a6006c8d0802f234d002e00080051432007c34d86c70dc2002c2e0815904e6517a00fc001000a152468c801f264a028400892e708fa005401a9398803f0044000801f000a1524373857d01ee143400b401f800200142868a190a92038c0648017954a3a8a008c0111d6200bc75c401580f201341c64011809a013c947400d801a01c2007c371000100260048ac515a500262b88008801b353c02c80948013158c55f400380020014004800305f1002600080030dd634647c5857f0dca1b24363869b0d3a001400880090b8239f44ab80ab0ea24aac9ea8279010e063c6528093004d00262bf809104e60cf48c8809f2355000e0008005001208c4001811b001a1b7c00785050a224e344c085b90076004435380f7247e05e400b400f92f61204029949d0f8e05da006c0010012000c00282310dd21a7434d86c902ee0034289942103263a8a006c0010012000c374869b02ee1b2408d800504624e342df814123aa2374a1f8a1a8013000400484c7000a005400884fd0a0a141c006800e802b003497b400f802a11b40078926802b0004002805308fa038c56188fb035500360008009000a22942638015001a004428885bf12da3b8444291d502ae3df200ac6a109fe13f42828dbb0b8d) (ReplayFast.packedGroup 4 0xa000c071800708fa015c01380010022169c010805e800f002400280cf00250016013800300ae017c01580110002142c003800b28aa4fdc04f80050d4e16a42d294fb01490016013800300ae017c01580050001001e013800300ae017c015912b1a32001c00192e70de2009c02b805f0a1601d4015800d002a13940da8f291d4602dc7e1800f02621ab4781400d8006009c02b805f0a16002c9738d192b4a137401a8581038e0052002c3510019000e00f80030176000c9fb9455002e120c0138019005a001401f91a71eee48b416c82f50141006600b8483000600c40139155005e26048a540178006034c009c01f0115000e01380011a32000c00b800909ce4b9c9c68e8f09060d6400a80e3038d002600f8d190062009c03980090afe00dc05a802c8023009c34e850100bd003e031806500a1002600780248003007c00e8d19004a00640118063004a006400080b50012029c01440018afe009401980130afe009400c89810002398c008804322c1000601280191302018c7c8818b00b2017c03d850f000202d4004802907b6006a000c01913023ea4356818b069215fc7c880372a8a0004055802907b64a1a01bcec7009e4a8a009c02500c63ea4356818b0692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39685 : (runProg 6 (evenMask 217) (s39685,get4 s39685 0) p39685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h52 h56 h64 h84 h90 h100 h106 h107 h110 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s39685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R (R Z7135 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z4535 u102 102),Z7654,(R u71 Z745 71)⟩,⟨Z1589,(R (R (R Z5365 u90 90) u102 102) u109 109),Z1589,Z1589⟩,⟨Z2659,(R Z6525 u52 52),Z2659,Z2659⟩⟩,⟨⟨Z178,Z3876,Z7261,Z178⟩,⟨(R u20 Z921 20),(R (R Z4788 u90 90) u102 102),Z7791,(R u20 Z921 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5481 u109 109) u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6815,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4095 u78 78) u112 112),(R Z7401 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z4962 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5623 u107 107),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3234 u64 64),Z6919,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z573,(R Z4344 u112 112),Z7508,Z573⟩,⟨Z1375,Z5246,Z1375,Z1375⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z5749 u102 102),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3756,Z7174,(R u65 Z21 65)⟩,⟨Z781,(R Z4618 u107 107),Z7705,Z781⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5397 u90 90) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6734,Z2735,Z2735⟩⟩,⟨⟨Z261,(R Z3975 u78 78),Z7287,Z261⟩,⟨(R u20 Z982 20),Z4833,Z7829,(R u20 Z982 20)⟩,⟨Z1879,(R Z5509 u100 100),Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z6847 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4208 u100 100),Z7437,(R u65 Z422 65)⟩,⟨Z1182,(R (R Z5000 u78 78) u100 100),Z1182,Z1182⟩,⟨Z2204,(R (R Z5657 u100 100) u102 102),Z2204,Z2204⟩,⟨Z3335,Z6937,Z3335,Z3335⟩⟩,⟨⟨Z589,(R Z4386 u107 107),(R Z7544 u52 52),Z589⟩,⟨Z1427,(R Z5284 u107 107),Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R (R Z5817 u109 109) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z7055,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,Z7204,(R u1 Z38 1)⟩,⟨(R u1 Z821 1),(R Z4654 u112 112),(R Z7737 u28 28),(R u1 Z821 1)⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2780 62),Z6760,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4016 u107 107),Z7308,(R u7 Z309 7)⟩,⟨Z1067,(R Z4870 u107 107),Z1067,Z1067⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5537 u102 102),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3033 57),Z6873,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z497,(R (R Z4266 u90 90) u100 100),Z7457,Z497⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5036 u78 78) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2261,(R (R Z5689 u100 100) u112 112),Z2261,Z2261⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4434 u107 107),(R Z7586 u52 52),Z621⟩,⟨(R Z1472 u30 30),(R Z5313 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5846 u112 112),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,Z7075,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R Z7238 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z866 20),(R Z4734 u78 78),(R (R Z7757 u28 28) u52 52),(R u20 Z866 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5453 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2842,Z6789,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4060 u78 78) u90 90),(R Z7356 u28 28),(R u71 Z330 71)⟩,⟨(R Z1101 u30 30),(R Z4924 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2031 40),(R (R Z5589 u100 100) u107 107),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨(R Z541 u107 107),Z4315,Z7483,(R Z541 u107 107)⟩,⟨(R Z1312 u28 28),(R Z5210 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2403,(R (R (R Z5725 u102 102) u109 109) u112 112),Z2403,Z2403⟩,⟨Z3443,(R Z6994 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4482 u100 100) u109 109),Z7615,(R u7 Z707 7)⟩,⟨Z1560,(R Z5335 u90 90),Z1560,Z1560⟩,⟨(R Z2638 u52 52),Z6269,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3633,Z7107,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7146,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4548 u102 102),(R Z7676 u52 52),(R u71 Z751 71)⟩,⟨Z1597,(R (R Z5369 u90 90) u102 102),Z1597,Z1597⟩,⟨Z2664,Z6705,Z2664,Z2664⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3880,Z7266,(R (R Z191 u84 84) u100 100)⟩,⟨Z943,(R Z4801 u100 100),(R Z7796 u52 52),Z943⟩,⟨Z1820,(R Z5486 u109 109),Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z6823,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4107 u78 78),(R Z7409 u52 52),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z4973 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2171 106),(R Z5632 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3257,Z6923,Z3257,Z3257⟩⟩,⟨⟨Z577,Z4352,Z7515,Z577⟩,⟨Z1379,(R (R Z5251 u100 100) u112 112),Z1379,Z1379⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z5792 u107 107) u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3508,Z7038,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7186 u52 52),(R u65 Z26 65)⟩,⟨Z790,(R (R Z4624 u109 109) u112 112),Z7714,Z790⟩,⟨Z1649,(R Z5403 u90 90),Z1649,Z1649⟩,⟨Z2744,Z6742,Z2744,Z2744⟩⟩,⟨⟨Z267,Z3990,(R Z7292 u52 52),Z267⟩,⟨Z1023,(R (R Z4841 u100 100) u109 109),(R Z7838 u52 52),Z1023⟩,⟨Z1897,Z5515,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6856,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4223 u109 109),Z7443,(R u65 Z430 65)⟩,⟨(R u56 Z1191 56),(R (R Z5006 u78 78) u102 102),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2210,(R (R Z5662 u100 100) u102 102),Z2210,Z2210⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨Z593,(R Z4391 u109 109),Z7561,Z593⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5288 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R (R Z5822 u109 109) u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7060,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,Z7212,(R u1 Z42 1)⟩,⟨(R u1 Z830 1),(R Z4667 u112 112),(R Z7741 u28 28),(R u1 Z830 1)⟩,⟨(R u65 Z1700 65),(R Z5435 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6766,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u112 112),Z7316,(R u7 Z317 7)⟩,⟨Z1074,(R Z4877 u109 109),Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R Z5553 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6882,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z509,(R (R Z4278 u90 90) u107 107),Z7465,Z509⟩,⟨(R u57 Z1242 57),(R Z5043 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2284 106),(R Z5698 u100 100),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4443 u112 112),(R Z7591 u28 28),(R (R Z649 u78 78) u109 109)⟩,⟨Z1490,(R (R Z5318 u90 90) u107 107),Z1490,Z1490⟩,⟨(R (R Z2612 u118 118) u122 122),Z5853,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3609,(R Z7080 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7242,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z879 20),(R (R Z4740 u78 78) u102 102),(R Z7765 u28 28),(R u20 Z879 20)⟩,⟨Z1773,(R Z5458 u102 102),Z1773,Z1773⟩,⟨Z2865,Z6795,Z2865,Z2865⟩⟩,⟨⟨Z334,(R Z4067 u78 78),Z7371,Z334⟩,⟨Z1108,(R Z4931 u78 78),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5594 u100 100),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6899 u52 52),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z546,(R Z4322 u100 100),(R Z7488 u52 52),Z546⟩,⟨Z1353,(R Z5215 u112 112),Z1353,Z1353⟩,⟨Z2408,(R (R Z5732 u102 102) u112 112),Z2408,Z2408⟩,⟨Z3449,(R (R Z6999 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4490 u100 100),Z7622,(R u7 Z716 7)⟩,⟨Z1565,(R (R Z5341 u90 90) u102 102),Z1565,Z1565⟩,⟨Z2644,(R Z6395 u52 52),Z2644,Z2644⟩,⟨Z3644,Z7119,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,Z7155,(R u1 Z13 1)⟩,⟨Z768,(R (R Z4595 u107 107) u112 112),(R Z7691 u28 28),Z768⟩,⟨Z1602,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1602,Z1602⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6717,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z7274,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z964 u84 84),(R Z4814 u100 100),Z7802,(R Z964 u84 84)⟩,⟨Z1827,(R Z5492 u112 112),Z1827,Z1827⟩,⟨(R u57 Z2944 57),Z6835,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4116 u78 78),Z7419,(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R Z4986 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5637 u112 112),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6928,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z581,Z4364,(R Z7520 u52 52),Z581⟩,⟨Z1386,(R (R Z5259 u102 102) u107 107),Z1386,Z1386⟩,⟨(R u40 Z2472 40),(R (R Z5798 u107 107) u112 112),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3517,Z7042,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7192 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z807 u78 78) u112 112),(R Z4635 u109 109),Z7720,(R (R Z807 u78 78) u112 112)⟩,⟨(R Z1657 u128 128),(R Z5414 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2764,Z6748,Z2764,Z2764⟩⟩,⟨⟨Z271,Z3995,(R Z7297 u28 28),Z271⟩,⟨Z1044,(R Z4848 u100 100),Z7850,Z1044⟩,⟨(R (R Z1922 u102 102) u109 109),(R (R Z5524 u100 100) u109 109),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u57 Z3019 57),(R Z6861 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,Z4240,(R Z7447 u28 28),Z452⟩,⟨(R u20 Z1199 20),(R (R Z5011 u78 78) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2247,(R (R Z5675 u100 100) u107 107),Z2247,Z2247⟩,⟨Z3372,Z6947,Z3372,Z3372⟩⟩,⟨⟨Z597,Z4408,(R Z7568 u28 28),Z597⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5296 u112 112),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2581 u52 52),(R Z5830 u109 109),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3570,(R Z7066 u52 52),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7218,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4688,(R (R Z7746 u28 28) u52 52),(R u65 Z847 65)⟩,⟨Z1706,Z5439,Z1706,Z1706⟩,⟨Z2825,(R Z6777 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R Z7330 u52 52),(R u71 Z321 71)⟩,⟨Z1079,(R Z4885 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5562 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z6886,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z517,(R (R Z4283 u90 90) u109 109),Z7470,Z517⟩,⟨(R u121 Z1274 121),(R Z5195 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,(R Z5704 u100 100),Z2313,Z2313⟩,⟨Z3422,Z6983,Z3422,Z3422⟩⟩,⟨⟨Z657,Z4466,(R Z7596 u28 28),Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5322 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z5868,Z2629,Z2629⟩,⟨Z3614,Z7088,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R Z7250 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4746 u78 78),Z7770,(R (R Z911 u84 84) u90 90)⟩,⟨Z1782,(R Z5463 u102 102),Z1782,Z1782⟩,⟨(R Z2872 u120 120),Z6802,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4074 u78 78) u100 100),Z7385,(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z4941 u78 78) u90 90) u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5601 u102 102) u112 112),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6903,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z551,(R Z4334 u107 107),Z7494,Z551⟩,⟨(R Z1363 u28 28),(R Z5224 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,(R (R Z5737 u102 102) u112 112),Z2413,Z2413⟩,⟨Z3455,Z7015,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z4506 u100 100),(R Z7632 u52 52),(R u7 Z723 7)⟩,⟨Z1577,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1577,Z1577⟩,⟨Z2648,Z6425,Z2648,Z2648⟩,⟨Z3651,Z7124,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7167,(R u1 Z17 1)⟩,⟨Z777,(R Z4604 u107 107),(R Z7696 u28 28),Z777⟩,⟨Z1606,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1606,Z1606⟩,⟨Z2719,Z6725,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3911 u90 90),Z7279,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4822,(R Z7815 u52 52),Z969⟩,⟨(R u40 Z1836 40),Z5497,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2948 57),(R Z6842 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4196,Z7428,(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z4994 u78 78) u100 100) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z5646,Z2194,Z2194⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩,⟨⟨Z585,(R Z4374 u100 100),(R (R Z7529 u28 28) u52 52),Z585⟩,⟨Z1391,(R Z5264 u102 102),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z5803 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z7049,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z7199,(R u65 Z34 65)⟩,⟨Z811,(R Z4644 u109 109),(R Z7728 u52 52),Z811⟩,⟨(R u1 Z1666 1),(R Z5423 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6752,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4002 u100 100),Z7301,(R (R Z298 u78 78) u102 102)⟩,⟨Z1051,(R Z4857 u102 102),Z1051,Z1051⟩,⟨Z1931,(R (R Z5533 u102 102) u107 107),Z1931,Z1931⟩,⟨(R u57 Z3029 57),(R Z6867 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4258 u90 90),(R Z7452 u28 28),(R u106 Z470 106)⟩,⟨Z1222,(R (R Z5027 u78 78) u107 107),Z1222,Z1222⟩,⟨Z2251,(R (R (R Z5680 u100 100) u109 109) u112 112),Z2251,Z2251⟩,⟨Z3378,Z6955,Z3378,Z3378⟩⟩,⟨⟨Z609,Z4419,(R Z7578 u28 28),Z609⟩,⟨Z1464,Z5302,Z1464,Z1464⟩,⟨Z2589,(R Z5839 u112 112),Z2589,Z2589⟩,⟨Z3579,Z7071,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7227,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4714,(R (R Z7752 u28 28) u52 52),(R u65 Z854 65)⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨(R u56 Z2832 56),Z6782,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4055 u78 78),Z7346,(R u71 Z326 71)⟩,⟨Z1088,Z4893,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5576,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6890,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z522,(R Z4306 u90 90),Z7475,Z522⟩,⟨(R u121 Z1280 121),(R (R Z5201 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u46 46),(R (R Z5720 u102 102) u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,Z6988,Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4477 u100 100) u107 107),(R Z7603 u52 52),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,(R (R Z5329 u90 90) u102 102),Z1556,Z1556⟩,⟨Z2633,Z6031,Z2633,Z2633⟩,⟨Z3618,(R Z7097 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,(R (R Z7255 u28 28) u52 52),(R u20 Z158 20)⟩,⟨(R Z915 u90 90),Z4771,(R Z7780 u52 52),(R Z915 u90 90)⟩,⟨Z1791,(R Z5476 u107 107),Z1791,Z1791⟩,⟨(R Z2876 u120 120),(R Z6808 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4087 u78 78) u107 107),(R Z7393 u52 52),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z4951 u78 78) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R (R Z5617 u107 107) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,Z6910,Z3211,Z3211⟩⟩,⟨⟨Z559,(R Z4339 u109 109),Z7501,Z559⟩,⟨Z1370,(R Z5238 u107 107),Z1370,Z1370⟩,⟨Z2425,(R Z5742 u102 102),Z2425,Z2425⟩,⟨Z3469,Z7021,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4524 u102 102) u109 109),(R Z7641 u52 52),(R u71 Z736 71)⟩,⟨Z1583,(R (R Z5358 u90 90) u100 100),Z1583,Z1583⟩,⟨Z2655,Z6505,Z2655,Z2655⟩,⟨Z3670,(R Z7130 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7139,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4539 u102 102),Z7661,(R u71 Z746 71)⟩,⟨Z1591,(R (R (R Z5366 u90 90) u102 102) u112 112),Z1591,Z1591⟩,⟨Z2660,Z6529,Z2660,Z2660⟩⟩,⟨⟨(R Z188 u84 84),Z3877,Z7262,(R Z188 u84 84)⟩,⟨(R u20 Z922 20),(R (R Z4790 u90 90) u107 107),(R Z7792 u52 52),(R u20 Z922 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5482 u109 109),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6816 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4096 u78 78) u112 112),Z7405,(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z4964 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2164 106),(R Z5624 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3254,Z6920,Z3254,Z3254⟩⟩,⟨⟨Z574,Z4346,(R Z7510 u52 52),Z574⟩,⟨Z1376,(R (R Z5247 u100 100) u102 102),Z1376,Z1376⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z5752 u102 102),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3501,(R Z7032 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3757,Z7175,(R u65 Z22 65)⟩,⟨Z782,(R Z4619 u107 107),Z7706,Z782⟩,⟨Z1637,(R (R Z5398 u90 90) u112 112),Z1637,Z1637⟩,⟨Z2738,Z6735,Z2738,Z2738⟩⟩,⟨⟨Z263,(R Z3976 u78 78),(R Z7288 u52 52),Z263⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4834,(R Z7830 u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1893,(R Z5510 u102 102),Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6850,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4212 u102 102),Z7438,(R u65 Z424 65)⟩,⟨(R u20 Z1183 20),(R (R Z5001 u78 78) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2206,(R (R Z5658 u100 100) u102 102),Z2206,Z2206⟩,⟨Z3339,Z6938,Z3339,Z3339⟩⟩,⟨⟨Z590,(R Z4387 u107 107),Z7548,Z590⟩,⟨Z1430,(R (R Z5285 u109 109) u112 112),Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R (R Z5818 u109 109) u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,Z7056,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R Z7205 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4655 u112 112),(R Z7738 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5431 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2781 62),Z6761,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4018 u109 109),Z7309,(R u7 Z312 7)⟩,⟨Z1070,(R Z4871 u107 107),Z1070,Z1070⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5538 u102 102),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3034 57),Z6878,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,(R (R Z4267 u90 90) u100 100),Z7458,Z499⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5037 u78 78) u112 112),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2262,(R (R Z5691 u100 100) u112 112),Z2262,Z2262⟩,⟨Z3386,(R Z6969 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z623,(R Z4438 u109 109),(R Z7588 u28 28),Z623⟩,⟨Z1484,(R Z5314 u90 90),Z1484,Z1484⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5848 u112 112),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z7239,Z88⟩,⟨(R u20 Z868 20),(R (R Z4735 u78 78) u90 90),(R Z7758 u28 28),(R u20 Z868 20)⟩,⟨Z1765,(R (R Z5455 u102 102) u107 107),Z1765,Z1765⟩,⟨Z2851,Z6790,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z331 71),(R Z4062 u78 78),(R Z7359 u28 28),(R u71 Z331 71)⟩,⟨(R Z1102 u30 30),(R (R Z4925 u78 78) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z2032 40),(R (R Z5591 u100 100) u112 112),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3117,Z6895,Z3117,Z3117⟩⟩,⟨⟨(R Z543 u107 107),Z4316,(R Z7484 u52 52),(R Z543 u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5211 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,(R (R Z5726 u102 102) u109 109),Z2404,Z2404⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4484 u100 100) u109 109),Z7619,(R u7 Z710 7)⟩,⟨Z1562,(R Z5336 u90 90),Z1562,Z1562⟩,⟨Z2640,Z6271,Z2640,Z2640⟩,⟨Z3635,Z7112,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7148,(R u1 Z9 1)⟩,⟨Z754,(R (R Z4591 u107 107) u109 109),(R Z7683 u52 52),Z754⟩,⟨Z1598,(R (R Z5371 u90 90) u102 102),Z1598,Z1598⟩,⟨Z2665,Z6713,Z2665,Z2665⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3881,Z7268,(R (R Z192 u84 84) u100 100)⟩,⟨Z954,(R Z4806 u112 112),Z7799,Z954⟩,⟨Z1822,(R Z5488 u112 112),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4108 u78 78),Z7412,(R Z386 u104 104)⟩,⟨(R u7 Z1149 7),(R (R Z4982 u78 78) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5633 u112 112),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6924,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4354,Z7516,Z578⟩,⟨Z1381,(R Z5253 u100 100),Z1381,Z1381⟩,⟨(R u40 Z2459 40),(R (R Z5794 u107 107) u109 109),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3510,Z7039,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,Z7188,(R u65 Z27 65)⟩,⟨Z801,(R Z4627 u109 109),Z7715,Z801⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5406 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2757,Z6744,Z2757,Z2757⟩⟩,⟨⟨Z268,Z3991,Z7293,Z268⟩,⟨Z1025,(R (R Z4842 u100 100) u112 112),Z7841,Z1025⟩,⟨Z1909,Z5516,Z1909,Z1909⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6857,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),(R Z7444 u28 28),(R u65 Z431 65)⟩,⟨(R u20 Z1193 20),(R (R Z5007 u78 78) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2212,(R (R (R Z5672 u100 100) u107 107) u109 109),Z2212,Z2212⟩,⟨Z3353,Z6943,Z3353,Z3353⟩⟩,⟨⟨Z594,(R Z4396 u112 112),(R Z7564 u52 52),Z594⟩,⟨(R Z1443 u90 90),(R Z5292 u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 Z2550 121),(R Z5824 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7061,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7213 u52 52),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4671 u112 112),(R Z7742 u28 28),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5436 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),(R Z6769 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4023 u112 112),(R Z7322 u28 28),(R u71 Z318 71)⟩,⟨Z1075,(R Z4882 u109 109),Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R Z5557 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R Z6883 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z512,(R (R Z4279 u90 90) u107 107),(R Z7466 u52 52),Z512⟩,⟨(R u57 Z1244 57),(R Z5046 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),(R Z5700 u100 100),(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨(R Z651 u109 109),Z4450,(R Z7593 u28 28),(R Z651 u109 109)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5319 u90 90) u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2613,Z5856,Z2613,Z2613⟩,⟨Z3610,Z7081,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7244,(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z4742 u78 78) u107 107),(R (R Z7766 u28 28) u52 52),Z882⟩,⟨Z1776,(R Z5459 u102 102),Z1776,Z1776⟩,⟨Z2866,(R Z6796 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),(R Z4068 u78 78),(R Z7375 u52 52),(R u7 Z335 7)⟩,⟨Z1114,(R (R Z4937 u78 78) u90 90),Z1114,Z1114⟩,⟨(R u40 Z2041 40),(R Z5596 u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3123 u122 122) u128 128),Z6900,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z547,(R Z4325 u102 102),Z7489,Z547⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2409,(R (R Z5733 u102 102) u112 112),Z2409,Z2409⟩,⟨Z3451,Z7003,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R Z4494 u100 100),Z7627,(R u7 Z719 7)⟩,⟨Z1566,(R Z5346 u90 90),Z1566,Z1566⟩,⟨Z2645,Z6405,Z2645,Z2645⟩,⟨Z3645,Z7120,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7157,(R u1 Z14 1)⟩,⟨Z770,(R (R Z4596 u107 107) u112 112),(R Z7693 u28 28),Z770⟩,⟨Z1603,(R (R Z5384 u90 90) u107 107),Z1603,Z1603⟩,⟨(R (R Z2716 u84 84) u100 100),Z6719,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,Z7275,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),(R Z4815 u102 102),(R Z7806 u52 52),(R Z966 u84 84)⟩,⟨(R u40 Z1829 40),(R Z5493 u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2945 57),(R Z6837 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4118 u78 78),Z7420,(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),(R Z4987 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5638,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3263 u125 125),Z6929,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z582,Z4366,(R Z7524 u28 28),Z582⟩,⟨Z1388,(R (R Z5261 u102 102) u112 112),Z1388,Z1388⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5800 u107 107) u112 112),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7195,(R u65 Z31 65)⟩,⟨(R (R Z808 u78 78) u112 112),(R Z4636 u109 109),(R Z7721 u52 52),(R (R Z808 u78 78) u112 112)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5419 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6749,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),Z3996,Z7298,(R Z294 u78 78)⟩,⟨Z1046,(R (R Z4852 u102 102) u112 112),(R Z7851 u52 52),Z1046⟩,⟨(R Z1923 u109 109),(R (R Z5525 u100 100) u112 112),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z457,Z4248,(R Z7449 u28 28),Z457⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2248,(R (R Z5676 u100 100) u107 107),Z2248,Z2248⟩,⟨Z3373,(R Z6949 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z598,Z4414,Z7572,Z598⟩,⟨Z1447,(R Z5297 u112 112),Z1447,Z1447⟩,⟨(R Z2582 u52 52),(R Z5831 u109 109),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3572,Z7068,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,Z7221,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4696,(R Z7748 u28 28),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5443 u100 100) u102 102),Z1712,Z1712⟩,⟨(R u56 Z2826 56),Z6779,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4032,Z7332,(R u71 Z322 71)⟩,⟨Z1080,(R Z4888 u112 112),Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R Z5565 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z518,(R (R Z4284 u90 90) u109 109),Z7471,Z518⟩,⟨(R u121 Z1276 121),(R (R Z5196 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u46 46),(R Z5707 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,Z6984,Z3424,Z3424⟩⟩,⟨⟨Z663,Z4467,Z7598,Z663⟩,⟨(R Z1499 u125 125),(R Z5325 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2630,Z6005,Z2630,Z2630⟩,⟨Z3615,Z7089,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R Z7251 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4747 u78 78),Z7772,(R (R Z912 u84 84) u90 90)⟩,⟨Z1787,(R (R Z5473 u107 107) u109 109),Z1787,Z1787⟩,⟨(R Z2873 u120 120),Z6803,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4076 u78 78) u100 100),(R Z7386 u52 52),(R u7 Z339 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z4943 u78 78) u90 90) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u40 Z2052 40),(R Z5602 u102 102),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6905,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z553,(R Z4335 u107 107),Z7495,Z553⟩,⟨(R Z1364 u28 28),Z5229,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,(R Z5738 u102 102),Z2415,Z2415⟩,⟨Z3456,Z7016,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z4508 u100 100),Z7634,(R u7 Z725 7)⟩,⟨Z1578,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1578,Z1578⟩,⟨Z2649,Z6427,Z2649,Z2649⟩,⟨Z3661,(R Z7126 u52 52),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7168 u52 52),(R u1 Z18 1)⟩,⟨Z778,(R Z4608 u107 107),Z7698,Z778⟩,⟨Z1614,(R (R Z5392 u90 90) u109 109),Z1614,Z1614⟩,⟨Z2722,Z6731,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u100 100),Z7280,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z971 20),(R Z4829 u107 107),(R Z7821 u52 52),(R u20 Z971 20)⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4199,Z7433,(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4995 u78 78) u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2196,Z2196⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨Z586,(R Z4376 u100 100),(R Z7530 u28 28),Z586⟩,⟨Z1392,(R Z5266 u102 102),Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R Z5806 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7050,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3786,(R Z7200 u52 52),Z35⟩,⟨(R u1 Z814 1),(R Z4646 u109 109),Z7729,(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5424 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),Z6753,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4007 u102 102),Z7303,(R u7 Z302 7)⟩,⟨Z1054,(R Z4858 u102 102),Z1054,Z1054⟩,⟨(R u40 Z1936 40),(R (R Z5534 u102 102) u109 109),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z3030 57),Z6870,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4260 u90 90),Z7453,(R u106 Z481 106)⟩,⟨(R Z1229 u84 84),(R (R Z5028 u78 78) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2252,(R (R Z5686 u100 100) u109 109),Z2252,Z2252⟩,⟨Z3380,Z6956,Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4422 u100 100),Z7581,Z615⟩,⟨(R Z1469 u30 30),Z5303,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2590,(R Z5842 u112 112),Z2590,Z2590⟩,⟨Z3589,(R Z7072 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R Z7228 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4716,(R Z7753 u28 28),(R u65 Z856 65)⟩,⟨(R Z1738 u42 42),(R Z5449 u100 100),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u56 Z2833 56),(R Z6783 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4056 u78 78),Z7347,(R u71 Z327 71)⟩,⟨(R Z1097 u30 30),Z4894,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z5580,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6891 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z525,(R Z4308 u90 90),Z7476,Z525⟩,⟨(R Z1282 u90 90),(R Z5202 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,(R (R Z5721 u102 102) u107 107),Z2321,Z2321⟩,⟨Z3430,(R Z6990 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4478 u100 100) u107 107),Z7604,(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R Z5331 u90 90) u107 107),Z1557,Z1557⟩,⟨(R Z2634 u52 52),Z6209,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3873,(R Z7256 u28 28),(R u20 Z160 20)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4777 u112 112),Z7781,(R (R Z916 u84 84) u90 90)⟩,⟨Z1803,(R Z5477 u107 107),Z1803,Z1803⟩,⟨Z2877,Z6811,Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4088 u78 78) u107 107),Z7398,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1135 7),(R (R Z4954 u78 78) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R (R Z5618 u107 107) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,Z6911,Z3231,Z3231⟩⟩,⟨⟨Z561,(R Z4340 u109 109),(R Z7502 u28 28),Z561⟩,⟨Z1372,(R Z5240 u112 112),Z1372,Z1372⟩,⟨Z2426,(R Z5743 u102 102),Z2426,Z2426⟩,⟨Z3470,Z7023,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4526 u102 102) u112 112),(R Z7646 u28 28),(R u71 Z739 71)⟩,⟨Z1585,(R (R Z5361 u90 90) u100 100),Z1585,Z1585⟩,⟨Z2656,Z6509,Z2656,Z2656⟩,⟨Z3689,(R Z7131 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z7143 u52 52),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4540 u102 102),Z7674,(R u71 Z748 71)⟩,⟨Z1592,(R (R Z5367 u90 90) u102 102),Z1592,Z1592⟩,⟨Z2661,(R Z6559 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R Z189 u100 100),Z3878,Z7264,(R Z189 u100 100)⟩,⟨(R u20 Z924 20),(R (R Z4792 u90 90) u112 112),Z7793,(R u20 Z924 20)⟩,⟨(R Z1817 u107 107),(R Z5483 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2936 57),Z6818,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4097 u78 78),Z7407,(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z4967 u78 78) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5626 u109 109),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3255,Z6921,Z3255,Z3255⟩⟩,⟨⟨Z575,Z4348,(R Z7512 u28 28),Z575⟩,⟨Z1377,(R (R Z5249 u100 100) u107 107),Z1377,Z1377⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z5790 u107 107) u109 109),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3503,(R Z7036 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7178 u28 28),(R u65 Z23 65)⟩,⟨Z783,(R Z4620 u107 107),Z7708,Z783⟩,⟨Z1638,(R (R Z5399 u90 90) u112 112),Z1638,Z1638⟩,⟨Z2740,Z6737,Z2740,Z2740⟩⟩,⟨⟨Z264,(R Z3986 u90 90),Z7289,Z264⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4838 u100 100) u102 102),Z7831,(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1894,(R Z5512 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4220 u107 107),Z7440,(R u65 Z427 65)⟩,⟨Z1184,(R (R (R Z5003 u78 78) u102 102) u107 107),Z1184,Z1184⟩,⟨Z2207,(R (R Z5659 u100 100) u102 102),Z2207,Z2207⟩,⟨Z3341,Z6939,Z3341,Z3341⟩⟩,⟨⟨Z591,(R Z4388 u107 107),Z7549,Z591⟩,⟨Z1439,(R Z5286 u109 109),Z1439,Z1439⟩,⟨(R u121 Z2544 121),(R (R Z5819 u109 109) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z7058 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,Z7209,(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z4656 u112 112),(R (R Z7739 u28 28) u52 52),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5432 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6762 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4019 u109 109),(R Z7310 u28 28),(R u7 Z314 7)⟩,⟨Z1072,(R Z4875 u107 107),Z1072,Z1072⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5541 u102 102),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z3045 121),(R Z6879 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z503,(R (R Z4268 u90 90) u100 100),(R Z7459 u52 52),Z503⟩,⟨Z1235,(R (R Z5038 u78 78) u112 112),Z1235,Z1235⟩,⟨(R Z2264 u42 42),(R (R Z5692 u100 100) u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3388,Z6971,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4439 u109 109),(R Z7589 u28 28),Z625⟩,⟨Z1485,(R (R Z5315 u90 90) u100 100),Z1485,Z1485⟩,⟨(R Z2610 u122 122),(R Z5849 u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3606,Z7078,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,Z7240,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z875 20),(R Z4736 u78 78),(R Z7763 u28 28),(R u20 Z875 20)⟩,⟨Z1766,(R (R Z5456 u102 102) u109 109),Z1766,Z1766⟩,⟨Z2862,(R Z6791 u52 52),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z332 71),(R Z4063 u78 78),(R (R Z7360 u28 28) u52 52),(R u71 Z332 71)⟩,⟨Z1103,(R (R Z4926 u78 78) u102 102),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5592 u100 100),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6897,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R Z544 u107 107),Z4318,Z7485,(R Z544 u107 107)⟩,⟨Z1341,(R Z5213 u107 107),Z1341,Z1341⟩,⟨Z2406,(R (R Z5728 u102 102) u109 109),Z2406,Z2406⟩,⟨Z3446,(R Z6997 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4486 u100 100) u112 112),Z7620,(R u7 Z713 7)⟩,⟨Z1563,(R Z5339 u90 90),Z1563,Z1563⟩,⟨Z2642,Z6281,Z2642,Z2642⟩,⟨Z3641,Z7117,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,Z7151,(R u1 Z11 1)⟩,⟨Z758,(R (R Z4592 u107 107) u109 109),Z7684,Z758⟩,⟨Z1600,(R (R Z5372 u90 90) u102 102),Z1600,Z1600⟩,⟨Z2694,Z6715,Z2694,Z2694⟩⟩,⟨⟨Z194,Z3882,Z7271,Z194⟩,⟨Z958,Z4807,Z7800,Z958⟩,⟨(R u40 Z1823 40),(R Z5489 u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4114 u78 78),(R Z7413 u28 28),Z387⟩,⟨(R u71 Z1158 71),(R (R Z4984 u78 78) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5634 u112 112),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6925,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z579,Z4356,Z7518,Z579⟩,⟨Z1384,(R Z5254 u100 100),Z1384,Z1384⟩,⟨Z2461,(R (R Z5796 u107 107) u112 112),Z2461,Z2461⟩,⟨Z3512,Z7040,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7190,(R u65 Z28 65)⟩,⟨(R Z805 u78 78),(R Z4630 u109 109),(R Z7716 u52 52),(R Z805 u78 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5407 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2758,Z6745,Z2758,Z2758⟩⟩,⟨⟨Z269,Z3992,Z7294,Z269⟩,⟨Z1028,(R Z4843 u100 100),(R Z7842 u52 52),Z1028⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5521 u100 100) u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6859,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R Z4227 u112 112),(R Z7445 u28 28),Z436⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5008 u78 78) u102 102),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2213,(R (R (R Z5673 u100 100) u107 107) u112 112),Z2213,Z2213⟩,⟨Z3355,(R Z6944 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z595,Z4399,(R Z7566 u52 52),Z595⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5293 u112 112),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),(R Z5827 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7062,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7216,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R Z4672 u112 112),(R Z7744 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),Z6770,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4024 u112 112),Z7325,(R u71 Z319 71)⟩,⟨Z1076,(R Z4883 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5558 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z6884,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R (R Z4280 u90 90) u107 107),Z7467,Z514⟩,⟨(R u57 Z1245 57),(R Z5050 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,(R Z5701 u100 100),Z2308,Z2308⟩,⟨Z3415,(R Z6980 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z653,Z4462,(R Z7594 u28 28),Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5320 u90 90) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2625,Z5859,Z2625,Z2625⟩,⟨Z3611,Z7082,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7245,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R (R Z4744 u78 78) u112 112),(R (R Z7768 u28 28) u52 52),Z897⟩,⟨Z1777,(R Z5460 u102 102),Z1777,Z1777⟩,⟨Z2868,Z6799,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4070 u78 78),Z7377,(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4939 u78 78) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5597 u100 100),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6901,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,(R Z4327 u102 102),Z7490,Z548⟩,⟨Z1359,Z5218,Z1359,Z1359⟩,⟨Z2411,(R (R Z5734 u102 102) u112 112),Z2411,Z2411⟩,⟨Z3452,Z7010,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R Z4498 u100 100),(R Z7628 u52 52),(R u7 Z720 7)⟩,⟨Z1569,(R Z5347 u90 90),Z1569,Z1569⟩,⟨Z2646,(R Z6409 u28 28),Z2646,Z2646⟩,⟨Z3647,Z7121,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7160,(R u1 Z15 1)⟩,⟨Z771,(R Z4600 u107 107),(R Z7694 u28 28),Z771⟩,⟨Z1604,(R (R Z5385 u90 90) u107 107),Z1604,Z1604⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6720,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z7276 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z967 u84 84),Z4820,Z7812,(R Z967 u84 84)⟩,⟨(R u40 Z1831 40),Z5494,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2946 57),(R Z6840 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4119 u78 78),(R Z7421 u52 52),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z4991 u78 78) u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2191,Z5639,Z2191,Z2191⟩,⟨Z3317,(R Z6930 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z583,Z4368,(R Z7525 u28 28),Z583⟩,⟨Z1389,(R Z5262 u102 102),Z1389,Z1389⟩,⟨Z2507,(R (R Z5801 u107 107) u112 112),Z2507,Z2507⟩,⟨Z3521,Z7044,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7196,(R u65 Z32 65)⟩,⟨(R Z809 u112 112),(R Z4642 u109 109),Z7722,(R Z809 u112 112)⟩,⟨Z1659,(R Z5420 u102 102),Z1659,Z1659⟩,⟨(R (R Z2767 u118 118) u125 125),Z6750,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3998,Z7299,(R (R Z295 u78 78) u102 102)⟩,⟨Z1047,(R Z4853 u102 102),(R Z7852 u52 52),Z1047⟩,⟨(R u40 Z1925 40),(R Z5527 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3021 57),Z6865,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z461,(R Z4254 u90 90),(R Z7450 u28 28),Z461⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5023 u78 78) u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2249,(R (R Z5678 u100 100) u107 107),Z2249,Z2249⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4416,(R Z7576 u52 52),Z599⟩,⟨Z1458,Z5299,Z1458,Z1458⟩,⟨(R Z2584 u52 52),(R Z5834 u109 109),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3574,Z7069,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,Z7223,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4704,(R Z7750 u28 28),(R u65 Z851 65)⟩,⟨Z1724,(R (R Z5445 u100 100) u107 107),Z1724,Z1724⟩,⟨(R u56 Z2827 56),Z6780,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R Z7333 u28 28),(R u71 Z324 71)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5571 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6888,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z519,(R Z4291 u90 90),(R Z7472 u52 52),Z519⟩,⟨(R u121 Z1277 121),(R (R Z5197 u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u46 46),(R (R (R Z5718 u102 102) u107 107) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z6985,Z3425,Z3425⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4469 u100 100) u102 102),Z7599,(R Z673 u30 30)⟩,⟨Z1553,(R Z5326 u90 90),Z1553,Z1553⟩,⟨Z2631,Z6007,Z2631,Z2631⟩,⟨Z3616,Z7091,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7253 u28 28),Z141⟩,⟨(R Z913 u84 84),(R Z4750 u78 78),Z7778,(R Z913 u84 84)⟩,⟨Z1788,(R (R Z5474 u107 107) u112 112),Z1788,Z1788⟩,⟨(R Z2874 u120 120),(R Z6804 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4079 u78 78) u102 102),Z7387,(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z4945 u78 78) u90 90) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,(R Z5604 u102 102),Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6906,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z555,(R Z4336 u107 107),Z7497,Z555⟩,⟨Z1368,(R Z5235 u100 100),Z1368,Z1368⟩,⟨Z2417,(R Z5739 u102 102),Z2417,Z2417⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩,⟨⟨Z728,(R Z4510 u100 100),Z7637,Z728⟩,⟨Z1579,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1579,Z1579⟩,⟨Z2651,Z6445,Z2651,Z2651⟩,⟨Z3663,Z7127,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,Z7171,(R u65 Z19 65)⟩,⟨Z779,(R Z4614 u107 107),Z7699,Z779⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5393 u90 90) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2729,Z6732,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3942 u109 109),(R Z7281 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z973 20),(R Z4831 u112 112),Z7827,(R u20 Z973 20)⟩,⟨Z1873,Z5502,Z1873,Z1873⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4200,Z7435,(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R Z4996 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R (R (R Z5655 u100 100) u102 102) u109 109),Z2198,Z2198⟩,⟨Z3328,Z6935,Z3328,Z3328⟩⟩,⟨⟨Z587,(R Z4379 u102 102),Z7533,Z587⟩,⟨Z1393,(R Z5267 u102 102),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z5810 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,(R Z7051 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,Z7202,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4647 u109 109),(R Z7732 u52 52),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z5425,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6754 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4014 u107 107),(R Z7305 u52 52),(R u7 Z304 7)⟩,⟨Z1056,(R (R Z4868 u107 107) u109 109),Z1056,Z1056⟩,⟨(R u40 Z1937 40),(R (R Z5535 u102 102) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3031 57),Z6871,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4262 u90 90),Z7454,(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5029 u78 78) u109 109) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2259,(R (R Z5687 u100 100) u112 112),Z2259,Z2259⟩,⟨Z3382,(R Z6957 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4424 u100 100),Z7582,Z618⟩,⟨(R Z1470 u30 30),Z5306,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2596,(R Z5843 u112 112),Z2596,Z2596⟩,⟨Z3591,Z7073,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7232,(R u65 Z69 65)⟩,⟨Z859,Z4720,(R Z7755 u28 28),Z859⟩,⟨(R u106 Z1746 106),(R Z5450 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2836,Z6786,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4058 u78 78) u90 90),(R Z7354 u28 28),(R u71 Z328 71)⟩,⟨(R Z1098 u30 30),Z4897,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z5583,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3105,Z6892,Z3105,Z3105⟩⟩,⟨⟨Z531,(R Z4310 u90 90),(R Z7477 u52 52),Z531⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R (R Z5723 u102 102) u107 107),Z2401,Z2401⟩,⟨Z3433,Z6991,Z3433,Z3433⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4479 u100 100) u107 107),Z7606,(R (R Z678 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5332 u90 90) u109 109),Z1558,Z1558⟩,⟨(R Z2635 u52 52),Z6211,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,Z7104,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3874,Z7258,(R u20 Z161 20)⟩,⟨Z917,Z4778,Z7784,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5479 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6812,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4091 u78 78) u109 109),Z7399,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1137 7),(R (R Z4955 u78 78) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5619 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3232 u64 64),Z6916,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z564,(R Z4342 u112 112),Z7503,Z564⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨Z2427,(R Z5745 u102 102),Z2427,Z2427⟩,⟨Z3471,Z7024,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4527 u102 102) u112 112),(R Z7649 u28 28),(R u71 Z740 71)⟩,⟨Z1586,(R (R Z5362 u90 90) u100 100),Z1586,Z1586⟩,⟨Z2657,Z6511,Z2657,Z2657⟩,⟨Z3690,(R Z7133 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7145,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4547 u102 102),Z7675,(R u71 Z749 71)⟩,⟨Z1594,(R (R Z5368 u90 90) u102 102),Z1594,Z1594⟩,⟨Z2663,Z6589,Z2663,Z2663⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3879,Z7265,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z926 20),(R Z4793 u90 90),(R Z7794 u52 52),(R u20 Z926 20)⟩,⟨(R u40 Z1819 40),(R Z5484 u109 109),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2938 57),Z6820,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4100 u78 78),Z7408,(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z4968 u78 78) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5628 u109 109),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3256,(R Z6922 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z576,Z4350,Z7513,Z576⟩,⟨Z1378,(R (R Z5250 u100 100) u109 109),Z1378,Z1378⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5791 u107 107) u109 109),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z7182,(R u65 Z25 65)⟩,⟨Z784,(R (R Z4623 u109 109) u112 112),Z7712,Z784⟩,⟨Z1640,(R (R Z5402 u90 90) u112 112),Z1640,Z1640⟩,⟨Z2741,(R Z6738 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z266,(R Z3988 u90 90),Z7291,Z266⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4840 u100 100) u107 107),Z7837,(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1895,(R Z5514 u112 112),Z1895,Z1895⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6854 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4222 u109 109),(R Z7442 u52 52),(R u65 Z428 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z5005 u78 78) u102 102) u112 112),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2209,(R (R Z5661 u100 100) u102 102),Z2209,Z2209⟩,⟨Z3351,Z6940,Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4390 u109 109),(R Z7550 u52 52),Z592⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5287 u109 109),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R (R Z5821 u109 109) u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,Z7211,(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R Z4659 u112 112),(R Z7740 u28 28),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5434 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6764,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4020 u109 109),Z7314,(R u7 Z316 7)⟩,⟨Z1073,(R (R Z4876 u109 109) u112 112),Z1073,Z1073⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5552 u107 107) u112 112),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3046 121),(R Z6881 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z506,(R (R Z4269 u90 90) u102 102),Z7464,Z506⟩,⟨(R u57 Z1239 57),(R (R Z5041 u78 78) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z5696 u100 100),Z2267,Z2267⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4442 u112 112),(R Z7590 u28 28),(R (R Z647 u78 78) u109 109)⟩,⟨Z1487,(R (R Z5316 u90 90) u102 102),Z1487,Z1487⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5852 u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3608,Z7079,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,Z7241,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z877 20),(R (R Z4739 u78 78) u100 100),(R (R Z7764 u28 28) u52 52),(R u20 Z877 20)⟩,⟨Z1770,(R (R Z5457 u102 102) u112 112),Z1770,Z1770⟩,⟨Z2863,Z6794,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z333 71),(R Z4064 u78 78),Z7364,(R u71 Z333 71)⟩,⟨Z1105,(R (R Z4930 u78 78) u112 112),Z1105,Z1105⟩,⟨(R u40 Z2035 40),(R Z5593 u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6898,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4319,(R Z7486 u52 52),(R Z545 u107 107)⟩,⟨Z1352,(R Z5214 u109 109),Z1352,Z1352⟩,⟨Z2407,(R (R Z5731 u102 102) u109 109),Z2407,Z2407⟩,⟨Z3447,(R Z6998 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4488 u100 100) u112 112),(R Z7621 u52 52),(R u7 Z714 7)⟩,⟨Z1564,(R (R Z5340 u90 90) u100 100),Z1564,Z1564⟩,⟨Z2643,(R Z6363 u28 28),Z2643,Z2643⟩,⟨Z3642,(R Z7118 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7154,(R u1 Z12 1)⟩,⟨Z765,(R (R Z4594 u107 107) u112 112),(R Z7688 u28 28),Z765⟩,⟨Z1601,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1601,Z1601⟩,⟨(R (R Z2714 u84 84) u120 120),Z6716,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,Z7272,(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z4812,(R Z7801 u52 52),Z961⟩,⟨(R u40 Z1825 40),(R Z5490 u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2942 57),Z6833,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4115 u78 78),Z7417,(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z4985 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2177 106),(R Z5636 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6926,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z580,Z4362,Z7519,Z580⟩,⟨Z1385,(R Z5257 u100 100),Z1385,Z1385⟩,⟨(R u40 Z2463 40),(R (R Z5797 u107 107) u112 112),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3515,Z7041,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,Z7191,(R u65 Z29 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4634 u109 109),Z7719,(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5411 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2761,(R Z6746 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z270,Z3994,Z7295,Z270⟩,⟨Z1032,(R Z4847 u100 100),(R Z7849 u52 52),Z1032⟩,⟨(R (R Z1921 u102 102) u109 109),(R (R Z5523 u100 100) u107 107),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4232,(R Z7446 u28 28),Z440⟩,⟨(R u56 Z1197 56),(R (R Z5010 u78 78) u102 102),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2242,(R (R Z5674 u100 100) u107 107),Z2242,Z2242⟩,⟨Z3359,Z6945,Z3359,Z3359⟩⟩,⟨⟨Z596,Z4402,Z7567,Z596⟩,⟨(R Z1445 u84 84),(R Z5294 u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2560,(R Z5828 u109 109),Z2560,Z2560⟩,⟨Z3569,Z7064,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R Z7217 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4676,(R Z7745 u28 28),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),Z6773,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4027,Z7326,(R u71 Z320 71)⟩,⟨Z1077,(R Z4884 u112 112),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5560 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R (R Z4282 u90 90) u109 109),Z7468,Z515⟩,⟨(R u57 Z1248 57),(R Z5193 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z5703 u100 100),Z2310,Z2310⟩,⟨Z3417,Z6981,Z3417,Z3417⟩⟩,⟨⟨Z654,Z4463,(R (R Z7595 u28 28) u52 52),Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5321 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2626,Z5865,Z2626,Z2626⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,Z7247,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z4745 u78 78),Z7769,Z909⟩,⟨Z1779,(R Z5462 u102 102),Z1779,Z1779⟩,⟨Z2869,Z6800,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4071 u78 78),Z7384,(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z4940 u78 78) u90 90) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5599 u102 102) u107 107),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6902,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z550,(R Z4328 u102 102),(R Z7491 u28 28),Z550⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨Z2412,(R (R Z5736 u102 102) u112 112),Z2412,Z2412⟩,⟨Z3454,Z7012,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R Z4500 u100 100),(R Z7630 u52 52),(R u7 Z722 7)⟩,⟨Z1574,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1574,Z1574⟩,⟨Z2647,(R Z6411 u28 28),Z2647,Z2647⟩,⟨Z3649,Z7122,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7162,(R u1 Z16 1)⟩,⟨Z774,(R Z4602 u107 107),(R (R Z7695 u28 28) u52 52),Z774⟩,⟨Z1605,(R (R Z5389 u90 90) u107 107),Z1605,Z1605⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6723,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3895,Z7277,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z968 u84 84),Z4821,(R Z7813 u52 52),(R Z968 u84 84)⟩,⟨Z1833,Z5495,Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z6841 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4120 u78 78),Z7423,(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2193,Z5642,Z2193,Z2193⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨Z584,Z4370,(R Z7528 u28 28),Z584⟩,⟨Z1390,(R Z5263 u102 102),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z5802 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7047,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z7198,(R u65 Z33 65)⟩,⟨(R (R Z810 u78 78) u112 112),(R Z4643 u109 109),Z7727,(R (R Z810 u78 78) u112 112)⟩,⟨(R u1 Z1663 1),(R Z5422 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6751,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3999,Z7300,(R (R Z297 u78 78) u102 102)⟩,⟨Z1049,(R Z4854 u102 102),Z1049,Z1049⟩,⟨(R u40 Z1928 40),(R Z5531 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3022 57),Z6866,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4256 u90 90),(R (R Z7451 u28 28) u52 52),(R Z462 u42 42)⟩,⟨Z1210,(R (R Z5024 u78 78) u107 107),Z1210,Z1210⟩,⟨Z2250,(R (R Z5679 u100 100) u107 107),Z2250,Z2250⟩,⟨Z3376,Z6953,Z3376,Z3376⟩⟩,⟨⟨Z605,Z4418,Z7577,Z605⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R Z2586 u52 52),(R Z5838 u112 112),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3575,Z7070,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7224,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4708,(R Z7751 u28 28),(R u65 Z853 65)⟩,⟨(R Z1734 u42 42),(R (R Z5447 u100 100) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2830 56),Z6781,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4046,Z7337,(R u71 Z325 71)⟩,⟨Z1086,Z4890,Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z5573,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6889,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z520,(R Z4296 u90 90),Z7473,Z520⟩,⟨(R u121 Z1279 121),(R (R Z5199 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2319 u46 46),(R (R Z5719 u102 102) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,Z6986,Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4472 u100 100) u102 102),Z7601,(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5328 u90 90) u100 100),Z1554,Z1554⟩,⟨Z2632,Z6029,Z2632,Z2632⟩,⟨Z3617,Z7096,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3866,(R Z7254 u28 28),(R u20 Z155 20)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4768 u90 90),Z7779,(R (R Z914 u84 84) u90 90)⟩,⟨Z1790,(R Z5475 u107 107),Z1790,Z1790⟩,⟨(R Z2875 u120 120),Z6806,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4080 u78 78) u102 102),Z7392,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1129,(R (R Z4946 u78 78) u90 90),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5607 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6909,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4338 u109 109),(R Z7499 u52 52),Z557⟩,⟨Z1369,(R Z5236 u102 102),Z1369,Z1369⟩,⟨Z2418,(R Z5741 u102 102),Z2418,Z2418⟩,⟨Z3465,(R Z7020 u52 52),Z3465,Z3465⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4523 u102 102) u109 109),Z7639,(R u71 Z733 71)⟩,⟨Z1580,(R (R Z5357 u90 90) u100 100),Z1580,Z1580⟩,⟨Z2652,(R Z6493 u28 28),Z2652,Z2652⟩,⟨Z3665,(R Z7129 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7173,(R u65 Z20 65)⟩,⟨Z780,(R Z4615 u107 107),Z7701,Z780⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5396 u90 90) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2731,Z6733,Z2731,Z2731⟩⟩,⟨⟨Z247,Z3966,Z7282,Z247⟩,⟨(R u20 Z976 20),Z4832,(R Z7828 u52 52),(R u20 Z976 20)⟩,⟨Z1876,Z5505,Z1876,Z1876⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4203,Z7436,(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R Z4997 u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R (R (R Z5656 u100 100) u102 102) u112 112),Z2200,Z2200⟩,⟨Z3333,(R Z6936 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z588,(R Z4380 u102 102),Z7543,Z588⟩,⟨Z1426,(R Z5280 u107 107),Z1426,Z1426⟩,⟨(R u121 Z2538 121),(R Z5813 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z7054,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z7203,(R u1 Z37 1)⟩,⟨(R u1 Z819 1),(R Z4648 u109 109),(R Z7735 u28 28),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z5426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2777 62),Z6758,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4015 u107 107),Z7307,(R u7 Z305 7)⟩,⟨Z1058,(R (R Z4869 u107 107) u112 112),Z1058,Z1058⟩,⟨Z1977,(R Z5536 u102 102),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z6872 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4263 u90 90),Z7455,Z493⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5035 u78 78) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2260,(R (R Z5688 u100 100) u112 112),Z2260,Z2260⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4427 u102 102),Z7584,Z620⟩,⟨(R Z1471 u30 30),Z5309,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2602,(R Z5845 u112 112),Z2602,Z2602⟩,⟨Z3593,Z7074,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,Z7237,(R u65 Z70 65)⟩,⟨Z864,Z4730,(R Z7756 u28 28),Z864⟩,⟨(R u106 Z1758 106),(R Z5452 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2838,Z6787,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4059 u78 78) u90 90),(R Z7355 u28 28),(R u71 Z329 71)⟩,⟨(R Z1100 u30 30),(R (R Z4921 u78 78) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z5587 u100 100) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3106,Z6893,Z3106,Z3106⟩⟩,⟨⟨Z540,Z4314,Z7478,Z540⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5207 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,(R (R Z5724 u102 102) u107 107),Z2402,Z2402⟩,⟨Z3441,(R Z6993 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R Z4480 u100 100) u107 107),Z7612,Z705⟩,⟨Z1559,(R Z5334 u90 90),Z1559,Z1559⟩,⟨(R Z2637 u52 52),Z6245,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3632,(R Z7105 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,Z3875,Z7259,Z163⟩,⟨(R u20 Z919 20),(R (R Z4787 u90 90) u100 100),(R Z7785 u52 52),(R u20 Z919 20)⟩,⟨(R Z1814 u100 100),(R Z5480 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6814,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4092 u78 78) u109 109),Z7400,(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z4960 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5620 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3233 u64 64),Z6918,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4343 u112 112),Z7506,(R Z569 u28 28)⟩,⟨Z1374,Z5245,Z1374,Z1374⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z5746 u102 102),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3472,Z7026,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4532 u102 102),(R (R Z7650 u28 28) u52 52),(R u71 Z742 71)⟩,⟨Z1588,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1588,Z1588⟩,⟨Z2658,Z6517,Z2658,Z2658⟩,⟨Z3691,(R Z7134 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39685 ok39685)
