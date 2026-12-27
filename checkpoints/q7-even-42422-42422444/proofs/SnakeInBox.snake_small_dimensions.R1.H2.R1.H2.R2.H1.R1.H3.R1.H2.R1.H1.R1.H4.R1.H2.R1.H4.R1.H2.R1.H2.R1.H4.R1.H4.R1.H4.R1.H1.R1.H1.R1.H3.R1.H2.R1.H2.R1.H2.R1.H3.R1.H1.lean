import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s41164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 7453178242589612261398) (lf 57349)) (node (lf 12013838499) (lf 954857684640038923) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548590) (lf 1008911876090232860) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101305051) (lf 9150611993433217990732) (lf 15101305051) (lf 15101305051))) (node (node (lf 1187977) (lf 3244331) (lf 936849888703545382) (lf 1187977)) (node (lf 1044936280432230564) (lf 1008911876090232843) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 954857686519414828) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779))) (node (node (lf 14026940557) (lf 3490139) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 16643981340) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5167947789) (lf 981883682330198068) (lf 5167947789) (lf 5167947789)) (node (lf 16712016101) (lf 1103509463195516966) (lf 16712016101) (lf 16712016101))) (node (node (lf 837756402512576650) (lf 12482723851) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 918836586081779770) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335429) (lf 3293449) (lf 6272640667264605274138) (lf 1335429)) (node (lf 15369281699) (lf 864790088797028363) (lf 15369281699) (lf 15369281699)) (node (lf 106115691323553) (lf 1144034160575987740) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 1026937270790029396) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 95117487743109) (lf 3522871) (lf 1044942878038360132) (lf 95117487743109)) (node (lf 1417261) (lf 981901273039798283) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1035922479812231212) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425509) (lf 1103509461182251016) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 7896044233139708969014) (lf 6376005711) (lf 6376005711)) (node (lf 827469) (lf 134706147819630) (lf 827469) (lf 827469))) (node (node (lf 4228128799) (lf 15301927012) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 15033303136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104422856248672326) (lf 9371972912422530613306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 8191246166121964421146) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 918834384642424843) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033746499) (lf 8264952087519248678956) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 9371972927815693402198) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1117012562409111563) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027366537) (lf 7822257255745224917044) (lf 14027366537) (lf 14027366537)) (node (lf 128108608643271) (lf 1103486372243030036) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283269) (lf 3375481) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995733) (lf 136351656640566) (lf 103915996995733) (lf 103915996995733)) (node (lf 16040714439) (lf 8265096208204882935862) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 8190984947447971807240) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966579351) (lf 94560953008139) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 1026915279751708700) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 9371900858127027437632) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016057) (lf 909828289194442764) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 3178785) (lf 8560145022098342395936) (lf 1105927)) (node (lf 11879637129) (lf 918836583665713163) (lf 11879637129) (lf 11879637129)) (node (lf 11953940565910645915652) (lf 7822257251347178405932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025212065) (lf 9372063002007264231514) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 136348502524016) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221763) (lf 7896125296833490157620) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 1103473179177041956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 118209782210711) (lf 1105931) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 139650862661696) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206673) (lf 9150611981338590085174) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 123708011454609) (lf 125353386082332) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405495) (lf 864791188308672540) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275530) (lf 1035933474928508992) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 141304358887647) (lf 828759098391920660) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 548869) (lf 3195139) (lf 828753600967917590) (lf 548869)) (node (lf 15235080355) (lf 1008900880973791243) (lf 15235080355) (lf 15235080355)) (node (lf 9371806279240076607646) (lf 1144019866924613660) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037))) (node (node (lf 352267) (lf 3244337) (lf 828759099868315690) (lf 352267)) (node (lf 1044936280432214152) (lf 1144019866924613643) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687883331) (lf 8486466138791496826924) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892579) (lf 1103464381204840456) (lf 1892579) (lf 1892579))) (node (node (lf 11879587985) (lf 3277151) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 102266124582956) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 9150593965840568942644) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040878283) (lf 1103496269324222506) (lf 16040878283) (lf 16040878283))) (node (node (lf 8043618172539877081226) (lf 13691314252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184567) (lf 126458199326806) (lf 136902151184567) (lf 136902151184567)) (node (lf 1744981) (lf 954865383100809274) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 3244301) (lf 8191102050933888303130) (lf 1597575)) (node (lf 15369347237) (lf 963869282075574283) (lf 15369347237) (lf 15369347237)) (node (lf 106115288670369) (lf 1117015860944044060) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 9150621005030519259220) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 774698310208405636) (lf 3506491) (lf 999910180299456586) (lf 774698310208405636)) (node (lf 26941055082509) (lf 1117009263874179083) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382981) (lf 9372062976718496792620) (lf 14027382981) (lf 14027382981)) (node (lf 9003056068993060733092) (lf 1103475376589717516) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (node (lf 7449731147) (lf 9150422830154240180278) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574823) (lf 1103496271203270726) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6375596059) (lf 15435874315) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 15301738596) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430134423) (lf 1144016568390123578) (lf 14430134423) (lf 14430134423)) (node (lf 17114783959) (lf 8559982881516640485388) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 7010501426313609642016) (lf 2483200005)) (node (lf 12282290339) (lf 963870381587218443) (lf 12282290339) (lf 12282290339)) (node (lf 14161584323) (lf 9150395803058917769260) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 9372062999808240975958) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187975) (lf 3342661) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1144037459110920203) (lf 1433647) (lf 1433647)) (node (lf 1908945) (lf 8486340042399976734772) (lf 1908945) (lf 1908945)) (node (lf 135805324288199) (lf 1103509461987557396) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 954862087049461892) (lf 3473785) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 123157785346106) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 9371900852629469298742) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 8191029983444245594120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 35736342749213) (lf 102258473926667) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 837768490630152220) (lf 1564735) (lf 1564735)) (node (lf 16711868629) (lf 9371909865326282195008) (lf 16711868629) (lf 16711868629)) (node (lf 2105533) (lf 8191210129628363997196) (lf 2105533) (lf 2105533)))) (node (node (node (lf 581639) (lf 3326241) (lf 8560054952304818077732) (lf 581639)) (node (lf 15637733513) (lf 1026922976333217803) (lf 15637733513) (lf 15637733513)) (node (lf 15369543875) (lf 9371783753541599313964) (lf 15369543875) (lf 15369543875)) (node (lf 123710025113761) (lf 1035951067114553440) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 3342673) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 12080021532) (lf 12819226795) (lf 12819226795)) (node (lf 14698537163) (lf 918833287546896436) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 1103489671851704356) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 963870386419851398) (lf 117656804573195) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 1116992771199991862) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 891813890416492552) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1008911880453079184) (lf 7516422155) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372719) (lf 100063074762780) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765570287405265141786) (lf 9372062987713613070400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310257855) (lf 909828289731313684) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 999900282413105174) (lf 548875)) (node (lf 1351717) (lf 94565516541963) (lf 1351717) (lf 1351717)) (node (lf 175926223028256) (lf 1144026463994478620) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3375413) (lf 999900284157935664) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1026932874287022156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12027736550504384708614) (lf 9371927868729675431980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859747) (lf 1103478674856214536) (lf 1859747) (lf 1859747))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990906280989769924) (lf 9150611980239078457396) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15973761226) (lf 1103503966308384816) (lf 15973761226) (lf 15973761226))) (node (node (lf 18143888187405) (lf 14362402902) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 123159932829786) (lf 16711622837) (lf 16711622837)) (node (lf 186922681532436) (lf 8412697184591615311930) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3211535) (lf 8560054946807259938842) (lf 1335443)) (node (lf 99517413499013) (lf 98963563118603) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545760) (lf 1117018059967332380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195679) (lf 8486484176279750525014) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918828891447050372) (lf 3277119) (lf 1044957171689521246) (lf 918828891447050372)) (node (lf 97318390292645) (lf 1026938369496236043) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712327) (lf 8043600170231632674868) (lf 1712327) (lf 1712327)) (node (lf 61029942616135) (lf 1103509461450686476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 8412580088802280210486) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 1103496271471706186) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805829787) (lf 917515) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577650887) (lf 918839884616663104) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 6272631652368769122316) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3244315) (lf 8560036935707285307424) (lf 10000343173)) (node (lf 15503646887) (lf 1026920777309929483) (lf 15503646887) (lf 15503646887)) (node (lf 15235342531) (lf 7822239236948668891180) (lf 15235342531) (lf 15235342531)) (node (lf 9371950412022486253726) (lf 9150593986731289870426) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1302667) (lf 3260743) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 125351842578443) (lf 7449485359) (lf 7449485359)) (node (lf 1044949476048404616) (lf 7527136372163099492404) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 127008828350631) (lf 1103509462121775126) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 139650460008506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078771728) (lf 963870383332311094) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584210993) (lf 7453178234893030866952) (lf 7584210993) (lf 7584210993))) (node (node (lf 53328528777233) (lf 116557292929052) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356211759) (lf 981883680853491740) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843413) (lf 9150566950839874437184) (lf 1843413) (lf 1843413)) (node (lf 140753864720572) (lf 828747003763834900) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1630343) (lf 3162407) (lf 8191237164420267802660) (lf 1630343)) (node (lf 12416491657) (lf 102262098051083) (lf 12416491657) (lf 12416491657)) (node (lf 14295867589) (lf 9371810775139363586092) (lf 14295867589) (lf 14295867589)) (node (lf 17248821457) (lf 1035953266137808996) (lf 17248821457) (lf 17248821457))) (node (node (lf 3288473609) (lf 3490133) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 13690830876) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 954862084565925940) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551800420) (lf 1103512761596231716) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 50031738724379) (lf 1138716) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151171) (lf 7896071256936496496698) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8191210127429340741640) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 139647037456412) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117023) (lf 954865381221548060) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245066907) (lf 9371900864724097204300) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708849987774) (lf 1071957876316946452) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 828750302701420570) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 819754091852234763) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691421873) (lf 116555749425180) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690001951) (lf 8412724220483030745172) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 80999653353768227677749252) (lf 3522869) (lf 936853188446388286) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 1117004866834595916) (lf 12550774955) (lf 12550774955)) (node (lf 14430036163) (lf 8486529189186280128556) (lf 14430036163) (lf 14430036163)) (node (lf 7047258149) (lf 1103490769484300296) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422740499) (lf 3539297) (lf 3422740499) (lf 3422740499)) (node (lf 3557187619) (lf 136350985551916) (lf 3557187619) (lf 3557187619)) (node (lf 990906280989720716) (lf 1116991671688364084) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 130857051963562) (lf 134703463465030) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1279039888305586188) (lf 14630871130) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295802005) (lf 1008908578629353530) (lf 14295802005) (lf 14295802005)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3326223) (lf 855785094605422618) (lf 1089541)) (node (lf 1368103) (lf 837769595309211702) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 136347495825436) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 1008923971792142422) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 253963) (lf 3408193) (lf 8560181067388035842110) (lf 253963)) (node (lf 95119232770189) (lf 1144031961552699403) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630345) (lf 819754095744565300) (lf 1630345) (lf 1630345)) (node (lf 56631493189671) (lf 1103473178103300116) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 116560447045686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13893198023) (lf 7822338321638029361206) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 1103512764549021776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671579287) (lf 17046757502) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 139654620758136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211661586583) (lf 8265096213702441074752) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161192) (lf 828755799320117260) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 999900283084193824) (lf 11074183301)) (node (lf 12416508069) (lf 100063074762763) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 193520556818464) (lf 9371972930014716657754) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 1144039658738401380) (lf 4228243495) (lf 4228243495)) (node (lf 12175256455500821782538) (lf 8486367063997741006900) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805189808295) (lf 134702523744288) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10256777044238822162438) (lf 3408255) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 125357211287616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206735) (lf 8412724203990356328502) (lf 15101206735) (lf 15101206735)) (node (lf 7584161873) (lf 7010483398720960593928) (lf 7584161873) (lf 7584161873))) (node (node (lf 10625756950164884652048) (lf 119855827861532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96111964126363120197550110) (lf 98963563118620) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354475983060) (lf 8486529200181396406336) (lf 136354475983060) (lf 136354475983060)) (node (lf 1720444884563640382) (lf 828752501322055700) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1188959098322862084) (lf 3309863) (lf 855785095410728998) (lf 1188959098322862084)) (node (lf 15637881009) (lf 954868679756480523) (lf 15637881009) (lf 15637881009)) (node (lf 14295801989) (lf 918828889500385324) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005126304) (lf 1144039658134306916) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 15033171996) (lf 35737416605713) (lf 35737416605713)) (node (lf 5167996941) (lf 8412679166894570913844) (lf 5167996941) (lf 5167996941)) (node (lf 15638257893) (lf 1103490771497566246) (lf 15638257893) (lf 15638257893))) (node (node (lf 102815008776339) (lf 12080701492) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925158) (lf 125358553464916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916739) (lf 9150449853951027707962) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 3422871587) (lf 819749693805658123) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866527) (lf 1144016568389681180) (lf 140200551866527) (lf 140200551866527)) (node (lf 999920078253867162) (lf 8412697194487219961932) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067233) (lf 6125012669280108625942) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 90117) (lf 1157564758855778496) (lf 8781343815899115896854) (lf 90117)) (node (lf 15235063971) (lf 963864887317676076) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548574) (lf 1026926274868150300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832853205) (lf 9371972922318135263308) (lf 14832853205) (lf 14832853205))) (node (node (lf 1138699) (lf 3309867) (lf 999900283486847014) (lf 1138699)) (node (lf 1044931881714614408) (lf 1008911878976176192) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377182341) (lf 8043744281021662281772) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 1144050653250650224) (lf 1876195) (lf 1876195))) (node (node (lf 10805715081) (lf 3539291) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 17046683676) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912724082885) (lf 9150566944242804670516) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016101) (lf 1103512761730449446) (lf 16712016101) (lf 16712016101))) (node (node (lf 981871590588432522) (lf 12483387450) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288719541) (lf 119861129461846) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569923) (lf 9150503897146556252218) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597573) (lf 3326217) (lf 828753601236353050) (lf 1597573)) (node (lf 125905692565667) (lf 918833285130780683) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 1026943867054456860) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364451407) (lf 9150611997831264501844) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112709673787525) (lf 3359035) (lf 999907981276201030) (lf 112709673787525)) (node (lf 26941055131685) (lf 1026937269984591883) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023044291) (lf 9150620983040286703660) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 1103512759717183496) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161191059) (lf 3228009) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 8412553067204515938358) (lf 7449747535) (lf 7449747535)) (node (lf 827437) (lf 1103496270666399806) (lf 827437) (lf 827437))) (node (node (lf 6375612447) (lf 15301640203) (lf 6375612447) (lf 6375612447)) (node (lf 11584834533905444192282) (lf 136354475212896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12618104422856248672278) (lf 1035930176393625658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 7010456379322219577356) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 8781541976481743814682) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 954863185621057590) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6644392003) (lf 8412526040109193527340) (lf 6644392003) (lf 6644392003)) (node (lf 140202699579599) (lf 1035945569556414550) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 1144034160575987723) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1908933) (lf 8043618184630142189620) (lf 1908933) (lf 1908933)) (node (lf 128108608643239) (lf 1103490770289606676) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 98966046916740) (lf 3408249) (lf 98966046916740) (lf 98966046916740)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845519) (lf 8412670160794827784246) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 828743704423596040) (lf 17114718415) (lf 17114718415))) (node (node (lf 14966841503) (lf 98959536390155) (lf 14966841503) (lf 14966841503)) (node (lf 12953559213) (lf 94565516541980) (lf 12953559213) (lf 12953559213)) (node (lf 9076798001593970114710) (lf 8043744292016778559552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 936849886958714892) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 73735) (lf 3211553) (lf 828753601907441700) (lf 73735)) (node (lf 15637815463) (lf 954865381221548043) (lf 15637815463) (lf 15637815463)) (node (lf 11953940565911115702276) (lf 8412553061706957799468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321425) (lf 8486529217773582450784) (lf 15101321425) (lf 15101321425))) (node (node (lf 7600842271574581133446) (lf 3244369) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 136347495825419) (lf 12819243183) (lf 12819243183)) (node (lf 13758980291) (lf 8043699249423435006004) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266164902) (lf 1103475378200330276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 819742003734659206) (lf 9059926027) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 9371972910223507357750) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899))) (node (node (lf 105563922088080) (lf 125351036682251) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691405487) (lf 1008906378532012060) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275482) (lf 9371981922920320254016) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 141304358887615) (lf 855785094202769428) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286727) (lf 3227907) (lf 8560054944608236683286) (lf 286727)) (node (lf 12013887651) (lf 1026915279751708683) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 954875276826345500) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1117004865827897420) (lf 14832804045) (lf 14832804045))) (node (node (lf 614411) (lf 3260721) (lf 8560081977201117233194) (lf 614411)) (node (lf 1400875) (lf 954875280248963148) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 963864885774172204) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 1103472077786349576) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 9371954894725486215220) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040878251) (lf 1103509463463952426) (lf 16040878251) (lf 16040878251))) (node (node (lf 18143888236565) (lf 13690830859) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 14362214486) (lf 16711622839) (lf 16711622839)) (node (lf 186922681647172) (lf 9371900854828492554298) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3260685) (lf 6494019610548032061466) (lf 1204363)) (node (lf 12148056197) (lf 981883680853491723) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 1144037459110920220) (lf 141300197630113) (lf 141300197630113)) (node (lf 105785658223678075989245982) (lf 1117009263874408532) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 918813498284261508) (lf 3522875) (lf 999913478834339920) (lf 918813498284261508)) (node (lf 3288703013) (lf 1117009265149542484) (lf 3288703013) (lf 3288703013)) (node (lf 1630405) (lf 6863008549512073887796) (lf 1630405) (lf 1630405)) (node (lf 1099004218327990436) (lf 1103478675124649996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 6375989319) (lf 7822284278442500816950) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 1103503967784779846) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4228112407) (lf 15436177510) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038151) (lf 9372062984415078187066) (lf 14967038151) (lf 14967038151)) (node (lf 17114783927) (lf 8781343810401557757964) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 8560027928508030550048) (lf 4630683653)) (node (lf 15503515811) (lf 981884783385329718) (lf 15503515811) (lf 15503515811)) (node (lf 15235326147) (lf 6863008545114027376684) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161194654) (lf 8412724223781565628506) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1035953267681312868) (lf 3288719403) (lf 3288719403)) (node (lf 1712265) (lf 837768494254080052) (lf 1712265) (lf 1712265)) (node (lf 128108608413863) (lf 1103473178237517846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 954862087049461892) (lf 3506553) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 125356808634426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 8043744286519220420662) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712428351662) (lf 6272586614173472079880) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 53328528793629) (lf 105557411463179) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356244535) (lf 864790088797028380) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843415) (lf 8265123235300205346880) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 8560145011103226118156) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1122439) (lf 3195173) (lf 8560081973902582349860) (lf 1122439)) (node (lf 12416589989) (lf 1035930177937129530) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289283) (lf 7527136367765052981292) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305041) (lf 1117015860944175200) (lf 15101305041) (lf 15101305041))) (node (node (lf 3288473613) (lf 3375445) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 12214255644) (lf 16040452267) (lf 16040452267)) (node (lf 14698504387) (lf 9150503893848021368884) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 1103490771363348516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7896026205551422750854) (lf 119855827861515) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 126457528238156) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933443) (lf 1144014369366868022) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 936849886690279432) (lf 2023669) (lf 2023669))) (node (node (lf 1008911880453079184) (lf 9329049628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372703) (lf 1144014369366392860) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 8265096220299510841420) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203773386943) (lf 936849887495585812) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 1044936278686892054) (lf 286739)) (node (lf 55528894275619) (lf 1116987274648551468) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047604256) (lf 981901273039798300) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701915) (lf 8412697198885266473044) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1663115) (lf 3391797) (lf 1044936280431722544) (lf 1663115)) (node (lf 102816082665643) (lf 1026932871938015243) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027736550504854511622) (lf 8412724198492798189612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 134702523547656) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 9371972909123995729972) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15973761194) (lf 1103509463866605616) (lf 15973761194) (lf 15973761194))) (node (node (lf 1279039888305635348) (lf 14362001419) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711688377) (lf 125358956118106) (lf 16711688377) (lf 16711688377)) (node (lf 14295916693) (lf 981886980865081402) (lf 14295916693) (lf 14295916693)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3244303) (lf 828759098794573850) (lf 1597587)) (node (lf 125906229502117) (lf 1116991671687872523) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 1144039658134208540) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202833862871) (lf 981902374027870294) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 253969) (lf 3309887) (lf 1071978769453793374) (lf 253969)) (node (lf 103915728511147) (lf 1035945571099918422) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077639) (lf 8264961099116549947444) (lf 15638077639) (lf 15638077639)) (node (lf 61029942616103) (lf 1103464382010146836) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 102266795671606) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448519) (lf 8486367065097252634678) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 1103503968053215306) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805829783) (lf 1138800) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 139653412798566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430036119) (lf 9150503900445091135552) (lf 14430036119) (lf 14430036119)) (node (lf 9372063017957162926262) (lf 8560027917512914272268) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 855785095008075808) (lf 10000375941)) (node (lf 127005875298467) (lf 1035927978913873974) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 8412535047308448284716) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 8486529214475047567450) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3293511) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 125353654616164) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 7822284277342989189172) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 134702523695130) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755344) (lf 9150548930943806783542) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913489) (lf 8781343808202534502408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 53330676293661) (lf 117656804573212) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956087) (lf 1008905279020367900) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950549) (lf 8412724209487914467392) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 7010456383720266088468) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3211559) (lf 828755801064947750) (lf 1122313)) (node (lf 15637880997) (lf 1116994970222805003) (lf 15637880997) (lf 15637880997)) (node (lf 15369609413) (lf 7822338316140471222316) (lf 15369609413) (lf 15369609413)) (node (lf 15101206689) (lf 9150621013826612281444) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957257) (lf 3539285) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 14227767324) (lf 1450033) (lf 1450033)) (node (lf 5436448843) (lf 9150539922645040398388) (lf 5436448843) (lf 5436448843)) (node (lf 1621361844068098150) (lf 1103475378334548006) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 85231410240267290920763402) (lf 11543830572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 117661971955796) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839151123) (lf 8412580091001303466042) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 8560145008904202862600) (lf 2023651) (lf 2023651))) (node (node (lf 2885984291) (lf 139647305891868) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309487) (lf 1008908577555300380) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 8265105227498765598796) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708313116862) (lf 7453367392674450538516) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 7010483408616565243930) (lf 1106053)) (node (lf 10773348923200854310916) (lf 837768495797583924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421857) (lf 1026938369496236060) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701903) (lf 1008922872280514644) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 999903583229689918) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1117004865827602443) (lf 12550791339) (lf 12550791339)) (node (lf 15503777987) (lf 1026915280557473836) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 1103492968507588616) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1144013269855240244) (lf 1695823) (lf 1695823)) (node (lf 925797) (lf 134703731900490) (lf 925797) (lf 925797))) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629418) (lf 139652607492186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002017000365523092) (lf 8486529196882861523002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3178773) (lf 999900282681540634) (lf 872488965)) (node (lf 56628540203047) (lf 837769590141796363) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 139646433361948) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 9150593984532266614870) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 385035) (lf 3440961) (lf 8560226103384309628990) (lf 385035)) (node (lf 97318390243469) (lf 1008926169741606923) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637995657) (lf 9371765743541136310324) (lf 15637995657) (lf 15637995657)) (node (lf 61029808136231) (lf 1103475377126588436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182836931262867980292) (lf 3424627) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 123157516910646) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966972619) (lf 8412634131997808754742) (lf 14966972619) (lf 14966972619)) (node (lf 13503584176538181550126) (lf 1103509466953613406) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12819095707) (lf 17046683659) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 810742494416699420) (lf 12953559227) (lf 12953559227)) (node (lf 135804653068487) (lf 8412670166292385923136) (lf 135804653068487) (lf 135804653068487)) (node (lf 25233924214) (lf 8560054939110678544396) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 1044936279357980704) (lf 13221666949)) (node (lf 11208532105) (lf 1116992771199516683) (lf 11208532105) (lf 11208532105)) (node (lf 55531042086981) (lf 9371765739143089799212) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1035947768579670106) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695879) (lf 3244363) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 1144039658134208523) (lf 7449468967) (lf 7449468967)) (node (lf 12175256455500754599946) (lf 864790092018352180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394310) (lf 1103489671583268896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10256777044239291965446) (lf 3441023) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512780695877238806) (lf 126456722931776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206733) (lf 1008906379606097974) (lf 15101206733) (lf 15101206733)) (node (lf 7584161841) (lf 7305631303900850290696) (lf 7584161841) (lf 7584161841))) (node (node (lf 87046201075363972919820304) (lf 119852807454731) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96114251527134608856825886) (lf 1116991671687872540) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1794139) (lf 1026926275673751616) (lf 1794139) (lf 1794139)) (node (lf 1720444884563509310) (lf 828753600833699860) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 145136138895364) (lf 3326247) (lf 882806693175001126) (lf 145136138895364)) (node (lf 15637815433) (lf 963875879145439243) (lf 15637815433) (lf 15637815433)) (node (lf 15369543813) (lf 9150503889449974857772) (lf 15369543813) (lf 15369543813)) (node (lf 1859683) (lf 9372063007504822370404) (lf 1859683) (lf 1859683))) (node (node (lf 9731940489) (lf 3359067) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 15301640220) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436448837) (lf 8486466143189543338036) (lf 5436448837) (lf 5436448837)) (node (lf 16712016103) (lf 1103492970520854566) (lf 16712016103) (lf 16712016103))) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925142) (lf 126458065109076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 7822338323837052616762) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 6644097059) (lf 837764092583575563) (lf 6644097059) (lf 6644097059)) (node (lf 140200551833775) (lf 918839882200645660) (lf 140200551833775) (lf 140200551833775)) (node (lf 999920078253801626) (lf 9150593979034708475980) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067201) (lf 6272586621870053474326) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 828750302432985110) (lf 155653)) (node (lf 11476983971) (lf 963864884028997643) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751483038) (lf 1035933474257109020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832853197) (lf 1035940071998275660) (lf 14832853197) (lf 14832853197))) (node (node (lf 106507) (lf 3178801) (lf 1044936279760633894) (lf 106507)) (node (lf 1044936279761125512) (lf 1026926274868150283) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172895966150788) (lf 8265105209906579554348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1103458883646619656) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456905) (lf 3162463) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301387) (lf 8412724202890844700724) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908965) (lf 1103478677137915946) (lf 1908965) (lf 1908965))) (node (node (lf 981886983952621706) (lf 12886007872) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416639157) (lf 123159664394326) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 8265096210403906191418) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1204359) (lf 3178765) (lf 7231871359099246788634) (lf 1204359)) (node (lf 12148121765) (lf 954862086109429812) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744801) (lf 1035951066443415580) (lf 141300197744801) (lf 141300197744801)) (node (lf 105784551419033653416149022) (lf 9371972926716181774420) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552868493) (lf 3391803) (lf 1044943977549987910) (lf 112711552868493)) (node (lf 26941055131661) (lf 116557293158484) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023109831) (lf 1116987273641852972) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099005867797004484) (lf 1103463281961631756) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 119858847760436) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 8486340043499488362550) (lf 5302214727) (lf 5302214727)) (node (lf 630829) (lf 1103509464806129726) (lf 630829) (lf 630829))) (node (node (lf 2080595991) (lf 15301959780) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 139653010145376) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038163) (lf 9371981919621785370682) (lf 14967038163) (lf 14967038163)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 3227927) (lf 8781587012478017601562) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 954863182198259723) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277955) (lf 8486313016404165951532) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 1117010363386036310) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 81605370723245044590002182) (lf 3195205) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 1026943867054456843) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1613961) (lf 8264979113515059462196) (lf 1613961) (lf 1613961)) (node (lf 131407277777095) (lf 1103496267847827476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 116558232961156) (lf 3424633) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916265447573) (lf 105565599039546) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125297862) (lf 8486457137089800208438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 5903633718300100444168) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191210140627843104918) (lf 100064618266652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 1144008871808172060) (lf 12685058221) (lf 12685058221)) (node (lf 15101255893) (lf 8412679173491640680512) (lf 15101255893) (lf 15101255893)) (node (lf 2105589) (lf 999900281742016524) (lf 2105589) (lf 2105589)))) (node (node (node (lf 188423) (lf 3244321) (lf 828755800930730020) (lf 188423)) (node (lf 12416508041) (lf 963872580610506763) (lf 12416508041) (lf 12416508041)) (node (lf 13758931139) (lf 837764096207568940) (lf 13758931139) (lf 13758931139)) (node (lf 17248821471) (lf 1026943867859796064) (lf 17248821471) (lf 17248821471))) (node (node (lf 1187857) (lf 3260753) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 139646433361931) (lf 16040468655) (lf 16040468655)) (node (lf 14698520779) (lf 8265060178308352278580) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 1103478676735262756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963857191810515078) (lf 102263641554955) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 1035927977370370102) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 8560054936911655288840) (lf 811059) (lf 811059))) (node (node (lf 123156108132496) (lf 125353654517788) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691405471) (lf 1026920777309929500) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224209946) (lf 1116998268758130752) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204310388959) (lf 882806691967041556) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 7674638250666331865110) (lf 155659)) (node (lf 15235113123) (lf 94565516541959) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 1008918473160097820) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008927827197329612) (lf 1144026463994773580) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 1155211) (lf 3309873) (lf 999900283755282474) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 954875276826345483) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027664488512300269574) (lf 8265123224305089069100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 1103473177297993736) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027202705) (lf 3342687) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 116559775957036) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301325) (lf 8486529193584326639668) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040681643) (lf 134702523875376) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143888236557) (lf 14228185172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 186922681647124) (lf 963872582355566650) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3326221) (lf 828755800259641370) (lf 1335435)) (node (lf 15369412773) (lf 1026919677798285323) (lf 15369412773) (lf 15369412773)) (node (lf 7121298999747529801888) (lf 1035953265466703900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025195735) (lf 1144030862041284692) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7527046280383705464964) (lf 3162431) (lf 1044949475108126800) (lf 7527046280383705464964)) (node (lf 3288702989) (lf 1144030862041055243) (lf 3288702989) (lf 3288702989)) (node (lf 15637995717) (lf 7084369478396991160372) (lf 15637995717) (lf 15637995717)) (node (lf 1099005867796758692) (lf 134702523580428) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14161240211) (lf 3260783) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 12080513076) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 7896071254737473241142) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 1103509465343000646) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6375596055) (lf 917511) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577716439) (lf 7822338327135587500096) (lf 16577716439) (lf 16577716439)) (node (lf 16577781975) (lf 828750301761896460) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 828753601639006240) (lf 4630814725)) (node (lf 12282355879) (lf 981884780365135883) (lf 12282355879) (lf 12282355879)) (node (lf 13624729795) (lf 7084369473998944649260) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 8486511200076538052698) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 125351842578439) (lf 3288719399) (lf 3288719399)) (node (lf 15638077577) (lf 9150422829054728552500) (lf 15638077577) (lf 15638077577)) (node (lf 131407143526599) (lf 134702523662358) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 116560313360516) (lf 3539321) (lf 116560313360516) (lf 116560313360516)) (node (lf 9002839869819446395028) (lf 12483166266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502292496) (lf 8412679167994082541622) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584211049) (lf 828747002958528520) (lf 7584211049) (lf 7584211049))) (node (node (lf 53330676293663) (lf 112159246352412) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244527) (lf 918833285130780700) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950551) (lf 8412697187890150195264) (lf 16711950551) (lf 16711950551)) (node (lf 2007229) (lf 8191264172823892541452) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1237127) (lf 3227941) (lf 999900283352629284) (lf 1237127)) (node (lf 11879620745) (lf 102262098051079) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311491) (lf 8412580083304722071596) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 1144037459111051360) (lf 15101304993) (lf 15101304993))) (node (node (lf 5435957261) (lf 3391829) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 12482723868) (lf 12819226791) (lf 12819226791)) (node (lf 8043708269824413548682) (lf 9371864822732938641460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 1103496268921569316) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269787) (lf 1105948) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 13691125836) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933395) (lf 9372062982216054931510) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 999900281473581064) (lf 2007267) (lf 2007267))) (node (node (lf 123158188531856) (lf 136347495137291) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200686117047) (lf 864793387331960860) (lf 140200686117047) (lf 140200686117047)) (node (lf 121510733373595) (lf 954875278705459276) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118878) (lf 999900282278887444) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8560145016600784257046) (lf 548883)) (node (lf 55528894341157) (lf 1116987273641295883) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926222913568) (lf 1008922871206674460) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001999) (lf 981901274516242516) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155085) (lf 3424565) (lf 7674737344151785357360) (lf 1155085)) (node (lf 11745468587) (lf 1026932874555457612) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 1008900882047959084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806341) (lf 1103486371437723656) (lf 6778806341) (lf 6778806341))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 125355869110316) (lf 3691421747) (lf 3691421747)) (node (lf 990906280989769868) (lf 1035926877858742324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15973564586) (lf 134702926594110) (lf 15973564586) (lf 15973564586))) (node (node (lf 1279039888305635340) (lf 14630838362) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1116998273120780468) (lf 126458467762266) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832804037) (lf 9150566947541339553850) (lf 14832804037) (lf 14832804037)) (node (lf 8523800663) (lf 8559955859918876213260) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3260687) (lf 7305703371390492999706) (lf 1597603)) (node (lf 125905692565637) (lf 1116991672963498036) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933327044768) (lf 126451354222620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202833862863) (lf 9150566962934502342742) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 385041) (lf 3350935) (lf 1071984267011932264) (lf 385041)) (node (lf 97318390292621) (lf 117655261069323) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382921) (lf 8412535051706494795828) (lf 14027382921) (lf 14027382921)) (node (lf 57731273252903) (lf 1103469879568367636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 105565330604086) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966989007) (lf 864791191529979958) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143398363182) (lf 1103509465611436106) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 16643981424) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577650839) (lf 7896161332227578953792) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3326235) (lf 891813892027105312) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 100063074762759) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235375299) (lf 8486322023603420708908) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1026940569324912730) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 3342663) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1117018060974129252) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 8043645206227906461748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 1103472079396962336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256632915856606773254) (lf 3359103) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448525) (lf 9371909859828724056118) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 6125039683181291503624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 53330676293649) (lf 117653515763723) (lf 53330676293649) (lf 53330676293649)) (node (lf 34638576148527) (lf 1026919677798285340) (lf 34638576148527) (lf 34638576148527)) (node (lf 2040021) (lf 8486511185782886891584) (lf 2040021) (lf 2040021)) (node (lf 69826438225983) (lf 828750302298767380) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1188959098322862084) (lf 3227943) (lf 8560054953404329705510) (lf 1188959098322862084)) (node (lf 15637717129) (lf 1144016568389681163) (lf 15637717129) (lf 15637717129)) (node (lf 13758931077) (lf 8412634126500250615852) (lf 13758931077) (lf 13758931077)) (node (lf 17248821409) (lf 9371981942711529554020) (lf 17248821409) (lf 17248821409))) (node (node (lf 3288604689) (lf 3359063) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 14362001436) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921869) (lf 9371900851529957670964) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 134702523793446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 85232590831888008332066826) (lf 11543085067) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 119860995244116) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430150867) (lf 8486367067296275890234) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8191246156226359771144) (lf 2023635) (lf 2023635))) (node (node (lf 6644080675) (lf 810742494416699403) (lf 6644080675) (lf 6644080675)) (node (lf 140200551866551) (lf 1026922976333217820) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410684874907) (lf 8412679180088710447180) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 7674728321559367811092) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 7305631313796454940698) (lf 1138821)) (node (lf 11611185315) (lf 837768490630152203) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 1008926169741606940) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 9371954912317672259668) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 1044939579503476798) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1144026463994478603) (lf 12550758563) (lf 12550758563)) (node (lf 14430101703) (lf 9150611975841031946284) (lf 14430101703) (lf 14430101703)) (node (lf 6778560549) (lf 1103496267042521096) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 9372062981116543303732) (lf 5436465227) (lf 5436465227)) (node (lf 925773) (lf 134704134553680) (lf 925773) (lf 925773))) (node (node (lf 2214846491) (lf 15033171979) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629402) (lf 125359358771296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 1026922977138868282) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 1044936278955327514) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 864791188308672523) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 7527082324569524437036) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 8486529212276024311894) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647179) (lf 3506497) (lf 8560289153779092930622) (lf 647179)) (node (lf 103915460010125) (lf 1026940568519524363) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712325) (lf 7084387492795500675124) (lf 1712325) (lf 1712325)) (node (lf 108203214782563847118798886) (lf 1103478675661520916) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981046450943836164) (lf 3539315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 125356540198966) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040714443) (lf 918834387058524214) (lf 16040714443) (lf 16040714443)) (node (lf 17114718439) (lf 1103512766159634536) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966579355) (lf 17046790270) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 864785690750451740) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 954868681635692608) (lf 122609976533143) (lf 122609976533143)) (node (lf 25233924200) (lf 8560081960708442816524) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 7305766425083811184672) (lf 13221798021)) (node (lf 15637733541) (lf 1144014369366392843) (lf 15637733541) (lf 15637733541)) (node (lf 11953868503918561476612) (lf 7084387488397454164012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457250336) (lf 1117012562409291866) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 126452897808486) (lf 7449600047) (lf 7449600047)) (node (lf 120410416455883) (lf 9150449850652492824628) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394278) (lf 1103496268653133856) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517546408279781031942) (lf 3506559) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 12885819456) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027432081) (lf 8486529194683838267446) (lf 14027432081) (lf 14027432081)) (node (lf 7583965233) (lf 8191075019440519381000) (lf 7583965233) (lf 7583965233))) (node (node (lf 10625756967207516225552) (lf 123151744991239) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608588390430) (lf 1144013269854748700) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909905947) (lf 9150611986836148224064) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358953199) (lf 828755799856988180) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 145136608681990) (lf 3162411) (lf 891813892429758502) (lf 145136608681990)) (node (lf 15637880969) (lf 981890277923356683) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1117019159479058534) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 15435874332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 963869283820683316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 1103496269055787046) (lf 16712016103) (lf 16712016103))) (node (node (lf 120409073901723) (lf 12214951990) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 14227996756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698602707) (lf 8265060181606887161914) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 864785690750451723) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 954868679756480540) (lf 140200551833759) (lf 140200551833759)) (node (lf 990912328639266970) (lf 8486529206778466173004) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018081) (lf 828747003898052630) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8560009908611962896406) (lf 286725)) (node (lf 12013854883) (lf 981879282806915083) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588483047582) (lf 105560632983580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 9150621000632472748108) (lf 15101305045) (lf 15101305045))) (node (node (lf 221195) (lf 3211569) (lf 1071957877524906022) (lf 221195)) (node (lf 1044936280432230536) (lf 105560632983563) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 8412679162496524402732) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1103463281693196296) (lf 15369789603) (lf 15369789603))) (node (node (lf 14026940553) (lf 3244383) (lf 14026940553) (lf 14026940553)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 1008905280094470196) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040041) (lf 134702523826218) (lf 2040041) (lf 2040041))) (node (node (lf 981886983751221386) (lf 12885426187) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526455) (lf 125358687682646) (lf 12953526455) (lf 12953526455)) (node (lf 8043744303020015894674) (lf 8412670162993851039802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 828743704692031500) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335431) (lf 3195149) (lf 7674593216869081333786) (lf 1335431)) (node (lf 11611185285) (lf 954862082686615563) (lf 11611185285) (lf 11611185285)) (node (lf 106115557105825) (lf 123152819290140) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424664121374) (lf 1035944470044786772) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112711552835717) (lf 3440955) (lf 1071965575314260038) (lf 112711552835717)) (node (lf 24741897609229) (lf 116555749425163) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 1144008871808729132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004452) (lf 1103472078054785036) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 123157382692916) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 837769593765707830) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 1103509465208782916) (lf 1957999) (lf 1957999))) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648923) (lf 126459138850916) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430134471) (lf 1116994970223247418) (lf 14430134471) (lf 14430134471)) (node (lf 17114783975) (lf 7453178237092054122508) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 8781650062872800903194) (lf 4630618117)) (node (lf 11745419427) (lf 963870384875814966) (lf 11745419427) (lf 11745419427)) (node (lf 13624713411) (lf 810742498443296812) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194702) (lf 1144031961552912470) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1187979) (lf 3227973) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 123152819290123) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15637979273) (lf 8412553066105004310580) (lf 15637979273) (lf 15637979273)) (node (lf 131407277777063) (lf 1103503964429336596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 116560313360530) (lf 3449251) (lf 116560313360530) (lf 116560313360530)) (node (lf 101716973625493) (lf 116560715481146) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 954863184077553718) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 7305586267904576503816) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1318945) (lf 100059182235659) (lf 1318945) (lf 1318945)) (node (lf 864795044787683500) (lf 819754091852234780) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1761493) (lf 963875880890449984) (lf 1761493) (lf 1761493)) (node (lf 2105565) (lf 1044936278015803404) (lf 2105565) (lf 2105565)))) (node (node (node (lf 319495) (lf 3277089) (lf 7453250307880231714852) (lf 319495)) (node (lf 15637880999) (lf 981886979388424203) (lf 15637880999) (lf 15637880999)) (node (lf 14295802051) (lf 9150422824656682041388) (lf 14295802051) (lf 14295802051)) (node (lf 15101321377) (lf 9371972933313251541088) (lf 15101321377) (lf 15101321377))) (node (node (lf 1140957193) (lf 3293521) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 11543085084) (lf 11745452199) (lf 11745452199)) (node (lf 13893198019) (lf 8412634130898297126964) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 134702523777060) (lf 1908841) (lf 1908841))) (node (node (lf 963870385950048390) (lf 116557292929035) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 119860458373196) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 9371981917422762115126) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 855785093397463048) (lf 679987) (lf 679987))) (node (node (lf 123158188531870) (lf 9060614172) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200686117051) (lf 1035927976698888220) (lf 140200686117051) (lf 140200686117051)) (node (lf 1558295504352788506) (lf 1144019866925006912) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388927) (lf 891813891221798932) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 855785094336987158) (lf 286731)) (node (lf 8338730055520019054755) (lf 94567060602924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028272) (lf 1117004865827602460) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3326257) (lf 1044936280029069354) (lf 1269899)) (node (lf 10994466657705893576714) (lf 981896874993221643) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12027736546106338197510) (lf 981879284283686956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859779) (lf 1103475376321282056) (lf 1859779) (lf 1859779))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 117659287601196) (lf 12953460881) (lf 12953460881)) (node (lf 121509793800333) (lf 1026919678603984948) (lf 121509793800333) (lf 121509793800333)) (node (lf 15235375275) (lf 1103496269726875696) (lf 15235375275) (lf 15235375275))) (node (node (lf 15944730714125) (lf 14227767307) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 139652339056726) (lf 136902151184565) (lf 136902151184565)) (node (lf 1531270608053633044) (lf 9371909862027747311674) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3162383) (lf 7453250302382673575962) (lf 1597579)) (node (lf 15369281669) (lf 98963563118599) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 125351842578460) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862875) (lf 8412697199984778100822) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 918828891648401546) (lf 3244351) (lf 1071971072872398928) (lf 918828891648401546)) (node (lf 3020201997) (lf 1026938371845161046) (lf 3020201997) (lf 3020201997)) (node (lf 13356277897) (lf 7822239241346715402292) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 1103496267310956556) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 136351522422836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 8265006136212335362102) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 1103512763877933126) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6375858207) (lf 1106032) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 15435956326) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038103) (lf 8265060184905422045248) (lf 14967038103) (lf 14967038103)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3195163) (lf 7674593220167616217120) (lf 9463472261)) (node (lf 15503581351) (lf 1026920779659116598) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 7527091331768779194412) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918370892693662) (lf 1008926170815397978) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 125353386180708) (lf 4228259887) (lf 4228259887)) (node (lf 1908873) (lf 9371783757939645825076) (lf 1908873) (lf 1908873)) (node (lf 131407143526567) (lf 1103496267982045206) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 136351925076026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220432) (lf 8486466144289054965814) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211025) (lf 7305604282303086018568) (lf 7584211025) (lf 7584211025))) (node (node (lf 35736342732817) (lf 112155286536203) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956091) (lf 954862082686615580) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040023) (lf 981890279399964736) (lf 2040023) (lf 2040023)) (node (lf 1810621) (lf 828744804740546580) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1368199) (lf 3309861) (lf 8560145024297365651492) (lf 1368199)) (node (lf 15637815461) (lf 102263641997370) (lf 15637815461) (lf 15637815461)) (node (lf 125908377182403) (lf 864785693971841068) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 9372063005305799114848) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2214731785) (lf 3424597) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 12885426204) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 8412670159695316156468) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 1103509463061299236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 32437673631771) (lf 229387) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841239) (lf 136353133035596) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107619411) (lf 7822284280641524072506) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1044936277747367944) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 136348770959388) (lf 1335331) (lf 1335331)) (node (lf 140200686117039) (lf 918836583665713180) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245066955) (lf 9150539935839179931724) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708850118846) (lf 1044936278552674324) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 6272613645666841002010) (lf 548899)) (node (lf 55528894275589) (lf 1144008871808172043) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691421881) (lf 1026937269984591900) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701911) (lf 9371927890719907987540) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 42334217805837) (lf 3506485) (lf 8191291214212866113584) (lf 42334217805837)) (node (lf 11611234467) (lf 112157702848523) (lf 11611234467) (lf 11611234467)) (node (lf 13893165251) (lf 9371954890327439704108) (lf 13893165251) (lf 13893165251)) (node (lf 7047258181) (lf 1103489669972656136) (lf 7047258181) (lf 7047258181))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 11543642156) (lf 3959857203) (lf 3959857203)) (node (lf 990904631520952460) (lf 9150620987438333214772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15168258218) (lf 134703329247300) (lf 15168258218) (lf 15168258218))) (node (node (lf 1279038238836817932) (lf 14630469643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 14630649946) (lf 1531963) (lf 1531963)) (node (lf 14832803989) (lf 8412724206189379584058) (lf 14832803989) (lf 14832803989)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 7453277323980437848090) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1144013269854748683) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 1144040757645852700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140202833862815) (lf 8412724221582542372950) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 647185) (lf 3375425) (lf 8560172060188781084734) (lf 647185)) (node (lf 103915460059301) (lf 1117010363385823243) (lf 103915460059301) (lf 103915460059301)) (node (lf 1908935) (lf 8486322028001467220020) (lf 1908935) (lf 1908935)) (node (lf 61029808365607) (lf 1103472078591655956) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 46731190509573) (lf 3359091) (lf 46731190509573) (lf 46731190509573)) (node (lf 169328347856916) (lf 112162400469046) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040730831) (lf 9150449851752004452406) (lf 16040730831) (lf 16040730831)) (node (lf 13503584177088541343790) (lf 1103509466014089296) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14966595743) (lf 16643981323) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 17046683760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122609976631495) (lf 8043735284817523802176) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161192) (lf 8191102043237306908684) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 936849888300892192) (lf 13221601413)) (node (lf 11879637157) (lf 100064618741814) (lf 11879637157) (lf 11879637157)) (node (lf 8338874188302428700867) (lf 819749697698054188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818512) (lf 9150612001129799385178) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 1117018059967332363) (lf 7449468971) (lf 7449468971)) (node (lf 12175202411205714526218) (lf 8412580087702768582708) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 1103473178908606496) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10256777031044682629126) (lf 3383707) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 117660629778496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573325) (lf 8265123229802647207990) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 828750301493461000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10625612834976808796176) (lf 119852807454727) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216705591) (lf 1035926877187244060) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040033) (lf 1008911877164236864) (lf 2040033) (lf 2040033)) (node (lf 1720444884563640414) (lf 7010483405318030360596) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1188959098322862084) (lf 3260711) (lf 828759099599880230) (lf 1188959098322862084)) (node (lf 12416589961) (lf 918839882200645643) (lf 12416589961) (lf 12416589961)) (node (lf 15369674949) (lf 8486421102795223040044) (lf 15369674949) (lf 15369674949)) (node (lf 141302345375905) (lf 1117018059967430756) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 14630469660) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336231399437) (lf 8043744285419708792884) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 1103486373450989606) (lf 15638257893) (lf 15638257893))) (node (node (lf 85232590957989897410068490) (lf 11543863340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 123159530176596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586323) (lf 864793390553235514) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 8781650052977196253192) (lf 2023603) (lf 2023603))) (node (node (lf 2886000675) (lf 819749699241558060) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866543) (lf 102262098051100) (lf 140200551866543) (lf 140200551866543)) (node (lf 999920078253867210) (lf 963882477960216652) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067257) (lf 7674755343157132083220) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 828752501724708890) (lf 1204357)) (node (lf 12148056227) (lf 837768496066019380) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 1026940568519524380) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 8486529211176512684116) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 999906881764573252) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 963886874261880843) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503843527) (lf 9371972904725949218860) (lf 15503843527) (lf 15503843527)) (node (lf 13134550210374361710628) (lf 1103503963624030216) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 7822257256844736544822) (lf 5436465223) (lf 5436465223)) (node (lf 925741) (lf 134705745166440) (lf 925741) (lf 925741))) (node (node (lf 2214846487) (lf 15033524320) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814563866) (lf 126458870415456) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232641372183) (lf 9150611983537613340730) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 6493947545257412608012) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 8191210137324945391642) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 918834388602028086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6644342851) (lf 7822230229749414133804) (lf 6644342851) (lf 6644342851)) (node (lf 140202699612367) (lf 1026938370301657174) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 385055) (lf 3522881) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 119854284357643) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15638077637) (lf 7527109350565335220276) (lf 15638077637) (lf 15638077637)) (node (lf 108203214755541699262988326) (lf 134702523645972) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 12214730806) (lf 103915996995749) (lf 103915996995749)) (node (lf 14966972615) (lf 9150503894947532996662) (lf 14966972615) (lf 14966972615)) (node (lf 16040911055) (lf 5460866824533992112136) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819095703) (lf 94567060045852) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 1008900880973791260) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068439) (lf 9150539929242110165056) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130745) (lf 855785093665898508) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7674701306558673305632) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 864793387331960843) (lf 12416589991) (lf 12416589991)) (node (lf 11953940561512599404548) (lf 7527109346167288709164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 193520556703776) (lf 1144034160576168026) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 136347495825415) (lf 11879702699) (lf 11879702699)) (node (lf 13893214411) (lf 9371810779537410097204) (lf 13893214411) (lf 13893214411)) (node (lf 8781695141208057757862) (lf 1103509462792863776) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118209782145171) (lf 3539327) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 1026920778115612726) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 8560009900915381501960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123708011454623) (lf 123151744991243) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 837769590141796380) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909840411) (lf 9371972915721065496640) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358953183) (lf 7453250299084138692628) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1122437) (lf 3195179) (lf 909828290939273254) (lf 1122437)) (node (lf 828759099600830600) (lf 1008911876090232839) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 8412670155297269645356) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024035) (lf 1144040757645934694) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 917532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436448781) (lf 8412697181293080428596) (lf 5436448781) (lf 5436448781)) (node (lf 1908967) (lf 1103503965637296166) (lf 1908967) (lf 1908967))) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134467) (lf 8412634134196832010298) (lf 14430134467) (lf 14430134467)) (node (lf 1108019663920054450) (lf 6051198665889813790732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11476967587) (lf 918828887084204043) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 981890277923356700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999919527894007962) (lf 1026932872743518284) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018049) (lf 7305604289999667413014) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p41164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49261aa91d6a48f00ec04e524581e2149440652438a3a018c220848ea483018c247523f91be153a41cc839018948f63ea83dea477018c0ab52398caa20f291bd1d911c52036031880ca46b20bc0625181a30208fa458c8b1018924e64a989390ed148b6031922ca4670e641ec5231a3b22222917c0ef00fb018c03e522d807e01d2915c0ef059a21e2914c063233901de031804100ed489e2068300a31319542a8487980c646d44858879047a004c0039188a36b018c41088492369469e8d38242916320d449788b0a31b03148c681dca44b21144285193803203148c988089107242c4415223837e0de28d1c06d038216bc0b248c7927e231a46ac8b511a946568d180c4906320c406250e3873203148ca8172907b03142a890e3105d04ee01e806301de062c03b883d027548869058414a3b7476c0eb521f80c6039c04c8077243b4764414521b8ade18442f152198c22399a90bc2e308090a36044828ca42b0f3c20752138b321342908c959114b254c452520f908a2192906c8e9116a20b28e4c08d01fe0aec8e4520b928a22ea904c4a10b85481e2b4916c9027204c4785205a23a1962901c78b0f7144164ac88fd92a623f24a2c947128920de41b80c491f323e448b895c91db254c47648b7862e0cda43ec87d220a0bf2451c40f116e228a900c25706f147fe8ad8334a3fb1e5430b87daa3f70c5c19a51f9837610228fbc8991182253486651f5866a47ce44c88c1129a1eea8f8c31b07ae0e728f7c0fd234125564ab895522bd20f641e8951103547b629b80e2a3d7150c326480f81f6203a8bbc0cb01a245da8f4c06d037e0d8c0b151e7883e040c0f151d5862e47528f2c28f23c703148c9887ea3c3253c43e51df83ee1aec12251dd927e21d28edc86523b324fc40e51d780ca03148d4815ca3ab0cd489e839ca3a7255c45151d181be10228e7c335239b456c3dc51cb90fe46bc17f515da2ba1ee2413c951104d45ee8bd82fea393015405451bb8112019c0fb91bb051e21cc8e3c95110fd469e8d38874a38b019c8dd51a3905e253c412487181d60aa417f480f811a013c054480790e221e4403880f1032234c8d151c390660312406c0c5105e20cc403880d1032233c8d1d1a300f1470649f88cea37f21e448588d2a37b223417f51bb83ee08fa8dcc4410b3e12528dbc10b0ce607aa8dac075000a05528d9c09905fa46c641391af92a2221a8d6c093235714c407151a5a34a0312422c93f108946a642291a7927e20ca8d2c83521f20552446c80f1119468e004848ea34302348bb4841929e21028cfc065007e03bc8cec07522f303148bc881890a724bc4295185a30a21c28cdc1a502a946664a78870909f254442748cb929e232a8cbc0c5232b213c8c9c951106146462108404a31f21840ec518da2f221820c2c08f0309462e08e8162908f211c4978876a313055403a9187908246164a78818a307203c43c518190f2031440788368313023c0c4517f83ee08f20c4c125031145f617e917b818a22148bcc94f105d45de02980a8a2eb03342045173a1aa1eda8b8c5470a214366116910c9143023c0c444038f164362200c40301ba100240ac815114144f689e88a2a2df081c104877ea2db16348b5c8f10f76204e409894aa2d3205c8a251678f16457c40bc81712a945961ce87670bc5458e0b88192a2c323c418b8813112e0cda8afc78b0fb544c689888a2a2bb0cdc8adc9431127254c44951558f0e4552408c945102222ec20748f591ea205e40b89410f754566179840ea2af159c2c65155863a0d2a8a9c131066d45463b38336a29f1e2c3dd514d840600da8a5c1d30cb122de40b88b6a29323bc2c651478ad2178a8a2c7970fb5450e2088359116e226e4ab889aa283074c2084895912a104440888baa27f255489ec957112144ee18a8336a27318143e8513790b623be4a388ee91f723ec4ab8856a26b04b4095877ea267255c47d513192ae2502897c811113e0d6249dc76911fe251c49d512d92ae23d2895c85b2253251c44a512785d20a7a892c60b08fa1442891c60509ca1442890c7b7223f195c88ec945128e244a352c7830d49446e3fb87c2a2331e5c1e98356a22f159c2c542b783fe0adc14f511587ce0eca889c5bd0b6e04ba888c7c70f9e181c0f381e5036a10ba887c3430242050a33bc44d0ced44363c3838d07820d22703c11d028537f66fe910d0dd21bbc703510d9c161bac7024dfd9c0237fc3768dfca217001c00082cd047e442617f910790e244164a78884a2070efc1db48ad929e22b2880c7fb21ff0f0c3e850fd819e037c0f250fb91a243e649788468d831b04364877ea1ef0ef418f8348a1eb035406d803684070804101877ea1e7150c07145878246161a878c6090a2943be29a90ed836e1922875c10303660792482c94f120943a608e8144a1cf182428c41ed8192035c0f441e783da032c0f350e58a9a232c871c94f11bd4386172874a8cef024c29c84ec8cdf19dc33787d0a1bf1e1c11686ac8c97024c22390de8c8f192c06f8646a1bf140c29884eca1bb081414f491b92a6246a86dc6d7218515662ac856101c543663dc90d78fb243564a090d392ae2552868c78f0f75433e0968182a19b1e443dd50cb8af215ec01b50c98f76431e3b18334a18b0c6c1e5839aa18708141738254a183184485fc56f0bc1) (q (ReplayFast.packedGroup 6 0x6cc8d453238382058a990c2e506214c7e20e83fea63b1a0c352527780da49da98dc0dd03c5489e0739226a6330b5c8e153178ff61fba98ac60b0fa14c4e1cc82d5109a4784989801305214c4e1cc81a702e54c468ec807aa61f0f94071530d85c6070c93850f3838643ca92fc1f3051e497c10d530b828a05340908348a6131d2c983c6890e2d4c1621d848ca60722d443d528f837e01b4947530183b2026c4138862a5ff00ec0c68074a5fb08fc00b848ea5e3150c97852fb86ea0dbc3bf52f9859a1acc3aa8734a1e70bc487952f78d061c5a8dfd1bf09254bd634486e0a5e748dc2a652f18fd64b7a977c31707354bb68fd913d07354bae27e809aa5d3206445852e7866a224c45c840ea59b245c96652e5915224042f052e38f021f42884c2cd0d661d54884823ea5c3167c0ae518f922e463a91fc917247d4b7e178874aa5bb00c411b52db863e0cb40a152d982ae48940ba473792161cda95ed2bd07fd4b5e2e78394a5ab06fc969c5af02d14b4638b86830d2208da967c445094d4b3640c807ca5970e5c1ff52c98b3a1abc25352c7872e05ca962c203046d4b0e458918524b91a8e3518286a5831e1c3c08394a57f1ad491591c4a57b0bc43f652bb8d6a4ae621d848ea56f1ea43f652b5837e462a959c71b16294ac617892af8a82038a8e5c2cb23960a3a956c7eb05e2101a955c031024e0d2c11b52a99082466a953c39708160ffa952c19d031600f403a52a3a3b201f2950c089054607cc43e529f82160792225c44b08921dfa94ec1a9122d4a6e458918723354a6617887e3080d4a5e0da81e2a52b1fe43d486330fd949ee44d8890a4eb03c4165803f054607cc147921f1101497e4368880a497245432b51b381d6011415491b2a47748ec0b25247820202a2922c23d2483460c41088b0a4771ec41bc437f8542203a1bbc3770eee0dfa91ac243245746fc2475227807622c290fd1d9116121f6165887ca36702148d95195810a46528c0c0672301469e03391a6a3bf03e493451bb81164912403c069100d467e0cf919ea37303cc2a651898a4246224abc2cf244d254e045925e92a30b64925494f80d2477a4a3c527237104ee08a813a927f021490f493d833e49ea49bc07124e924d60cf923a9267067c91549318a3e4902497c085248d24a616991ba80f7018c03d4173810e05ca11ec06704790276042809c851f02241474175810e05d20bbc08702ed12460348490891f01a42474099810a026226bc08b09ad1236034848c892b01a424a449380d2124a120c0670481091603382448487019c121415d80ca05720abc06502ad0566032815882b701940ad415580ca055226ac08b09a9136604584d88137021404d409f810a027a148c0890521136e04584da91ef251c47b489f928e227a42cc95310b1006649f8018924724fc491486d927e21b248bc94f246920164a7880491af253c49448c1929e235a45fc8c1117d22ae46088aa9133230444c485f9182217a48ac9171229240648b890091e3245c478485d922e217248fc935123d202e4ab880a923b255c48e48b5916a24ca493c8b5124d243645a890c91d322d447448c9916a2322485c90b12612496485892490df242c4374909925e2422433c92f10cd20264a88808918b2544462486b92a221aa3b4c93d0ed1202e49b87688033202c00c480990120062402c805003101d6077806300e94a4e1cc81a705aa0f6292ec06724b9466e08b806523354a2e0ce928aa3cf06d48f351278122449a88dc7812235443e02c910e856f024415b44ed812613b2058c08d016102b604680ac8d4f1e0c353434d8f0e0d321a7c787069d436e03790da84ab01bc12a429f81220a7a86ec09121b9058e036816282d301b40b4416b80da05aa055c08d015502a604680a8815f0234057416780da059a0b2c06d02c91ab63c186ac8d531e0c35446ab8f061aaa2cdc7850b350d2e3c3834a86a31e1c1a843498f0e0d223e1c7810f85433e04790ce8307023c0c14181811e06020c3c08f030d43de3c390f6a18701bc86152918ff21f42947c2f123d921f643e828e80eb476c03a528d8366462e036918aa517021c08a818b02e54a263478036a50f200c3e8481d903a24fc44482fd0e3e0c02942c06d0366058a8d7c2cf01ea103417e487fa35e21fa877c66921dd22c6031807487bf22c41ef5283836e199c0f244a780e2129a940c845115d49fe33381e6a4fb193432792338afa17f28bfd1b51167242c459443585b2019c0d39233086a45fa43ac7c70f9e10ba21ac875127e22ba216c4350f9210b2641c6171905237645a88dc909b253c426527b8226055293cc033090949de0d980e2a3c700d42424835a3c60a4211fc067047d031641a80c4a4eb0434939c53301c549c6086926f8a6a038a8cad195013949b65ef83d317d949ae18380e2907f24bc41f52698eae153a92ac07124a9499e20681d6a4cb02248eb526391962062930c84f1199483e90781dca4bf110426d51a7a34e031292ec2d322fd496e0869256a4b3233446cc95111b1495e04882df01c549562d98164905f018c03cc0c5105e253c40c8079000e4602927c10903c946a621481e2919f03148d48156906703144178833129e24fc40c88cf249e1232929c3710811494603782e101c5492e0d380872495493e0048078a49b0d5443c524b822e) (ReplayFast.packedGroup 6 0x1e3c3c4878d1c861fe439e87eea8330eeca0c54f396522beca78c13916f153be4b6898d027225e2a76c5e311f723ec0ca54eb87761f42a74c7a70fd9539e3c687b6a9cb15d4a71c7b10efd538640090fea9531d843b194a8a9431eac1f694a0a9bf06d4a1f54dd8726533a15bc68325ee0adc38854db89ca145a51ac681146953663e384df0a29535e191813f069d178630985e0a9ab11a423d8036a4f3007c93c54d387a61042983c09301224c1aa68c7a1299f1ffc3e154cba99625daa66c08d012208cc16254cb811a02441848225058153261128350a67f4cfc45854c7a11e3f1c1529092a98b199c3f84a358dee1a924f7ca35027227baa61c3c106913ee61548fb8a5c71ffc97152ff833a4bfaa60c7ff0e0e1f0aa5cc1e508612b4e049808d297125de5698976a97f024c04892f6a97b3f547e8818d1f0d52c630094b0a977250c44988b6a973156c28a54b7827252d68f98336a94b0f0ca5251f7a3ee0cda7d1c3d708053e667cc8f9b06aa3e8aa59c943112647eaa58c093011e18bc2fd54af8f22481aa56c5690b19528e049808f0c06528aa55c89711e2455aa54c58d066e529e44c88f2a94b023404882c2a94715dc2fe54a18ff61fc27e9c3c51fa5527e1e1808d0122526a569c09301221c7c97b872315a54e2e292938aa93b024c047857d0c7617faa4dc30905853f4e11282c49f5f3ebc7e9548b8f22526a7d7d48b1fae063c7d7512f914a227280dd12f12b53f4e7e9901aa9370d64a4cc7bb102a25329f2c78727c9525e2c688f112964332a4ac6130bc5524e01d88b1243a24baa48c02b01a2058aa47c8130b1950361e1940ca91b1f3c21b4fd39fa606447d1548b831606347c454898f521fc2a43d18702a95216105820d0efd520e47e89110cb1520632780cb0ac551fe2928441092a496692c84daa8fb199c327547b821a158aa3cc06703e22012a3bc52908821aec24a54758d76124aa39c117119d51c63029406a8df022c2938916843307c410c546d81fe0ad4056546b83760eb40c054698f261f62a33c10928cb06d40715463821251860db80e2a8bf0b7c158945d83fe0a7aa2dcca70e4639e2a2cc723194925564aa8940a8af50fc071808f076d515627a84f11f15514e9dc90cca8a34dcc2465105a20a178aa27c10b01fa3e42a26c51f26e6124aa25c03b09ea026aa24c5df09a9511e02c8148a88b1b5c12a54438ffa1f420b9c1a5022e05caa20d2370a9d50fe04882e901c550f608981171ef550ee09588a0a873202440d543791721042467c065119d50d602e8036a8671fe43f654318d1650be3d7877ea85b0c341e180a5058521fe16582fd10fe0a32a15c2cb03e60a8c14754298a5a1ac424754278eae0c02a12c5b3284706e4092816aa84306ec1d682e907fd507e1d69126a83b03fc056541ba25222eaa0cc3e1064a0ec28b4c3d722d1505e2a190e0a82b434c3eb540f8ace503aa09c61723fa1964a08c91512b9503e8fe858d11de256aa06c309086d502e1128348a813181c3e854078afa17e20a6c11f0301051e0a6801f028d501623986a4a26f159c0cb91370b19500e1748406856f0bac15b54018202158a9ffc10101594ff63bd86aaa7f7184c32c53f9863e0eda9fbc6210bd14fd62b388ed0b154fce2bb859aa7e30f3c1cf53ef8f62170a9f6c7b106f54fae30b8658a7d30f041168350a7cf0c541e98358a7cb0f043e853e3863a0d329f0c3c106954f7e23e86aaa7bb0a6488153db8c1e17e29ecc6830e214f5e30284e50bed4f564888656a7a7197c88e87baa7a31a1c01b53cf8c2617929e6c08701164e5c8a4c569229223fa9e5c76707414f262398518a78f0ba420253c1a7820cda9e2c6870d0a00da9e1c4e3006d4f063b187baa77f15dc2fb53bd877e1f429ddc78f0f764ee69058410a76f15bc2f453b590ba4ece09c8196a7630f2420853af89ca1db438853ada3a6215a9d5c2990e254ea634186a6a74f0a641d853a5862e0e829d1c309085d4e860438085273f074c0ca539da43623fc9cdc9450f754e6618d83d707454e5e2b485e6a3f30ba41d691f8a72b1ea43fa539380ce234c8e091832386003c11f5391811a03f4071538f8c0a17f29c6c05701554e2e2209374a71306c49b45387836e042c937538580ca167c4a390fb02b94e0e167840d07b14e06020937f81e222c29bec6890e214dee167840d106e22cc1ec537989ee011c8ca537780824dd62479373a4c622c29b8c04f01554dbe0929284a6db023c31a862f01c600940c1536b837204940c053698be2433a9b3c7530d621cd29b2c12b063e06029b1c1b902c54d860d5835502a94d7e2be86010c5a17da9aec1b103014d6e076804709fa02729acc181030a04b42fb5357854607cc8e552898d224a229a8d35123114d5601981210246129c9a9c6cd0da61dfa9a8c71d0a994d3e3c387d0a69b47141cc934ba68621ca9a4c4710a214d1e1718310889f1144227877ea68b235424650e381120b54871483581120b541cc8834a687471c14853418c12144299fd185047d21be4378848a67b10ac21387d0a67715a42f051a9821246a299cc1f1245a461411e53378ee61f0a8dfd1bf04814cd618e8348a66714fc2535331831a075a997c521122d4cb607f91a0a65701b40df80e2a6531ea43fc86330fe14c9e01d84fd11624c9690e809aa353))) (q (ReplayFast.packedGroup 6 0x51f29fbc56f27ed4c9e0769326a31303dc8c4495781ea255a4a9c52512a5253e16b894e928f01a44a355cb8a3a572aae2c1bd2b8958360de95a2ab7703fcadd559180865642569c60915a5582e0d98164a4a706fc929551f824a547aa22c2ef288958261e99144a55b070c9565363824a4d8a9f4c38d27d124f6032893c925f039c497511587764452af7c7fb2bdd53361e294cca6d306f49b450dd85ce4372b03c055046d5816223859aac0757fc53456018d76201aaffc08701124e92afec54305d6038aafdc54b0cad57e63bb83b0abef071c18484329027204c86855f58e0e5372af9c32506f157c61f387eeabdf0fb4a8455ed9066000c0089450a62f1ea498b511ba2360902af5c77b0dc157a60788806abcf1df41be55e5a30e22c2af1c31f077a0ecaaf0c43b0921577e08080aeabbb0a8c8d74807a236201aaedc54303861fac32654fb83ee53ea7ebc3cb03a63f5aaecc63b280d575e3fc87f0927f00ec49f55d583e20b6411e537181f64dc2ae9c05121d157462bb85f8ab9f06f40a655cd8d1a00da8b9c78b22e61f5aae5c43d09e21352ae4c409080e0eec1db55c7809a1a6c22f55c58a7617cc32655c3824a47a2a97c3c52a5d570634784e30e2156fe0fe8254ab7b0a6415f5225a44a05da41ec2cf01f21d7c41e55bb856a56e602b80a8ab6f021c08b81a5232556d60f294e103c5546e35d951aab67230426b55b1905221b410d55af8c16166aad6c76f0ed6170aad5c5690b1556a647689110cbd569e2b2858a902f205c3eb530180864c02ad2c6630bb61922acac2792b29568e2f98182ab430d4ca10559f882a197c48a88bcab3b1dd43be8380ab3706b4accc59f02ad565e17d8414ab2b09ac35355938c0a145247ac3cf12a919c63c788f50b4119ae3358670a43f487c4325591832203a404d530183224c02ac7c7790b3519c633887d0ab1b0d54499558b85520272ac4c6810d49561e312890d109556161a991a6ab072334ac0c8d909ad16562ca87d0aaff07c411e557d80e201b43bc87730b8555ee39483d328d155e64798899067525a62958061035a167c4b4957781e20b3448b88cf10320014458557583ee46028e2c2d3238955ce077803b253525564aa9202aae30aa48bd556f8f2255b68e6913aaa671eaca99556ba3e622daab4c2732acf1a0c35541fb83f607e4405556591a2470487c91c3001a055aab1c6810d4d558646c8872a49b0b6492646e391260cea36fc6e30ee61b7aaafc03b233955760088494aab7204c88b555990820552aabc78b0fad55562728710aaa707c4a905551959e1c8c507554fa40a1ef2aa3c44109a951ce0d29472a97752ec3de53758e46278209ac7070269446e00b800726e9428e3cf911a826b428c09a854700e201ac4cd89850b9e17542688991131a11642b3858b11da2444a9ecf450cb1428e1c987ff0e0e1f0c3d0953d134e428c03795472105553602088b108be552e462881aaa932064465848caa8f1ad485855458f4a0e24a675543a45a206411d8916a5cf0c54973537788764ddaaa0d23105fd54f606d80d70f4654f2a9fc8c508b954f63cf864eaa5b009400d8144a9730914423815c8917165c3e84135891604d44cd89b90f26195c48790d30fae1ca44d7448b8916269c37a952ca82b505448750a380e2428a3dfd24b0fb5122e09a80db01ae266c4dc848b0f7e25eca9f87ff299e1e8c32794b9079254f2a5cc0d70192426c1eb897f077652e2a9fc97b133604d44dc898507a654f68a2924ba49625723dfc0d901ae01bc03683770f4a0df4a6783250809122e09a89b90f7e122aa95c3d3228a103c3e0c8bf12bd122e037806b072253741c58979130a25ec18a83d30f2e1f6c4ac895f112622fc19a848b081d04d63cf95310f82537409a8f5b93363d564c28f4583a625b209ac13501ae03243cf95310f8253740f5838b00d63d7403580711eb63d7c0378f550d6a01b47a2897b134e0d5437187eb1eb104d6a98838b0f3e1f04a6e839100de01ac09a899b130a25eca958978aa77224c19b552b8cba0c544888919112622fc19a8415091708441798282826b54c41c885d50f3e1f04a6e838b00e201bc4c685cf026a269c39e86e2826b03bc030899b12c226144bd8979132201f40e683150f36159c40c86571222244c44988ed113e23dc19b83350b16168401e81350876122ca3c952b122d54e61aa9060aa6f0eec219553592f247ec4bf553380de01b41fa8325070154c63cf8707223554be11993fd069154b64d7871b134154ae1e88356aa5301c403795278d021b82a92c81f11a2123400488b0aa471c3438786daa70706849c15521859a4602403c807047d450e0d281a72285547e0dc9254aa3b07c4a8dc2db047d54662a69517a43e238aa8ac8c711b5544e3448718aa23037c06781eaaa1f1cfc34486daa4a70bb4929550d8a12542e22384ecaa131eac3f7550785a203ac8e155058bbe05da91ec1af05ba48f2a81c1a5022e0572a80c065035a20daa7fc4550efd53f62f98676a9f70b4c12254f9825216e40b552d9834a045c0c592d8a9ef4ee43de54f583c2157c33c52e58b961fe43c6878f0f12390c9728e330c5e53da972c78d0f1e390c3c88d5129ea0f241fa8d8d29f2183c3f586890ec61d8497254f98ff21e24a7bc73d0fd94b969be871309a60a2c972839aa9eb) (q (ReplayFast.packedGroup 6 0x573634595ccaf0b11ac2cd48f991f2168ab47d1fd2d1e256abc1c21f045600dabc0c7af04a21a2c24d86e0aeff1bfc24f86e0a86315fca18577da41a1532bbdc6430fd95de607c875705a245eab70c56f2dc2178a96ec05925b95dde1c99708aeeb520c8605415a82a1962719c6130c2e38ca641c61319055dceb04913f2d995dc630986171705506ea0d8336aa630e44a9856e1adc2168abb7c53b0c9159e62aa9678a55f01c4957576d8c221962bb5c44f094d5da60298148aecf033c32750d7a1ae1eea9cec78f27395d963d387eeaec71c14354517189a645c2bb0c57f0932115a354c22d0d515256309878b273623fc4ad949522be05b41e495e2aebf185cb2b575d87925862badd4d50d495d6612c86e0a8070edca0183b2a9bb1c0ca6e575785be0ec2baac949123e1af2ba9c5470c1e195aba2c7ad2e895d4640288c308bd5d3e25096aaae9b178cba5c60f0fe15d263d79744ae8f183caab574589421b82ba1c7a92e3950be3c18681285d52562b49494ae8308bc3564d458f221e346a2573f88e65c6ab9ec3150f220d5ab9dc6bb2a415ce629a84dd0a215cde29d864eae6b5c9c1d857338f161e443c68d66921f195c48785e4ae6310c41358432ae5f158c268572d87660ed40489726ae57023c04883b4ae53033c324572786560cb401b56afad5e5c72b92c3e708615c8e11786a8ae430bac3f7571f8e161dfab8ec7fb07ce1fc2b8dc7050d495c663c1832b0d0e1dfab8bc7610bcd4f5630893d521815c5630b924b2aad42a60e3842c9f8b42a484f84f71f895c4e3d782510d021be436e51538aca1d9c8a9571186260cd2b87c6212aad5c3630b9172ae1711dc51a5153a2a6166a37ec6fd0f855c2637e94d0ae0f0c941fa83b2ae0b0c941fa83b0ae07203c26856e191ee23fab0ec3bb2c3a1fecb70515ba2b60ceab49c6132d255c061e991fcadff098436f56fd8f5e1a343bf4e3b8c42184c71d54e5864a5392b7dc80f0a3159260e99648adf3188471b56f78ef60ec2b7ad2050f755bce34382210d4d38263c5878d1c115bc63d6877e87e70c941f983b0addf03d4aa956ed8c0615dc02e96eb80b2166ab74c781064a1e943bf481190221ee2b73c4070761447e88f9202a5cf0f4c973569fad3e1edab62c2512d89594e0e99652adcb1dac3b686daadc7167c7c956e187ce57e2b6fc92511a55b7630b87d6adb71e941c48378923b24744a056d9abb20e943f8479b862a1e6c40553d18d5a1a9c24093d0a2b30f248ac56d78f5e0df2b6ac5672cbb597489d56d3842a47fe8ff90cca3eb0c548fa56d187161f0ab67c05501615b3618a8334ad97114ca7f56c987764b8ab63c3bb064a0f841d956c58f5e57cab61c5650b195b0609c9660ad7f015405556b7862a5adab5ec2f3057d539e37594e6ad7709443705661a9525982b29c3d32ca55ae608080aaad6f084419a56b58ee61a92b59c28926e20b1ab58c58502fe17e2b57c77722295ab61fa87ab0fe145468a8858ead571eb436d56a984520afaafcd5f90fe15a9e88183b10376060a8ffc31523fd5a9605382c2a75b4ecc9d695fead4704e49e65137827244dab50c7a90efd5a7e4a188fd21815a7645b8337062a348ab4dc1d317395a668608b92ac830f0cb2046e38dc61eea8add15b0f795a5e3eb874f0cad5816049803702865812b4ac0df080d447632c911d0f6d5a4e30b8e2ead23229cb47c78b27355a361c38376ad170f0c9715689823e050ab43c3cb28a558663fb9618ad0b0f4ca2956838c1611c40a1859aa7ab23f49ea56818066008c0a4567f80622282b3ec315067159ee3b385e6acf3157407154438f02510ab3bc57f006d488691087baaceb1e5c1e987d8ace71fec3f65671ac264bba89ed13d25dd59be3d386e4acdb115422386a4ac671bb4b2b963312b559ae37694e6acd311cc51a56598d025962b33c7290dda100ab32c37b2cc706e40928182acc31eecb08c943112623b4b08565f8ece1632b2ed4a70b19596e10884590d55596637c86daaca7225489d561d87ce58728a4d1492ca5562637a9588ac4b0c24b1256578f261ca43eb565582722c0a371c6e31285594e2b485e0aca300dc196964f8b021dfa577c13915dd5936a0d8414ac9703e491f5649882a482c3dc563f8ace58fa487d133121d45b62b3916ca2d745ac2c8561d8ff65872b23d3a5227a47eab22c65f0eba1052b21c13922ad590618482c6ab5304e40e995a922ad58fe09c916cac7b1be4353516d8f1e45b2b1dc55d08ea1462b1cc4812c6f08d435556359fc63fc43ea8fecac6725149015631987204e471554698e5251a2b17c1b101c558b6894913aac5704e457c562984521ab2b13c2290d4d589611482c6ac4704e4abcd5790b2158860e98192ac3f1bfc36f561b8992586ab0ec70d0fe5586e25886deac331e7c3f841e9836207a2b0bc30b058d585676f8f3b0caa3cdab09d2110fb158468a8858cac1f1e2c3c88cbaaa3303cca8c51698f2e45a2871c1a721c520d60d38834a5570474955487d811221f2980c0e9260154960799524aa0f0214a83542781f2509aa40c53529015136079944ca70b06b49c253678a5a4d9a9b6c1bd26d94d562a09354a3bf148c8ef558b808a562aa82c1a92a09536e30294daa9cb1e14a724219807e0862a3ac52d28e94bae07692eaa8cf0b8ca33547d836e) (ReplayFast.packedGroup 6 0x196451f8315296a0abc4e6854b13cd07ee2f5982883af11c42cd41cbb056266c4bc9827305e072c0eb877501ae00940c085f90c061e243d587bb128623b4c128a472c862714a5b8a4283af1e243d587bb128623f4064801b03f60f0c05481d7148e292c51c89c50a9305c490d41d78f121eec4a589150cb2195c07b80d7004a22844a0912d08160c548ff94b50092075c1e481a1055e27644e9856f0b460d542f642af80de01b40c581911f31075e18a87890f4e1eec4a094b523fe035c01288a1129624544a1840b00d6265432b80f703ae1f9c7e48f71207e063c157893e83f71e243d387ab0f76252c48a89411286102c2a483c90fce195c32c80f7132a075c47e88a50ee6291c51c90c125de134c145871883af44b444d88fd114a224c030831506ae0d640eb8ab314d615bc860921b116e47ec97785a103f61104292804905a656da0ebc965033e23f4449807d1032207c420886703ae44ec0c5921b2f8d2596038806b1eea1aec7bb4549804e03642a4829f0ff61e243dd8943112625fc3b9876b01b600a445b87d10e2e13b430594ee8a931fec3c487bb129624542a445ed80de01ac7b190291162062c8ed4549abee19620e5c0d7004a5abc0c196af0ff61eacc178979133660acc1387890ed6176c4b386030c0a17b43dd89431296224c45288ed122a60f432b81cb12ca291c4b589d2839719644e881cb0a91259600d80c90156455c88b8139139a13f42788fcc8a93195c32c80f700360324055806f00d625944e88a43151644ec0c8854923fe3edcaa18f40b05f25e44cd982b304e60dcc17583d8f4e269a4b5c1392275259e3fd876b29d525964b589672bfe180ca758964b06f1eac3c487750f76250c449983712f6006c0128143227653bc30196830b3660ee4c4847730731c844d05837932260d63088994b0670c5c1ce582f9336609cc164a3f94ae152c51f56438ff61eac3b5831714720eec4e287d10c06590c5214ad58e362b52c15d82b305e609c2ec583182da47c2c17d827133604d43cf982d9372185c4c8582b8baa26d2c14c0d7004a53ac0c058278b8e1e8c4da89790f6225ec3c498258f76250c44994ef2275608e037806d30431dec3b9837ca8f30c5c40552e9807e51e4974581f8986166ac0ec6ff0dc1606e30187d0a87350e44585499862a52641ad548fa91e1edac0cc59f28a1605e18d83cb06ad60563c2877f0b260d3ac09c07100de01b43d78e510ef60e029d3c3bf274d60469d582992ded58961e19624aa4b147ca92542785a2509ab92c7fb2e495e0637f9780ab7b0efcade558b81d6562abefc6012fbd5f361de97ccb01f0474b05554380ce550a8d2c0652349450e0ce9142a6f706849bd556580ca5592915c6bb2456546ac06c19f2f8d602e43b881f1162001c11f5451aa4a43e449a8015000a5142b26d64d116d5fe63fc86012ff1502e1e2940a8e931e9c3a487eeb01315bc0b885e2b00f1a94b7994d4b00b04e445b5803878a1f42c00c10b23d944ae89588b6afff0784bfd53b9a7721ee2a04c7f928115ff61729462aff70fc41f780e2aff318bc33c572587765c92a0dd41b2f855c8e19483270f5e54a4340978129aa5c8c90857f78c264512372c71321ba1b92bfac08d0126145abf9c08f012617f2bf8c37b04b20e02bf7c7750eee04babf6c0fb01595fae342846f0d495fa61bb82570d4e5f9e3bd877306f55f96427881aafc71b543bf57e1879e2cca728c7af0dc138ee34382230d4d052602d81489c6b0ca44504de99c7638d47284dab9b5637a21b5c36b0efd5f7e3169406ac9f0a8c20750898f5a593a832c08f01220eda7dcd0891f724192b3fd67f053d5f2604997c8afbb070c1d94c4b87a60f3c62557db879e0e72becd21129c55f5e29a864ea9c715f4a71527da4fa17eabeac2df05ca1c4abe9c2df053d5f460dc8164af9f017435252eb808e4baabe6c31f06955f2e0dd88a0af93111c01b57c78226055a229c45309d95f161be8379037e059244ac89506695e36065978c8bbb229449c85dd07395cdeb9b85fca7cf1e5c9f354738b3e51ca6d5cdab079635b2be1c3cf08215f0618e94e2a47748ec1bb527bad9a49ec9f357bf807e513269bc7af24221dfa694cd291a6d5ef61be97bb82521dfabdcc0cd0196101284cd09921555ede3d8964eaf6b0c841918036a4230c9c90855778b6a16a43bf5211865200da86bc78b21ad205e3c58816a023019cabb4d79a1063db484890111266416269bcd7907ae34da71ac6171c6942be1e787db24220e7a84cd0af0faa4262bd9d4d52f631ec42c083290efd5ebe3079172aee31df41bc5613879e584c1cf4d21879e0f4c6904b5187962d425c8d771172218845c257ad973618445c755ed80d257b2bd5c7b30efd35be6b783d71a5534a61e983cf1a515ea60b093eeaf4f227c4ad57a58242048c3bf4d538f16354abd1c32906f144f68fd83cf22793f163088fc4906b07dc41a530f8fce1dfa1f1c3e3261d5e8637783d308055e7e3c587911ad55e7637586ef1a295e6e2789518af335ccc3db579790024f92bcad78306915e4e1e9840eaf2303bc4584dc38ad2159c6e148f9994a085468c47d78f2a23e43eb4d538f2a1e5c6a9578f871e10c2882c7950c4215bc88287d6af1b033c328572187ee5c841d8578b8abe155c071578989860a0abc3c7ad0efe)))) (q (q (ReplayFast.packedGroup 6 0x1ad4aad4d758d6a0b6491a4d339bc635d41eb8d32ac0314b4b0048a3a18a0f2c4515839870e094414058378ff65fec3f847c18f82534a97ad2f50e953eb67d6818b1f4160d60c79018ab63011415495b12b15222e433888ab05f045c0ab582d822e05d2a42d485053d60ae29d85f32a1560a60dd83ad26b1609e0cf8074b04b11042ef84daa46348c417e518d859e4632bf2c4410a4a123abe8c31b07395d760de8180ae9707040b456438112021c7ce487f83e60a8c43f563d9f0a3dfc9508f82841b083438a520f833e483c0aa55f781120b2c151917cabd30b2c18055d1824a5f42703c0511c0d56de29c844d094d556e9c9848f2a7b0044a9ac01723012d5e5ab81d315e954ce5b08ba503a62c0aa5bc71f0e6952ae297873a86b70194033835a8ae3211400c85712f8d4cde300862f0bf14bbe08e8166a4f706fc0b4526f81e25504458522b85de56fa409c813222d478e02e91e3046d486e10891fea40b14742a751f580ba08da8c9c391045a464c1a487c9266e1a9a8c9c77b0d4d1a2e1de834e89471a2c25186e0984b4d8c2e14c0d8a7613b25f9c3eb08592f4e1e09192977f30048fa894311262efc91583930e065514a678be30eee1dcc86c86a72d6e2f4a5dfd205184630346138c0117e6309438f8bbf18530c24ade4c25845249ea606d2051846300490d8c2923ea250c4498c0d080649bc6128c26a4df0844116926e981b48146118c0123ea250c44983d717c64bbc5e991fb0422309c6128c0d0e3e0f0c5df4c258e523094a00c6832c7930366009205184647d44a1889307ae2f8c9778bd323f60844613831718520e1c1e4894121a623b445295570c1e1c7c5df83092c4a21d415f828b074205b438e8c0d0d061aac9ef84590a1230542fd95ab18394bbe1e0822d23254b8627585f6a43730a4970921b18454b866148c270dda3094b34871d181947d661391f524f71c7c5df526fa3f62f4a8fad1f524574814611521b8dde309a902c71b184d47d618483c304520afc8ed8c2924061b9c3538681184a1bb461351dbaeee0e4c381954521860a028d5c38322a9464e1c19334a32303e4290917ca25b0174be4503f8a0e500280dc60f2eba10427e6d55b229d3f263cb927a9f8b177c8114fb78d761acc8524f99859a57a27bbc797203645127bac1b1011e042c8d54f71836a46427b1c0f905fe153c7aec8e9111d3d6e01e8115031603bc0ba97e511613d26083806b038649ba7a2c09105ce038a4ecc52508821232106c29f041a1c424e6c1252c192626212841b0fa120fe0d692e08d73040429885070156008c276465d8e0a4ea22d1c7050d06589a2b9c6830e25054e30195d0827b04f44c841518f2227648fa413d827a05442ea8152888752ac45b4153931a25e4a7796d482a304f43ce83531336036c06b80c90052006c2ec8979136a0c548688943112605441ca89852d9a054c22186030c1619244ca898909da02ac7e24443933652d409890d1128244b44a188fd1126036c06b806f00d6454c2cd85770c92265430890c11272197484f85a11eda420c29286b926ed054e108806f00d6130c1424151936a176409e879d0b460544301883f0ae5054609e815102a627343fd899b21a2252c48a8941225a226c4a188fd114a224c4bc831512c21e740e580db01ae01843249835132a1fc4b8e856f21820f244bf95350cae196449c85a10a4a110cb9e92ef156607d407b82d30092464a2b9c9cd0ff625e43c2857329d625fa2d1c9cd0ff626d48688941225a250c449813d12f20c542ec879d0396036c06b948b07921fc430786490b46180c41f91529e830f24ba54aa5a40a434209ec0d701b604f4324860f026a27342ec860312f225eca998aa512fd2ace3c7956a827b266c4e6897b2a6625fc09e8611132a25e45598f410bb2180c5524f41aa6625fc4bc94a1130a58642ea83c9082222e444994ef116d2ace4bd94a11eb526be4b9871f135d2a964da85d90f1e15cc41fc471307520eec1c89888ae71ed4ab585d902624fca09ec9cd1336035c064806d00d604d44da897912f61e3c86894a12a66250c4a0894b03d626144bf8893225a245432e956b23f6452c2b980490bb2162409e883b107e210440f88b11eba24f47a44a8b903e22c24e6c9b9139a266c4c88617102e1c9c868894121a62a2c4d39657135d2a2e038806f2c3d29ae34493aa939b266c4da8967b05a04d24b1c7c12f85072ec1581cb130a259c4cd8963132a184430989cc92c725e44cd89630c0618143c487bb129624544b681d32d82197c545854b154928e61e5983292c7258c7a2899a92c7258c4b349d984220a0a4b1c78913361eec4a688bf082a252c48a865f0eba1e244cd87bb129a22fc20a894b122a197c07c806108220b3c0d785210eea183c4a1885912c617e40b6923f13ce13fc9cf4963a742258a32ec94d117e252c48a81d50cba03e420a4573822615cc2d149d38e0a2746527871b14ad27364dc87a91321259e3c4899b03961eec4a589152a7a26124b2c52d03e248aa157c4d30e21072e0e589b930560abcc1788170e4e01bcc1587b50396609c3d980712c3d0abec17982b00de01b4b4683c922cd07ee3da85d8839760bc4bc982b304e1dac4cd80db01ae1fec0e586490fd207ec3c487ab0eea0abc2f6c4e5271d0abe3dd894b122a032400d80ab0cae) (q (ReplayFast.packedGroup 6 0x4be4c89c90b11cd64467c8892b1f1a1134038819b134a3a94c888f7b034a06a47bc8f930b7a17bcadb816502d2007c3448d36b22317cc7c981ad1ef2570c7c3590f9f221abc166933f134a01cc1798ea5105e147c29185211f1a3e5c7c9807130763df408790f31f1256347bc81c1321d4cfe001800f267d60ee0db853f00e21b147ca89a50e8260ec071590d81161474417583b8d8a3e540818f3f0dae3e0435781b71d4a64347c4990f1ef212ac1aa8f8b307646149c0590f893612844d286cd0d5e01c4a7c83533076466440c88b1007205940948d36b21b128429f990b8fd651f2a7cc16b29f2049c9a95909a5e23e240d381ab1ef627347bc59078fa6193aa5bc73526074c0c11f536788763e2c49584c31f2924ae3ab82d101f24d9c17f86b10a3e641c49594b6b20f1d5c16880f926ce0bfc35889230e461bc29b3c2d126ce2212c81cf8505a203e4b008f813206641612c8f86b2073e14c818f9505a203e47bf803f116220649b3c8d726cd640e16880f92c023e04c76c2671f0d52f617887eb31d93eb60cd8fad1efa4a1409281691ef606a48b7c5af1f253eb60ce93631ef535cea8d8f8c9acf09f47c34d33934a1d4c3aa8f911f0a0b8c49b4d258d7610ec296849498bb3eb4a5e4c4d989a31743918c6898e334cc6d283cb1acd31a66b18ddf0796368262ec72318b7316c69883d71ae5316e1e983cf1a4516c669983d3079e34922d3c5b10b4e1dfa626cc4b189a31741eb8c709897312c62d83cb18d116de2db85bb22dd2d4659a8b5116c16406adf8288966b2cd45a14dab9a5236aa881c3bf220563fe290923eb1fb1c8463d58fba0a22e02c7cc5c10efd2c165868ae702722c12c7bcfaf31ee3eb47ea58f7881a3eb47f04ff5a8aa3fd27fbd8f71fee13dc7c858f789fa13c47c758f5859e48a2a8bc0f32a2e4812c79c43b285163c679e8f2d0d763c02c77c05d0909524e0739492b127015c3c18785088e624a902c4f124093cbe16d882e9df33be435986b51e5d3be678186b11df14836906854eafc305f4af15655919e5594a9cc0150919440e88181bb07612cd6bf08b34a0a359545985007a00e54e482858ed8ef61c2cae4527d8c9a49f407158eb825606026e4cafb0e422bc26c5cd491b160f2c6e04d8f9b1e35541e58dc8b1d34f940a3516383a6458ac73c251050d63960498091011e0ed41dc87cf0efa17f2898d0cd226243127e9c08d01223f4ac71c60b08fa5fd23e0c7c12c1149f606a80d10126023c93e506587764192a89c0930122544ac70c7770ef61b6aa0dc31728352696a5f89a4b1bf099437058dd84b6558aaf5c7772bd5636e7bf869b1f15636632786010bf9635e42a88dd09b5635604980910e2d61860c681d8a937023404889770786526a9d1c3c327454fe612886e10ef60de2930c091011e0ef49fc4947928e4984a8249b38f4e1a24c3049a5a60e26924d5c6890efd26964d589a50dd226cab68c57d0bfd563e38396d0a7bf182c23e958f27bd634e0198583271e5d742fb4c05980e3024a348c04b1a30efc15a82e3076e06ec07158cf806e05fcb9658cd8d0600cc14c832d27564bdc881853d02fe13b2b1bc4832c6d632e14c83bf2b7a0b1407f80aa8d0f1a1c11193deb19308a49ef58c7878a089415f52b78c764adac62c2b5101d630e29e92deac631e043c287872c623462c60c60f27ad62fe3e68091011a0b0c4bb58bd8dde62eab5dc76d0ed61284b5d58bb8dda2e9ac5cc6eb175d62debce8d0d0dda343ac5ac113035a055ac59c5f321d962c607980f11e1d0566089815883f307c40fc8334b15f07c412051cd8f224734b6658ad975a62ae38d8bb6b1531c6c5c358a79756629638d8bb4af5b5eb468858a38e36389ac50c2992831627e38d94f2b13b1c6c596589b8e362df25dfcbbf18556266750989784e63a4ac4ac51f21ca2762c49c50909096246285938cb11f19f43cd588d84aa09fac45c1ab2f8d622670d871b1c31621e07980769beb1c6c38e8df4b10b13d4a8c53b98f224ee2c41c7830f021e1471458818dda2ea2c3fcb2f042a2eaa714ce231c561ba4714587d82c600c412a4e738e3639cac3cc7830f0a61e4c3dc6ed0dde387ac3cc7830f0a2aae71086eb1c4d27be3c087850f0e27bc55557ad8e3634625c8cb912f5a2e92c3bc6890e25493e0d8924eb0eb06dc0d896aeb0e71a2439e8712ad7b0f2c862840f05165af2c38c1c30c914bb618b92ecb0df5e9401b586d8ff60f0c1f693a2b0d70f9c21755cfa71e573c2fb58698d126192c33c4a130c56196250873d30c71bfcb5558618e7a1b6ac2fc0530161617639e95eeb0b7040c0f257fd8a865ff2b68c7a52da161663d486450fe1615e1ca8280afbb06f4bee58558f4e1cf436e58538afa114ac28c5d109093d1e0318f4686330c6419b4f4780ca01a47a341db8caa076ac27c06301e2613616580c4a367103416791b2a46348c4916584b8aee17b2c24c6ef1859606e3c2981aaaaf184caab51218f1e184489058478322010c07480990e4a5642c22c6010305545621e84d72a2a117abf6c04f2fd960f61eb831b073560d614c83b507621dec095960d0e2d443e02c910f028605fc1d94fadb07a60d47d65843823e048c2fc5841870a4cd2c1fc09105d66002c1ec1911f5960ee16c8242aee32d7c5ad86ed16b948d63ba97709bc7) (ReplayFast.packedGroup 6 0x3e047c281f7256208fc43d88b525f15b8e16d851b0a7e14cc29c87391f263e447c780f3321a18742a8524581e648a2103c2051f0607f47bf802d004e081c36b92452dc63e32103c2051f0607f47bf859d006a00b401399811f1a167c7c9854321e61fac0e1820728fa653c08759818a82129acbec2d71f2e0b2c7c29245040d56fe06180b5059201bc4d2844132fa1abc86182552b7e3e0c0188f7f059600fc7c288b11032232c246859d32fe3de42cf820721e63e4acbfc1bf02d565f605a938b32f700fccaf5979859e0b747c28f97021a14dc928511b8d6a446acbbc10924ed65d628e843d09ad65ce7ca82631f0912ee25d8f94adbf3e2c21d96deb2df09841348f8512563e52c9cc013307f09947c3401380264afe25c8f8c80274afc7c984c51f1664e47c08d671f2a2694081806b0d6a10ec295848f11a647048c188e3238a3e0c17580131ef206cc93b98010a7a3e447c799351f0a090607c875f2409004e7c08d671f2a1ad42628f8b08764afc7c9852b091e234c8c191c51f06234487c993900260d547c38f8904e209dc0da8f7f307e3e12009c241002620fac9ccd671f2a132c25c8f9132723e32ca4c2791f0d60fe1758091020601acc1f8f9130fa038a958c9a50d6a1acc7c692b11f2d52e62d58f92848b06ac03283552972470c8eb91dd00260912a5cc00d001e52e2883c75701f20b2417682e91f023e0cc8b8f7f238a441cc975521811207dca90564b85920b841718f811f1207dc1aa9503848a211ca8154f98eae592aa26cf7906e23e22922c0890dae3e3403486c71f2a039406780cb019a031c9228f3f020e040ccab8f911efa3e1428f875f05960a8c8bd81a332923e4a922c0e5007e22c440c91e1248a50ac7c25245821a3e44922851f0a463e3436b8f96a48b04247be810d1f22039406780cb1082232c01f86af01123a949228f8d289a24c4c9d859d002a207c43394f9017e0b5416b8f891f2e1b3c36a996f1ef2167c0aa8f9306a61fac956864f081665c632981dcb2df0dc40b597bb824e5eeaa7cc063233e245c7bc819d03423dec7c48371284549160868f91007e64ec3578211103220848cc8925248a3e0436b86cb1f2e3e543a986f10956636a922c1f305a608fa2dbc1051e7e00fc0868f9101ca032c75280c30a3a147c29085231f1e3e347c98f970b7a56dca7c86d706a649147c04207820a3cfc01f81091efa04347c880e5019a067ccb78f81040e147428f85b71f1e3e3412a95b706a61674458918702b5081e07281051e7e04347c881091efa65bc7c0819f007e022406780cd1d4a65c47c6820704aa0d4c458919f10320b544208f8902b60db41b9859d2ed565c60848f7d020a3cfc0cf808900c604347c880e528a2167c9168f931032476448b995105ae3e24104d2f11f2d081e07281051e7e04347c881091efa65bc7c08207041200d40678ea50b4e129a2dbcea50a3a147c2908f8f1f1a3e4c2db95b6b2df02240cf82d32672467c92683530a42148c7c38f891f263e5ccb6c41d25594a9e0b18f78851b0b2c1519231254e0a32c9fc59d0b3e64fa9b7c1ad0352068c7bc8f7b26de3df2cb5c2ed1d4a00c4095996b0efe5edc3d68254b2d700c417686cf324e0952cb4c8cb324e436c8618f8d0d5e124acb3c5bd1f2548e62909238b2cb12c47c859138ab2644c2918f90b2270b4432985591f221d5c2a899130e69658e0e187eb0e1a6586c6c8650a63f4c7c7c3595f9f0e09647bf595db22a3dfacadd11b32b31abc3a5595780d604140715955872e0602ca9c1a1059e245aca8c08905aa470ac1dc0b70a3e147429085231f1a3e3c7c98f97012656dcbfe983b1f0946168c28242a4b70b341698f8524b63e0aca7c5370fd6198c327594d847a50d68c2807c8897112ca1a594b9f0e0d9c7bc52bf80d6040c26281b71f1612e42658f8d1f2210ec28f84cf1f2a2694c9c854301c60b2417582ef1f064afc7c059498336067c0ce8f791ef616bc0928164b28f07040b258f59ace3e52c3ec1f1059a147c03480f90a8614f47c98f8f011661f47be81a30caa548448b86b511be3e5428f854d098e5152c3ec08b0a3e01a4c3e88d32382460c8e1823d035a06a41a98f7926de3deac3ec441099e123c35a8f94a6cf01a47c280f9007e22c440c88cb23324d9c7c082cd03e2647c11e8f9706a6150c29e8f931f1e51bc4ec81ad035216747bc94231ef54d9e7c280f9007e22c440c88cb0a364d9c35799031f2e150c29e8f931f1e022c4ec859d0b3e3de4c3e95d106e23dec7c481a731e94d9e9218f8f0a7a4d9c7cb59458206513c79f9943807e64eaca0c03f271564fe0b58f78adc743ccb714f498a563d247c9593d872e1022c9dc0f3116164e62628f8b08763e5c49587531f0a09b4b6f59379f0a64d613b8f86b26703e43af8550b2631c347cb592f85460bfac96c3671f0d4d9e9b38930adbf1ac4c6d94292dbe1bc2c95d76b1f1964a60d88f7cb24f0d847c3592580ce20e48c088dd002e136aabac0892ae9648e7c194211ef5645ec8f9916b243005ca8d591f81f2647616d96009e93149428f8f8f1f22024c7a454b78eaa1acc166991b001e52dac8dc2cd00ce20dc4858734b2331acc99f8f2eb22f3cfcc8ac2711f0d64460608f9112563e34c8a991732223e22c8bc1af034e3e4c2f98f7ab22b1d5433b84ef0a9e))) (q (ReplayFast.packedGroup 6 0xb347c282d91f120b6c7cb80b5059204440098ea50a863e4cae1971f08123dc4202835306523df4205841d0e161954bde8375241e3de2b8fc2db1f2e14f47c785411f1a11042a18f9305a63e0c16c8f89018604441cb83ad1ef6177cc6b9504ab870b6c3a18f96a4b70b6c7cb80130a6e496a2dac7e72e3d0f46164852100263a94ae1836323d23dec0b48111024e16042ce85b30b6a3e343bf83d11f1e177c4ec88cd11a2213c48495050c560e5c3e9840887a30f447c287091f2e0b6c12f8f8087a30b4416583d0b25306bc7d683631f1148e60d19238adc71acc16d823f10f623a445a96e2aa070b6c2cf86bb2a055bfe291852d0a523e447c68f8f012624daaf2c7d31efa067c1a980e5018e3e140098073021e3e1c1b08f8932f210341ee88af23b20964cc655658356019416b8819001a245c16c82cf33123e029b0c6af0dae24c47c652f3807e4afe12b8f7e86d70ca4094836aa5770b948f64d7584f65bfa11dd5650919081e8c194fa802735d47c882d7002614847c9820732523cfa009c0131e7e081e95d92be802735d47c882d7040e3e040098087000600347bd81b903763de47c495e526c1004e0098f7d1aea3e4416b823b1f2a64a47c9807d104623a4797c759231108ee0098f7d1aea3e4416b92bb1f1a081c7c08f2f1f2e12b47c5823b05b20b4c7c48f8303861c347c980771fee1954979423b9aea3e4416b823b040e3e040cd882e9e5f35d47c882d70476081c7c0819b1e5d004e6ba8f9105ae08ec1038f810336004c0d881b51e7e3dec7c4808705b220ba16bc0f301ee0b5a11dd2bb1f1a08eccc9c4b91e7d64d63868f82b2631534ac088e0847764d41038f8105b208ec7c49931332d64d695d8f8d040e3e040cd84b709563e547c5991900823e5c91498f58112022c9c18f82a577081c7c098f51ef206fc7c482d91aea3e440d98f7d01ee4aec79f851f100e1aec7cb8d751f2263d47bc81b31efa03dc28f81b91ef6021c0cd82071f02019c0df8f8905b2245c46f81c11f26195495d8f3f0a9a13bc062890901be0374357874b0fa6189c2ed85df1f1e48a4a8580411f154aee6ba8f910a3e63d47bc81b91ef6021c0cd82071f02019c0d98f7d01ee06fc7c482d92386470495d58f59aea3e4428f82071f02066ccc98f7d01ee63d42cf8f93038606f47c48f7b287a0b641aa808723494aee26784c51f2a4aec7c558f59aea3e44cc98f7d01ee147c1038f8100ce066cccd8f8903763dec04398f5326a470c8e08492b26b081c7c082cd1f0a35d47c899931efa147c07b9451326963d66ba8f9133263df428f80f728a23cfc10398f51f01666e6ba8f9133263df428f80f728a23cfc1038f8105b20914c7ac6b531e9664e6ba8f910a3e081c7c08013036206dc0da8f3f1ef63e4c7c480f30b3e2542c9ad9351e7d35d66ba84cb1e7d56661aa95d4a37f359c79f4d759aea45fe2648f949aeb081c7c0917f2b3203bc7be81b31ef206dc7c981b51f1266441aa86b50b3e35d400b91beab3345fc1038f81033612c47c686b52ab60b647c495993263461c03e591985b664628bfc0b7325245fc7c95929840e3e040cd81c103863de4a37d24d1f114e0e3868f8ea2ff14accc84207b312081c30fc0f501e20b5e7be99391e7d081ecce819b1f0e099413382591e7e3e547bf80633336664c4108f93111a081c7c482cf28de3e3c16b8f7903663df420695dd330e0f46c988f8285af3e1c13282071f120b3c79f999b104222341338f9533263e4c8ec8063325209647bf999d109a210416b917f1f2e3df40d883d1287a0bf4acd82a31f1a436c7c14207b33a2104c94819b037e06ecacc8f79287a3e3416b81571f2e081ca2243d1833606cc0d881b527063de47bd943d1f120f441e58157010e05dc30f91c2ab33066c0df81bb03863de4a1e95991f25667640c999b32f5661e1689986b3376624cccc0f100f964a6c828f7f325266229c1c1b303624e0ac94d83f1e7e00fc1a980f11162206442099971f0e099c1b38f951ef24a6c8bf99291ef5665e0df81bb27074e0c7bc5995b24e3e22cc9c1c1038606dc7bc917f1ef966462588f8cb31f65947c659738b3e124a16bd973036a0b5c7be597bb07e3cfacb9d83f32f6021c7bd81b132e63df2cbdcf3f1f120b74cb98f7d036206dc7bd8f930a5e663c01f8f7f04ae65ec0788f84b31f06dc7c9852f05ba01940cd919d01e26626cc58f84b2e745fcc6dd8ed1f290b5ec1f81c31f2614bc0dd8f7b010e066c79f80ef31b60b4416b9972a2ff662c8bf5383a3363dea8bfd98f1f2e3cfc0778f890336037c06e8f85059e1034918835322fe46d43e988b3111a4e0c8d78397054243743a58f830dae0e647c6963d1ef666240de8f92a4633cfc7c4840d059e03bcc828f7f007e48c41518f8321b6430c7c686af0e1a4e2c7c7598f9e7e03bc7c4998b1f0a1d544ab8889320a4764cc6d22d1efd662e12f8f86a2ff03bc206917f07b96626077819b0b3e14acaf682cf04ae3e12cc3c755060165ee043819b32f648a2c6dd473330e3e3216bc0dd1e7e02d416b82dd05a23e0c7c48f85040a06fc0dd81c31ef23deca1e8f9304ae3dfc01f88b12536206441083531082249412a959b0d5e3e3425598db0de212c43a98f90b30f021c91499858082660e2558f8aa56301c44d280e3287e0b2417682e31f06) (q (ReplayFast.packedGroup 6 0x94009883501c603940e88f890db23e040928f7b025213640888033094e1abcac299611f254d3643b8f970db23e0435d982490ef4d3441a874b1d4a004c0928127025207447c488771f1e4d343579353304a3e3243bc7090e1a21dc3bf582580560094009883501c603940e88f890db23e040928f7b09b2044429295851f264b540ce8f7d3272201c79f52d5810e469c1a992d4ab0b019c04381a9234e03141a9885308120e5ca82534d80560094009883501c603940e88f890db23e0403381251ef6021c094812709b200cc75287d30fce1fac3bf8f9303521c247c785270bbe031441c890911ba18ac2ce868909b666042208f8c90ef1f9c1ba95c8906b20d40e88f890db20494094801305ae24b47c885350a6217fc43b8f3f01e203bc7c28f7d084246da43bcf7b05ae3e442988f8f0a6a3e4c2ef85331f2e64e47be80f51f0a21dc13d86de90ef3e0416b8f910a663e3435d8b94906b07447c488351f0e0d8c7d648358a361b647c08067024a3dec04384d9106e470c41c9183238223742df8f97106a14e47c686bb3242146c2474835824a3dec04384d90a361b647c08067107223742df8f8f1f2e146c04384d900ce20e446e91c3238220d42ef8f930a7e3e3435d8441091d20d628d84db088210f4cc18f8c8b7f146c2a085430a7a3e347c998251f1d074636c8f8100ce04947bd808709b2069c0e8892d0b7e146c2a085430a7a20e47c68f931f1e2374c1245bf83a224b40928f7b034e1b647c080870252049c26c80131d4a20d435793531f1a21dc7c185bf0e1a3e4c7c7852b0bbe649243bc4d903ee4d322dfc70b0e1a1cf43bf87ad31b216fa41ac1d1125a04947bd86d91f0204a409380332b0a20d4c9a8f8e906b00cc0e8887729563e3449681251ef6021c26c81a70db23e0403381270252561441c88dd0882019c0098ea509b6176c2df877f0e1620d22dfc7e50b7e194243bc1d1125a04947bd808709b2069c36c8f8100ce00cc09381292b0a20e446e887710a604447528f93331e3e3c2ef950507323e0c385877f09b611047c685c13301663e7bd993580ce1c3441ac8351f05561675295851f2614ac2938f8d1f1e63e6cc0870931f1561675294ab1f1a56142928f8ea95716f4cc0487783a224b40928f7b034e1b647c08067010e04a409384d91d4a0314a558f9310ee147c28e8f8d1f1e16f49a995b690ef049c09481d1024a3dec0d3808709b21b647c08067125a031428d94ab1f2621dc75299651f1a14947c795850d5e4714c9a55858e961c243f2877ea9571484295998e925b0094015801301ca0b5c07185371f2107460928f7b034e1b647c084d90222009401580131f2e561407282d701c63e4429985351f1a3e4c35d87d503a224b4a5541d185ae3e4429a8f930a623e3c2ef80b710a624240ba86270ca6074487e8f7cab0b3e5c0928f7b034e1b647c08067010e1364b8f994123864704ac2859d0b663e3435d9535aa6a1252ac2c1251ef6021c26c81a70db23e0403399411072237441b890b2b0a3e4cccb86bb0d663e347ca95b709663e3c2568f910bbe572c7c559978faa1364a555585b28200cc9998f8d2e961b647c086bb024a3dec04384d9034e5612ca0c127024a14bc29685291f263e347c791132b6d5c7e009971f0f5a1ebc0b4571f8252049c75289aa8db364b436c52598a5a65bc79f990304c620343588f948db304a409380311d4a095492c8f8d0da31b4436c877ea4b33a940948127006209542da8f970d5e04947bd84d932825c7c29682d71f2214c429a8f8f1f2611042ef9259091d5c7ec1f971f1e7d65067528129024e00c412a85b51f2e0094015801301c6650479f996f020e3e42ca0c02b004a004c07180e50252049c0188255024a3dec26c971eb0a33e5412e8f7eafc7518cc81571f9d4a16d47cb852d0d5e021c7d6880c89b300c475282c909b25c7c7cb994104aa5f8c7bc8127025216d2bf1c02b05920094009971f1f2e00c426c994104aa1cfc071873d2fc63e3405f811130a20204c6ec0132b36055c7c9859d0c9e199c331998b021d614616480132e3e3e5c01884d93282095439f86c70e7a1abcbf18f8d018602d4019801f109643e446a881f091e65cc2498009088210ec7c9859d11623e3c7c586510c9e3cfc2f785f30bda6374c2859959f22041ccc6c07d1e7d650626c998b1f0a0b3ccca4d759f1a095412b86af1aea3dfcca08f3eafc7136475297e31f1e65e4b8f8f96b2f300cc01894450dae1c241949978ae3f5c7c26c57e389b25f8ccca832909b200cc75282dd05aa3e5c7c186d70e1665e6bdb9980b1af0eb47bd5273804a00ac0839272afc7134c26c82c900620954a22937cae3f0b44cc455c3aa0a3e3a367c15d21f627622dac6cf2fc513667c082d31f060b647c485b5075a00cc0158025003e5c9cae182db1f2e00c40098ea50e1613647c988550b0259442df812e90ab1faccb185850ca113667c082d31f060b6c7cb870d1f1e0b647c485b5075a3dec1cb802524b63e4406181110bbe541442a88dd09b613642209455278f12ac7c645b59f020b347c2801300560b24ae199571e7e0b647c4802528ce3df4071925b1f220b4c7c182db1f2e030c05a803300623a94893870b061a0ffc9e383292f6e1fac2da873d1f2604a4cc08f7930323e32ae1c0251f02496c7c882d31f06) (ReplayFast.packedGroup 6 0x545c2a78f8f09de53f24d5c2d703a23de40d68521332600cc36c84a70b3a1cee0e88f7909b204440ab873b119d22d61d68f8290ff13648618f83011248a236cc4cd06a607447bc803101c2146c29f85330a8209547c98f911f2e3e040d682d709723cfcc8c84b71f2913360e88f7900ca1364266851b0a7e14e429985411f263e3c7c88f97035a022c16b883911d212ac25b8f8b1f2a1d4c90244cd8db243e440f84b91e7e21fc7c084cd1f0a12ac9c08f8a8b833a9429199791f2d133601580131d4a133417089372dfe17047c8487f89723cfc36c90f9103e21248c184d910ee21fc7c280b7099921fe26c8835906a22c243bd37f106b001c11e46d983a23de401980131d4a20d47c48877016603040d6819f034a3e4c7be8f7b025604b436c8f810b56129c43f93531f22513c7cb84b325623e5243fc4cd1f0a136401980131d4a129c357935304863e5c43d875711d222d42a887390ca6641a43bc1d11ef204440aa483583a23de408881ab02a913360e88f7900ca13640888033106a0b8417182df1f023e247c181ab011213348e182d732c9211e42394fa906b07447bc84d902220094015801301c6655c07281091e7e3df40cf8155234a1cee87c800315151b660e88f7900663a940d6819f034a3e4c7be8f7b271204ac36885ab094d1b06cc58f808b8314747cb99791f1d133642291dd02ba4b24a7d44bb90a247740fb84b586aa08f20e8c4d9022200cc7528125024e04a47bd808703a21b0425a8f9705ca0bc417582ef1f0a3e247c18f810c3e0e64033971f09763e34a558f9331f23e3ca828527232d12ee0e884b51f2e0bbc7c084bb05d63e0c0fb84d9019a0b947c2823f0d6a3e541788f8924ba3e1c1a981251ef60e6430f81270772004c0b482731efe0b04151887f1896102c206932903d63df225dc1d1096a3e5c1778f81024a3dec1788f8905d63e0c1cc81f709b24d2a25ac1d1096a3e1416f82e11f063e0425d8873099a1abc8e244cd897621cc0e884b51f0a0b847c082df1f0607dc6b981d1096a3e141708f8100ce1b040928f7b010e136425d994110620b5c7c882e31f120b7c7c18399024e0ee439380e10066129c889939509663e4c7ca87d50d66369225dc1251ef6074425a8f8505c63e2416f8f8307320b847c081f709b24d0a25ac4bb1f1a12d47c081d101c200cc12785b3094d12ee25a8f8109763cfc03181251ef607441768f8905ce3e0c1cc861f0d82033404384d9002614b441b888d099a102c20681e31ef9133630f887f330e614225dc1251ef6074425a8f8105da3e241738f8307323e24c9c8f7d081a187c43f825b1efd12d630f86c1024a3dec04384b51f2614bc2668f3f0d923e342e086b30975170630f85c08d93187c35d85c1aaa66572266c6c100ce04947bd808709b2470c8e088372306004c2668f8d0d76546c8d3801706a612542ce8168899b1b040928f7b010e1364914991900823e542568f8a896b136400984cd0a4614b4ca08f911f1a1abc2de84a9096a3e2c79f938110324664121835302d11336033861f0d8207440928f7b010e04a409384d9006620dc44691830b823e243648f3f32723df44ab87550eae3e542668f908d931b040928f7b010e13640e880e10066004c3648f8d0d76469c1a992d28d9316f425386af105d170607080cd05d23e0c0fb951b0b823e32360c1d101c203340928f7b0252049c26c8033004a00ac05980c1035206740d38f931efa3e24879993905da3e5c79f8f810b8258047c645c180263a9495885bd1f2a1b0425341d1824a3dec09481270066009401580131d4a1b647c0883501c6039443b8f9713563e3c96a8f8d03a23df408599771f0a17040d48f930b7a129cc8886c11f2917060158025002620d407181d11efa513c43b8f9732ee3e143ab852301ca1b647c081251ef6021c2e0991a83a34b547c688771f2e00ac0128013106a038c07286d90b82074429785232dfe65047c98f911f0a1a242de84b332266154b3c948083a304947bd819d0b8221dc7cb802b004a004c41a80e301ca1b647c08067010e136441b890b03a21cea2e0d2d51f1a26ac7c786af0b6656da0e8c1251ef6067404384d900560094009883501c6039436c8f8100ce20e447492d51f1a26ac7c788771f2e049c0e886af0d661ca4adb8f95222612cc7c991891f21074636c8f8100ce04947bd808709b200ac0128013106a038c072883712164b547c689ab1f1e21dc7cb81d11f1204a409380331d4a55d47c1870f0e6a1dfc69985c11f2a1b2425352d590ee3e5c0158025002620d407180e503a23e2436c8f8100ce04947bd808709b2044435d852d304a3df40ce80c5106e4b548d393932302214c4858f9306a6005c24a873b0c421f4cc9e8176935721dc7cb802b004a004c41a80e301ca1b647c08067024a3dec04384d90a524d343e989ab1f1a1aecc128f7d033a20dc485873ab04b0394ac2d9392c023cfa4d5d34d106a04a409380331d4a561425387a7135556169a687d310ee3e5c294802b004a004c41a80e301ca1b647c08067024a3dec043812709b216748898f930352177c06289090c554d3643b8f970a5200ac0128013106a038c07281d11f121b647c08067024a3dec043812709b204449a68f8d2b0a057c88984091f260e5c0d491972a0956169a68f8d10ee3e5c29484d30056))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c7c988d5082d0a460038f9703a23de40d28087049e3e3403284d91f0a187c366883911aa0a4429e85431f1e3e4c20bc4410b3e1232148cf850c3e07447bc81a509b2021c03286cd1072243441891c7018a3e042df8f8706aa3e241a984bb000e3e5c0b697ef0066007c012802b00263a9436c8f930e6a3e0c36380c51f0207dc1278f8d03a23de42cf80071f2e069426c803300263a943e987e30c5618a42ed85df1f1e13b4148839707fe107c20b8f7d0fa219542828f908e6b093c7c681d11ef23a94009816d2fde001c7cb8f85097616fc1a980c51f020d547c48f870db23e4c2cf861f034a136404380650d9a20e44868831109e044439a87d30c56177c9c147358026102438683972b851b6601580250066007c01887eb255a52f420484172e4e594442a83b68d9b07447bc80c51f0216fc1aa8f8906a63e1425d80071f2e05b41278f8d0066007c012802b002614ac2928f931f1e1fac364c70d0d8f1024b9395c88b7f3e1425d80c51f02093c7c681d11ef20094015801307ba3e242df851b0a3e3d24071944f1e7e24cc7be45bf9f0a0f747c4861f000e3e5c0e88f79034a021c1278f8d09b204448eb859f09b74bc47c943dd8976187c0038f97018a3e040e88f79034a021c1278f8d00ca1364012802b00261b1c418883712a21b3446c88b30b3a167c7c18f930b7e038c3868f8f0882136c2ed978d0c921f4c33383dd081a3df2363c24f1f1a07447bc80250056004c28d851f01c63e44083944f1e7e56347be44bb8c3e001c7cb80c51f0207447bc81a5049e3e3426c811100260bc41758f891f060d541cc84bb0d9a05dc295851f0bb63e4c7c887450cc647aa003c0c51f0207447bc81a5049e3e3426c86bb0a5a001c3638f850c3e1b641aa8d731f111b1e00380e1049e3e340628f810d7607447bc81a50222004c16f82e31f063e240fb964b07320d54a81859d129e1b647c9887305ae213c7c895a502ed001e1278f8d018a3e0435d81d11ef20444012802b00261b1c00380e505ae187c26680e31f223e141aa85350a623e247c38f931f1e10749658946800f093c7c6852d018a3e040e88f79034a021c03284d9106e460c39a8f850d92546c79f800723391cd60e88f79018a3e047c3824f1f1a14b40d284d9010e019441b91830d7609aca8e8f7e8db3093c7c6852d03a23de40d284d9010e03147c086bb234d1b1e1278f8d0a5a03147c086bb03a23de40d2808709b20d4c8d384cd849e3e340e88f7902220094015801301ca0b5c0718f910a6a14c47c993851f1d03161278f8d03a23de40888025005600c400984cd018a039416b861f1f223e141709251257649c412a85311f2e3e4c1a982631f1e3e543589384818b05b426686c703a23de40d28087049e3e3426c80c51f2e3e1c13382651f2a3cfc358880c818b021c0e88f79034a1364032816d099a1b1c06290f9022200c4177825506a60552363c24f1f1a07447bc8025005600c4009851b0a5a14ac28f8f971f263e44177980124e209540718329020e04bc79f85850b025794bc645c18fd65e32266c16d03a2093c2e098ed099917063638f9102da170417686d903a23de40d28087049e3e3403284d90222009401580130a6e038ccca81071032210448b852b31ba1fac7c946c784a2662c7c2816d0b820bb436c86af03a23de40d28087049e3e3403284d90a3e496441b88391f2e223446a86c71f2a1d7ccb983011f26102c95646d9849e074430f892d1f0a098c26645c18b82636a366c24f1f1a07447bc8087034a044426c91d70b3e3e4c032883711660e64949937b081649fc7be45c182da093c7c681d11ef2009401580130dce1334177892d0b82146c28f80e31f22513ccca810d020e3df440c8f851082466c1a992308b830744127816d0dce1334177892d0d5e07447bc81a5010e093c7c684d91f0e09944068f3e899b5fbcc7086db0ef204ba127c1d11ef2019426c8ea5099a1b6435785c10d9a3e0436b86cb1f2e3e544178f7b010e06941278837111a242c39a8f8933163e143aa998707a61ce239ac1d11ef201942e08ea50db21b347c0882f1ef6069426c8087049e20dc48586cb1f2a1b5c7cb86af002634cc39a424f8db21b347c0824f004a00ac00980e505ae038c2998f90905f04ac09686d08d9b1b3479f86d90d5e13341a981d11ef20d544178f891f0e02cc0cf81a51efa3dec20f94211f0650d48e2482f805607447bc84cd06aa3e2426c86d90d5e17043668f3f1ae60d4c0098f87105e3e1420e89371f220b5caba8da51f0520be3668f3f0b821b6435784d90c3e4cfc4174da5a8423dec043882e9ae70b8c1748f851f06187caba46cd899a07447bc8d731896004c36c85c103a23de4c9c8f7d033e36949398f9105ae1abc7528f8704ee09c413e8f851efe3e54aa994b7010e3e5c7bd86d30d9a44d26d2c6af05c6093c1748f851f023e0c30f95209ae73e241aa8c4bb07e3e022e0d9930b8202dc03e45c180e6030428d84cd06a607447bc8111004a2064420919902ae16742588f910a3a148c290983b1f1e3e5c7c985c11f020d546258f891f0e65b40874c4b8db21abc26681d11ef200940098355238a3e24a1f8f82935707447bc80250056004c4d546d98db265924d5d30d021a3e2492883551f011b6601986d9094e26aca5c42098eae0822545c04105ae) (q (ReplayFast.packedGroup 6 0x57442188d90a0907a61ee8f8102ee3e4c1278f8d002616740f482d70c3e0a447c88f8501c2198c4d582e505be19247cb8f830d7653ecab0850483d3093c7c681d11ef216741ee8f8102ee3e4c0038f7b004a00ac121819f03563df47c499390cce16fc79f8f9703d24e1c7c8991f1f0a518c210951083d3199c06680e128fa0fbc0f4424387ba3e041278f8d0d923e2412182e305d20bc47c28f831f2e02240fb973a8487167412198f509763e5a121c1d11ef20f747c0824306a61b247c4824f1f1a019426c91c323b21b1c1ee8f81000e3dec0e88f7900ca1364018957523023e0c0f883ad283e50847bf945f0542102c8be8f848d8f1ad403e862ba37e3e52121c6c91f1216740bb8f93048618ac7cb98f50a861faccac86c68d93093c7c681d11ef216741ee8f8100ca13641aa862b1f2e63d48e191d923ba1b1c35a8f952baa20d43618f7e8d8f13641ee91a71f011b0e13a8f3e8c57090c1ee8f81049e3e3426c86bb234e12ee1278f8d07ba3e0435d872702ee3e4c0038f7b004a00ac0098089011626a47c18f8f0a7617cc071978d0e1e59ba121c3dd1f0205dc7c980071ef6093c7c6801301c2090c044808b1f063e3c17585f31f2e194438786bb2cde26a2121c3dd1f0207447bc806509b2470c8ee82431f2e0bac92e8f828487093c7c684d90d76090a1eec1771f260f741738f83011213641708f850c3e07447bc806505da3e240d5883911ba141448b886101c2044400984bb1efa103446781ab0b3a65c43244505800e3dec1278f8d0bb617cc4a98f8e89770f74066817725063e4a1eec1771f26001c7bd812d025607447bc84d902220094015803100263a9414884bb07ba3e5c2da98f50a860954071835323ae067c0d58f7d1f121faccb5978d0c9e05fc0f0840487bb0f742828f3f049e3e34cc5990289770f740bb8f930522001c7bd812d025607447bc84d9022200c475284bb1e7e64e47be819f0a0a3e5c2da98f504aa0d4c8d24505849e65bc7c644bb849e3e340e88f790b3a0f740bb8f930522001c7bd84d9022200c428284bb033e06ac7be8f890cce16047c785bf1f2e18ac06786c30c8e05fc7b899028d8705dc7c98667000e3dec096812b0062004c75287e90efe1b0c12a95ef03d51b0e7cb824f1f1a0f740bb8f93052200c43618f95324e24ac6ba8f848c5716741278f8d0b7e3e5c012802b2fc516fe2a1990a8b0314ecc59450582ee3e4c0038f7b0066004c04580031f1e22c429d85f309da208c32484ef11d21336329854c897701948d2883924520d4c46a800904aa1abc49843dd82ee3e4c14880071ef607447bc806509b2009401580131f224e1c29a8f7d01c6067c0838f3f0e76167433186490be63e3c045891710326652148c0250056004c07282d701c614d47c8417782ee3e04148861f33110a460038f7b0c1e0a441ee8353006205dc7c082ed04aa3a94096812b0b6a105c7c180890d5e07447bc81ad049e3e3403284d910722354cb94417a84247e43fd94e887bb05dc7c0829105da07447bc81ad049e3e342cf80071ef604b409584d9022200c4752883f109623541ee91d70112022c0088f831f1e125435782550e1e0dcc3bf43dd849e3e3430f892d099a3e1420b8f96852305dc7c0824f1f1a0094015801305220f7407282d70c3e3e447c292bb05c23e5c26684178d62098c7ca43dd9f120f741278f8d022207447bc8291107e212c46a884502ee3e040d6859f000e3dec095806509b200c48eb995100223e0c24a82e70d5e63d412a8f9706f64fb43d587d515710f76148824f1f1a04440e88f79107e212c46a81771f0206b42cf84d904be3e14246861f0022475a148c1771f0207447bc81ad049e3e342cf84d906a6662c7c28f870c3e099412c8f3f1efe00fc458882310fe48a446a86af2ab905de1488f7d07ba3e141278f8d02ee3e5c35d81d11ef213647c384bb01de105a25dc1ad0b3e0312148c3dd1f0a093c7c681771f2e1aec28281d11ef2004c25d8291099a0d4c1aa931f1f1114161278f8d03a23de408882df05c63e0c7c48355108e20fa25dc1771f2e0f747c2824f1f1a07447bc8111072e12ec1718f8906aa48f4940883e89770f747c28109049e3e340bb8f970d7607447bc8013052213341aa8f891f0e10740f14177b1ea0f747c282e5125a05da20bc2771e7d0f7630f829183a23de40d6824f1f1a167c26c80c50d763e5cc7a817783a23de426c81ad049e3e342cf8111119d03169c9953d0929001e1278f8d03a23de403284d9010e06940628f810a0a3e14148861f0d5e001c7c9859f0a5620e446a9534800f0f747c4802b0a0a3e1425d80250026187c20b80e3000e3e5c0628f8103a205b41278f8d1ef200cc00f87eb02ee149428f8f491f1e513c79f8f7d12660d4c3644177800e3e5c1ee8f890fd600ac2828f8509760094009861f082e038c0e88f79034a021c0b6806509b20444019801f1062213c2df835308120e5cb938177025e176c2c0978c8b7f021c0628f8103a23de40d285051f0a187c14886af09b2469a1eec5051f0a03147c081d11ef20d541ee4505800e3e5c0628f8103a23de40d28087049e3e3426c8111004a00ac00982e5125a105c071810d1f22147c7c39473234a3e4c1a9835532da3e2220bc0071f2e07447bc81a5010e093c7c6806509b2146c29e85431072) (ReplayFast.packedGroup 6 0x3e344958f970db2150c29e82551f263e3c1a986c93296167c36789d9000a2354411993a848b130479f8f9503a2187c003801309b23e3436b853f0a7212947cb8f931f1e0944125816b048a1b1a26cc1d112561cfc7cb42d7b25209160d68f7883d30104a8b41d19f0a091436081d1134a004c35986b51f2e3e3417292ae83a3130479f81e900da01bc0388f7903a23e047c682d7101a294c1aa8f891f0e09ac7bf81f1007e22c440c88cb2332136411f8f97018665b4cb98f92901b07a42608f3f00de3e040e88353101a3dfc1358f8685af130479f81e900e201bc7c0806d03a21b9caf582d706a61ebc1be826b1efe2036c57803f24810b5e7c381e905ae01c403786e72bd61b7c7c6806d1ef20364003801332da10747c983ff080e14accb9993f035a1f4c3f388d106221b84484826b077e55f4314834f0ca604f216bc4c11e7e01bc7c0806d03a23de47c481ab249907a636082d71f2e130479f801305b6203492b8f8303d247148cc8819105e3e342968806905f130479f99851161203616d89a509823cfc00980e10a3620344038f8d126e14fc29c8f911f263e3c3a9990d2dc606a40d781f71ef63e247c183ad28be07c47bf480d898207a216bc9a509823cfc009815d05ca3e4407182d70a8214f47c68f8f2486235441187e989826632361c2d123851306c9b99151ace3e543f48f97134a01ac3618f91020e004c260853301c63dfc6258d671f2a1d54164861f32723df435981f1047e44248ee82a311123e0c4ab82e91f111fa66b38f95134a01ac3618f91020e004c260853301c6187c17999391efa0bac1788f89081a6454b1e473586aa4a9a260c6c31f22041c6b38f95134a64e47be806b00263e3439a84c11f2e14dc07182ef05d60bc47c08f831f1247148ee88892bba6572260cf8d0d863e446b38f950eaa645426096de8e6b041c6b38f95134a01ac00986b50d623e047cb82ef23d91b0e6258d671f2a001c00987351ef21b0c39d92551f191cee166851f0d6a64cc47191c123ba4bf239ac2cd0c3e359c7ca99391efa067c25c8f8d0a3e378a361d9391efa001c32a862ba3463e4a25dc51f2571090e7c68f8104863dfc39a8f97323e24ac3154243859a01a416b851b000e004cc8b8f970a7a150c7c78f9301161104121955b106e245c8e186b5230620648e08f95091a64fc1a988350d85090e0038013034606b47be8f793272090c79f89d911a623548c18823097620d239ac2f301c2004cc3e93671e7d1b667cb853d1f1e150c7c9808b00d20b5c28d81fd040a3dfc7c182cb0db220dc441942a8db31b249b746cd9f0a1d7c30f86cd03fa08147bf93571f051b3629c8f8f0a7e3e4c2a08f970c3e001c12a86c90d8e65ea364c1ad035e5132363c06301160b4428d94f92452515401c844521e9193625585ab1f1656dc25b80411f1e3e54cc58f850ebe545a325d3231f25141607288b089b34664465951b002e50a225dc35302c50f762a382cd0c3e018c357933f122e643c29182df9f2a1b147cb42918e1a022c7c7424fa8d63dea122d9491f29090e0038013040f16740b241e99e7e07460778f7d0c3e3e1416b8f9100263e1c21491b682bb043495d412d9efa3cfc05b80c101860574037812d1f023e147c381d11f1265b41a9887883a302dc060806f02ef49347c0415d82ee004c0ae82e524e105de04989a51f1e3e5429284b31f1904b609680b70182001c009806f00e23e047c689332b1a14941a98f891f1e01f495687eb103e102cb06840910ce50f47bd839703ba194c0bb415d9efa3cfc7c2812d0a36004c071815d1f0207447c492312bca198c1a98f7d081a3cfc09680c10a36004c752864f0c9a07a42ce8f7b02b6212445992931f061c2ca71835f1f0d07a628d95c51f1e14947c686d70e9507467be8f3f02ba3e0428d87eb0cc60744ae28f8f0a4a3e3436b92de83a3004c3f5812d287a3dec0bb8397324e10220aec12d016e03040618013126656341a98f890fd64ab4204840b072e0574a1e8f7b02ee194c0ee92f110ce1abcc0541778fd6030428d864f2bb616742ed9225126905760038ea5075658347c785251f1a4bc49b49352825b0bbc1788f812b1a3e22003cea5049e3e340038f7b025604b40ae852d0a56149428f8f971f263e3c7c887090efe1f9433195c482bb05740bb8f93040e3e5cc7a829103d207447bc84d90222090c7be819f119d090e0ae81771f260a44c9c8f3f04862354411807c8487093c7c683dd1f0200ac01282071f2e05dc7c997fd1f0a64e479f8f990d5e07447bc84d900ca07a40ae829131ea20cc4ec99091f1d081e0ae81771f26093c7c683dd1f021aec14881e903a23de426c80c5033e56147be415d83d20f747c0824f1f1a07447bc84d90486057425d8f970d7609147c482e305d23e147c19107238a3e4443d88d528ee34947c7864b1f15057607081e907ba3e040bb8f93049e3e340e88f79022202cc16b861f1f223e144d582e505be05747cb8f8310921aec10344bb83d20f747c081d11ef2136408882f105d63e247c181ab06aa4992121c1e907ba3e040bb8f93000e3dec0e88f7909b204442f98f8f0116090c25d8f9705e23e240d592488977001c7bd81771f2617cc7c785db03d20f747c0824f1f1a1aeca3f424381c207a40bb8f9303a23de408880b305ae187c7c88f851356))) (q (ReplayFast.packedGroup 6 0x9147c5835f007200fc7bf83db83fa01e406680c9018e130479f800704aa1abc01b97c9088a3e3c8dd8f8c86bf005c7bc8f890356130479f806300f20394062891710320d7a122c4c11e7e01041af40c59f12005c7bc8003001e03147bf835f1032466425a99051f01031617980171ef23e240d5807901ca130479f8211048a3df4a2783db1f020d54062828309863e2a1edc0791f1207441228f7d289e130479f80891f06004400180e521861abc7c382671f2a1d7c45888191042232c46b888d124a4d8418086f31f2e1ce4b428a58848b130479f80871ef6022c7c7800d002e3de40d5807901ca001c009840d245a206440f81812c1a22b44208867072e3e4c49a81dd0c2e0f6a0e8cf8903a209147c043d18cce16021afc4c11e7e0b5e2828078852305548c3922c848b0914006800306a6005c7bc81ab00f203942608f3f290e22c2122c353002e3de40d5807901ca130479f8063122e470c40c884505220914c438f8a8523005c7bc807901ca130479f8063000e004c7c8944f021a3df47c2919b26f665547bd4245802e3de40d584c11e7e01e407280c9018e001c7528f8706be0da41038f7f007e48a2103c1fd0895074600b8f791f1206ac03c80e50982493479f40c58082621c9148819001e466411e4017852203148cc8079002e18ac07280cf019a130479f8ea503a20d4c3d882071f020c3c92e82451f060c9416b82db05b23e5c7c4870b07ea1dfccad85b91f190b5e1038f81018a46640e8835324ba3e0c03c8017061e091431587b1052204247be80e509823cfc0319339047a3dfc007826b122e57cc0ce98d6852301e400b810d1f2218ac28f852132ce3e32122c2071f0203148cc81d106a649747c1890500f2005c0848f7d021a3e44315859d01ca130479f945f1efe07c499c95d50b6e02fc16d8f891f2e5ee43f587d31f26195431441d1802e1b0431584db018a232c03c801702123df40868f910c56167407284c11e7e001c28f947513b23e5c7c7870d1f060b4caf681a30c95031600b86c1103201e400b81091efa04347c8862b0b3a16cc2d78f8d1f26147c0d180c505b23e1c1e88f88802f18ac26d8f85040e3e04166862b0b3a074440c88cb23320914252823f002e1242122c62b0b3a074440c88cb1f0a081c7c082cd098201e48cc80071f22043c28f848d002e08f4121c35325090746003801302c63e141038f810c5616741a9916f059a130479f80790a5603140d18f7d289e64ec43b8009268a21ea062c07901ca130479f8063018a12940e88f90840f001c009992d02c507464198003327501e603c8f8d09b2074429f82d71f25074603c8f8d03a209147c084d9040e3de40d58f890486004c0d28f7b011e01c40d68f9321e63e5c9588f9505223e443ab943f1f060b3430f853310422234c978f8704e63dfa315c00700260592299c4c11e7e074430f807c89b716cc7c644d985223e4412180791f1a01c40e882451f020b342608f3f0c3e001c00984db1f0613647c58041310e48a440c808b001e46647c7823d0a720d4ca1f87351f11136626d8f830122090c03c8f8d00e207441228f81059a130479f861f00c6004c26c91c301163e3c29c80e305d63e5c29986af267d14ce03c8f8d048a3e0425689a90d663e5226dc24303a209147c082cd09823cfc30f80630112470c26cc4c11e7e0a447c891d9310e3e2c03c93c687bb067c7be429180f26642121c0791f1a090c7c9852132c9090e03c8f8d095616ac7c5996509823cfc02080c100f23e340e882451f021474c9d8f8f10320f74adb420780f23e34003801324a901e60038013040e030403c420784863e442608f3f03a2187c1228f81059a1294403407980f2081c03c806d09b214941488f8e89b3090c7c881d1048a3e04166861f018a129635a917e8523090c7c88013235a090c7c881d1048a3e0416684c11e7e187cb008f9722fe0bac35a8f83238a21ec8cc88d510321244004937e80f3090c7c881d1048a3e0416684c11e7e187c7bc80790d5e0a447cb88070a563e4c941812c8523130479f81d1048a3e04166861f2c0101e60e882451f020b342608f3f0c3e018c1488f970d7614b44d480788523090c7c881d1048a3e0416684c11e7e45fc35a91bb1f1e1c347c191c5233220649c084bd1f15090e24381d1048a3e0416684c11e7e187c009991f0486147c7cb88070d5e12947c1809105d6038c0368f7909b20a4425944d98356136c7c444a5848a3e042608f3f03a20b3428f861f100e1abcc8f8f97090e090c00384a51f120bc426c84db1ef24cac0478f7b035218aa26dc1ad09b513661228f810112147c2608f3f03a20b3430f84b380c64b32252c2451f0207dc044851f09823cfc0e882cd0c3e018c0038013094a470c41991dd0b3a08f41aa81651ef1129628f84c11e7e07441228f81059a001c00981ab1ef2129411e887b233220649bf800902ca16749a244a583563de41a98fac848b09141738f8305de3e5c0e8861f31da3e543aa990526ae3dfa122c06f002609147c891ad1f1e12cc2528f8c896709147c8806f002614cc07189a509663e52252c2451f2201bc00984a51f2614d407189a522fd12961228f9100de45fc0e884c11e7e004c4d280e30a6e3e5c35882d123760b5e16b8f86848b01bc0e882f309823cfc00998ed1f2a269407182450d9a) (q (ReplayFast.packedGroup 6 0x2e4426985b92a8a18ac0eb861f06f61ebc3c485bb27da176410285810b3611c423b807902da19349db864b172d16063e785808c9716e4aa28b99040a075c315809306ee01bc2dd97e7172a0934b35894121a6595c5cd94a10a76038c325830f085d08160eb862b0b7255140b6809309a60ddc03785bb2fce1f143e387fb040a007c01983292f6e34dc1bd85d917221e242cd847108ee193403c93b70d8501e603c86c7976a1c745b746c397261b0638d8b9680f323fc4a287b700f21a2e38e8dfc8c9b2e0c5c28b8b16ca152c48742058c5616e4aa2837700de16ec450832528324fb410285d90b3611e4be441d78c5616e4aa2837700de16ecbf380df0362192c8d584310f8a1f1c0eb8187064a50649f682050bb2581423c859a8c971f343e783bb030e075e01983292f6e13b40eb85d88c57200431580df037a06c421887cf077619e40c380330ab613b2315c8010306061419483bb06f610c4217876b0cda4cf2314c1bd2edd187e1928e348b730ddc03785b9036209341318f7510ea060c0c28033077610bc40081e521fa03f427684c30a3116fe87e864e8b771dd43be837a8b730ddc131842c8b6f1ffcaa296db04c610ba2c0c431249e10ba299c2d32ae914163c3980289b70a74a6a931c89b303d48bd44c188b23f3225ace670e3639b2259c723192d12960e1864e89230a6438b441da9b611ac01b8691053a0f76272871687b708c40a0834e86cb02a4080912286bf1f1c28892470a2d0d760d8967f048a5f3216fc77b0ee60de216bc22928010a3629081af122d093e1789464848b047c0c1423f81ea1b0a104cb3516a20f4c1eb8b44840f06448d941d183a2422c153906a83a30aa4152906882ef03dc997412d878246aa062c0572f9101e65d78bb529ce2ea200bc74b0a7a1c5a009c0ef3031001e28380ae800b00140968f81000e3e241679988800f04b47c0998b000e0d4c0968f8109823cfc062800500f23e1408782d10596004c7cb8f831f1a45fc86195bf0dce1b54a918f8e800f005c7bc84c11e7e001403c80e5000e05dc7c282cb059e3e0c7c4807d28d620649548f7a82ef04b47c08005002e3de403c81771f0665f495f417782ee3e240968f81002e3de42608f3f00f20394003946b1ef64bcc94d417780f204347c8812d1f02005c7bc84c11e7e001406180bf01ca4bcc45888192aca5562096cf87000a0b647c482db1f2e01e4064925b1f220b347c284c11e7e03147be80e5025a3dfc916882311d209e47ca817732da3cbc7c94177800a0b347c282791f2a005c7bc84c11e7e01e4072812d1efe48b440c919910820b647c480c3017e033c752835306ca0d740ad98af22361674357992a825b0014166826b1f090316002807902123e141678f8905963e0c1688f97059a3e0406180171ef2004c7c680c5103265a42ce859f0b7e3e4a062c07902123e1400282cd1f026514caf4013800a0b3c7c482cb1f060b447cb82cd1f02649c86d400580f2032400280c51f1a004ca27983b0a4252e2009c4c1002601e40878005018a6642009c177000a030400b8f7900f2039406684c11e7e004c08696ff1f223e5c290812d1f263e047c3996d28dd05de00280c1002e3de403c80e509823cfc1a9817710f23e020bbc0c51f1a6594096c0c51f1a130479f85210a463e4c7cb86d70c99031600b8f7900f2130428f852d0a563e44a278f97025a3e4a01cc31f0d15001600b8f79000a0f74002841d1032232c8f080171ef206b47c981a51ef603140bb8f81047e07447c2800700720db41b982451f1a081c7bf942b0411081e03c944f0192031c2608f3f000e3a941038f8b087612342ce99030b7e3e5a122c079289e005c7bc81ad1f2606947bd84c11e7e3a9432693890da100e603c8005083a20648f080171ef206947bd80c502ee3e0411f81d11f0a039406684c11e7e001c009946b1f06657c0f9828c800b03140bb8f81047e07447c280171ef201e407284c11e7e018c8ce8039000a010401f91a51f163dfc1a983da847f001c044808705bd05de06280171ef201e407280cd09823cfc003801302ee3dfc0f882d7103247848cc823d06a63e1c1228f85051a3e0c11f841f1efa467c043824e847f130479f801302ee3dfc0f8807901ca033406282d71032466411e835323c209147c2828d1f0608fc00b8f7906be5084aa181a51ef50b5e0bb8f7f09823cfc01f82d685bf3dec104d46b1f0505de03c80e5048a3e140bb840b103a10720bbc2451f0a031400b8f7900f203342608f3f00260d7c0bb81a5035a067c7bd8f931efa513c20e88191046466447482091f1a647c7cb92ad0fd60d4c202925d1169082603c80171ef2067c7be944f035a3e4c0d28f7b018a033c06480c709823cfc0038ea5271212447c58a8b0ebe1d5c16f820889230174222803703de080c11f85bb0d5e4b3a20ec07901ca1fa20bbc17700f10d7e00b8f7900f203942608f3f0112021c05c8f831ef6568443c4245818a005c7bc807901ca130479f81091efa067c43c8f8706a610740e88089010e648a0e8c0171ef201e40848f7d033e05de07284c109663cfa062c0171ef201e407284c11e7e3e240d58177331201e407284c11e7e018c00b8f791f1206ac06291c323ba245c40c81d11f020d5443b41d183a2005c7bc8f890356130479f806300f2039406289171032) (ReplayFast.packedGroup 6 0x229448a8337306605b4bef85f90c1e196467a813918563d245f14cf59c3a3d246a04b1d878a2c741e183bf078a171c96b8cf5263e2cc267acfb907860efc1e285c725ae10049908cf517ba34742e6814720a2079c7eb8d0aa6430f1499085cd165d4c861e28b27078a4af45748b231f7215f4c6087c09f730f0c1e28fb916414c7e3cb83d70f9e459c3dd860f1286501c45298309f730f0c1df83c50b8e4b5c2be87cf1f720f0c2e78b5ea25744ac7e6531b8d061c0cb134fb99f722f84b608d2a9f731e443dd956b128625047dc88a521a60f5c8f892af22894b5e58f8147168e4b5c20082091fc52d1e5768139168d4bf66c48bf70272332a7a4c3cb06363d24b0452f38d5612b435352d9ac5a216a8decd8712d62fd2424d1bd10914ae63d487f103762542707cb691bf71c6c5b642d999d6303c6c18db31bf64ae470742d585b20b5483952d597422d740e98afea5a7430c12a82ef0ae54b3638485f6a597062cbe14339a94e0ce295ec5a325794b261e79166a57f15f431d95d90f521fc4b5081bb31d54af62e3871d0e420f142e792bb985e343c71096c11ced4ae60e9941a98d316bc9b5940698b7316c63452b18e4239e2957c16d27b54ab61e79832a557331c6c38bf52d82367a954c12732fd2e6e5cd85fc9adb04ac0c34d558ade18842d04d538f221e2c6aa479d9aa61e746b64e619bd239828cec19d2339201e11688069eb706747ad52a78386653a0adc19f02b54a6e3ca96dca5271bfcb5d44e189c2634a948c3bf30694a06044984ea4ff1494aa3527389e265d2427c609109d254e0358952a4cb147c98243db878a0f6a92dc10d264149663059784a4ab0e1cc36524d8d126152924c6832e354906c3c98829ee30b8c7b844a38f5a128a81fc531207d3d160378f44a36f18248db4d338ff234ca918c603277d48960429642831306e40c451938e06464a900c101312147b619497bca3d7148cbbc51e581e24e2a8e7c01f255547163c397c0a37f1814b9c51bb864e5bf28dbc80129e9028e051963aa367561cbe351abb2020a1a8d3c0fd2719469607e80aa8c5317cc314514d80b245328cfd323272a059a8cec0e930c1466e0d2982ea32f03acab844238832108c3e851878eea579a8c0c6090ab611cc288517faf86482c8a7517d83a6567a8b7c89f06ad447e30b97012822452a3a7c74f223d17c63be87752e3a17c488a51658cfa19fcba8515f870e3e0e3fd8f82a27f0ebcb5297268b7f06dc2df47c183a61f02129c253041d20be382882ea26b1824948511b8f565c1c19283f52cc9444e3948402a21311cc883c7052c51437e3828d2ca1b70944b4650d988b228d2845c3cb2fa2062ca29506b87860c24b544fcd8272064a7dece5f02e230ea7ddc08500c6039caaf487390e6477441388892b161c744384fb99b8204e46044fb398061c6c6034fad9f5a038c32098369f5b18fc3a196729f331cf49be432f824e0cba7cbc4e52b9e16140a2805b00a6536a7cac7170e223e4e175874a9f2302248f24f8f84720bcc1404f8d853a083a7c5c7032a893e26839839920f13e1e13f8f8585da0952364c3ed0d913e0e69287f09f030f9c692971c98cf0f5c63346d587921b527bfc7fb077661aa7bec31b12713dee31d857d27ad3de628f854e9eef0f747bac7790bd93d267bb895912be224c45288bf116e5f0c96c97da9e7f52cc8a742df85be1b72797c3cf23f93a962d795d09cdf0c3c21b4e4d8e36368271ac71b1b3d38c638d8e7a9bc7159c3c7948e9b4b147ca284d75833e07626b9c77b06520c9cbad47698cfa1e643b44d678aee1394ae7859a86cb1a0c1ee956729b6015415c83649aaf1c1486f4d4b8ffe0f04bc74d338f4e18d43a387ec9a5b11cc3564d298dd61e348e74d258ff610c421797fd0fdd325e8af8c4b92b2229447e9164973706040c381bd0bed2e0e04a82a51f712d46010803102892cd6066931a95170d1ca234a5395fa2dec09c8b2a93572004a7549538206537a4a8d2bd0fe1118634d807b2a9611824a7c5272891251ec9d851f2a9124d69b989d8925b048cb3b492b877e0a64c6696a6921f014cb5c490d823e06c40c1490b81fa237602980aa91a71e1cbda877e919f348469648b59a5235b2456c613282921fe30994830bc521ee38b82c50a7a543243ccde91cdd215637f8288909f1daca704847806a0a7c17595c0907f1bbc201483985320efc1624835b08a4a42417d8072de64f14a6a9740903b5b3489f9674901b0f14bda834e900f4ff486c47e988fe56ba361c3c117a601648d5464d8fd21e3472686c30f22355cb89864d1c951b56145839a8c9b193436a47e98f221e3c36a86c3252a352c3c68e312e2638bc326c71b0c991cd6128961e8db31c6c72f46c38d861b563c58b9a8d9f5ee499546cd878a0894c2046c987820c745e98383240210ba361c78d0e7a2e52326d2e51c9d192e0198023028518ae049853b28c1187e308977483a307447de8fb305463eea2dcc55b21cd16063088e46840b393c7198e5e80f301e408f82051002060c0c381b1077610c2102c079023e16e40b684d306ee060cb06818701be06c4a508325077610b421893ed06f61f1c5c887af04ae0c24bf48bd322ee1b0c0a1802300b613b428c8547121e2e945c28ba1173e1ca488241d78362616a03cc62b03ae187c9f6837b0f56)))) (q (q (ReplayFast.packedGroup 6 0x197c0d3852109fe465c00595b08633250c4a58859112624540cc83190cbe13fcad8487f83a622ec16783bf05421ef48ad89431296216448a81930332452c32f81a7008a03ac290875d09fe29b48ca443f9c1236720e6c1cd0b9602dc1e283c302660efc3e48b1f164a2c9c590817103a6588442f885d123222f4159841116620f243d487f1056f183c8a541cd878a2ba209bc43b128d04ce2e381cd016e0f140998bfb17a104ce1e285cb039a171c59381330f6204dc1e18b2115d210fc0e98b31056e0f1443f8b2b05ae6274a79487f878a1bb45964133878a0734099887f196a275e38d8cb890ff073409983c5178e171c65780b719620f0c2e58cad1966074c09b81710ad221fc65d87a9056e0b5c65b86ed197107362e381cc8c4760cc1d083c913ba275c2f241cd878607343118b5493bb134c14592f693af183c30987f11b81188e1e181cd15dd186e6dd871b1b7907360e685c70272168cc4d94f08bbb306438e90df181507d637b861a839b171c5798137062e07d42b481cd15fa1e343dd894311da24e4ad5867b0cfa1164b8d8afa83eb02dc57b41cdb0d207320eac4a11365073609b83170b9602dc15081cd03aa277461583cf0f1645fc964914f0c463cfc575819d1286253445285dd117e0e6c0fa9215059603d47c841d5816e172c09b81cd026610fc4f889f317d607543de87bb0dce1e3461b861b1f71214e38d8c3a8c371f3471d8a350d025eca0eac137016e172c0e6843f1296253448a88bf03aa197c20a875d187507562e583c32a65073618b89d713b6307461083cf22fe4b248a7861b15d607340ea8943129a04540ba88a5117e214c1cd984d24291b563e4873d2a121b54c3b443f8c264b2215bc7bd129624543e494f71e82196209bc5c707860efc1e28b45016e172c09987c917be1ec409b8cc51792330c66081d30ad20adc22c858b11e623b445f891122964fec3078ccf27621fc215bc3c5077e4bf41e283bf026e0adc38d8cc6856f0f141df813702662f7c1e283bf143e286c3e6871d197e1a0cbd886ab2c72088c9e182b6826f0efc5a34133877e04cc57683c3077e04cc5a283530b961f245a481d3219a514c4a583c904122454c2c87a92296183c4a841338f2202dc1e283c30636403c80b8cd30e361eec38e8943128223b444d8bff06b604cc09c813719aa288466b8cd10ad256acb348f7d087e459466c4bff878a0f0c5ff8bcb1f6656ac8ff86832cb5334e80b83c3201e0f142e387910f76250c18d8cd311260cd438e871b042236b486f8dba992f184c64b501787862d74807c31b0f22167415083cb219a514ca45894312826034452889b108643141ab91c71ff70b4c0fb828e9faf1c6c6934fb998761c6c6194f4b8e3636a27a4c4112416480a701c71d0e36380a704c71b0e3a35fa6d7c7211b6135060b88139225534fe3a0937c99eb38ecbad4c9782e2325a655c0a708ea16e25efccab17be04e468f4ced857a49b25f0c21d044e00da445c0f505fa222c0ee42bd857a30241eb8be097f72dd409c8b2496a72d1c58f48bb882222e445d8893128a4f0259dd161295923d6307948890932dfc5808139165d1d4665e91f11959073e29782d10346073c8bd462d87965f4215ec3cf07962faa159c1d32f8502de2e788490c5a183c1df87510b8e4af41e283c305660af405b42d98e3633a215eccf50dce23d416c82bd1b5a35ec60581d316750b666d78ced1af90af637388f52d822fea05bc2b3109218b430783bf016e1d443d885c7257a15f43e797f3078a0f0c15e8e3b1a822fec16c8e090f76252c48a8d3f16a5350651a942f2a520ca4a6a4d3f99da452c6be4ced99da4b2458e42bd85664af470742b3909218f431c862d077e02dc3a8857d0f9e5fcc3e68d3f0bda13940c0802505660af42648d409be340ac80b90211ff624cc7a54d418986448a685c4c90a210af668584bd099659e4a6d824d057a0a0a685c4e50f9e448cac984c5057a0294141824d24f9304638d8baa85670acc870871497f72fbc5fd8bcd1822303c18b8d0a9a7f15f434485ed31d6538a685c78b259252d46bd813917dd33b665f92c919d933d660782d99bde33ac09c82d8967745fc58ecc112d8237c247accd1197e33b447a8cea909321242be87cf016e0efca03936b27de12dc2be87cf077e501c9b593ef095658a2575d691255921263e792bd109122d66828bd503a6335a424c57d0bee139470747518afa1f3c3e687c90c764adc96692be816f0efc1e187cf0f9202dc31d92b92bb102de2e383c5077e0f0c96b8fb9163a02dc1e583cf17d6362c09c96610b9e22d205bc2a107860efc1e292bd0b8e4b5c58e83171f7210043e78c690bb616743e48cf5038e212432997df26be18b42e6867902da0e540a39833201e426c7f188a731f6067c8d99301128a02dc7df914f0ea2141c69f484999ea0f0ca998cf5163a3ee41e183bf078a171c96b857d0bb616743e78b3b03a607540e68849306605b42fc860f1e922baa424c2a107860efc1e285c725ae2c7418b8fb90b3a2bac3a8c8a5117222ac4af88a7113e44a49f391192cea0cdc20797c705b61d444244b3b862e176c2ce8b3b1e92183c0d1940702da28e445388ab2252227c4af833727ce59d429791b299eb0f0c1df83c50b8e4b5c58e83171f7215f42ed859d0f9e104445c88bd1126) (q (ReplayFast.packedGroup 6 0x17620f6c98500e201bc036806b03da401482a904d1eae25a491041eb9eaa3474329898501ae0324038806f00da01ac4b081eb12f6401482a904d1eae1e4486683552dea253429581ad117e40442094d1d8b3a194c2c48ceb0bb1340e68e8d029a4b1c6c22f4d1d86621624a774d0983460762681cceb2cc226d2679c5c70ba204f2676c79122d5334e2e78cd299d71c1c85185d712cf173c4b3899a99bb19f4baa4cd988ee492266ac5cf0722334e2eb813c999b01bc9264cc5aaaa1de49eb4cc388e256ba660c577219d32ee3bf83af290932de1dd83e72e563e02659c78f0f22291a658c53b0a7a59ca657d1270e2532b6bfd8f8299471c4438b82eb2909227e44f9816993b1e0cb8c965098f313d44974013a162429429590a520b642b480980131edd30e69a09370986f023cb174c318ede1dc40974c2b8f8a1f3421b4c27812e0012610c3ff2ce6102260ecdcf1bae18446e3423bacaa004411d4c15810a022c7d34c138bde14ec2294c0f81a2498420247398a460b443ab87389817210c462845e98031e3c6a94bffa196166a5fec56f1b6d2f265e4864897c71fe43a44bdb8efe2f462c28583006d2f2632887f90fdd2f1e29187570aa12d263418d3f1f292d1e248853d27551f7e33280cf019616b43ef864e968b425c2cf909496771a4414b87129663430c3894b2b877e0a641614b27878a5322592c0912bf92c86043929c963f133c7f74b1d807e5462577c1bb075663aa575c2cd01e2442c9374ae981e255049c04a8381ce580215ecced057a2fe253fd6f91ccd28e6891975327ad287e3c2931494370f9c1dd83b093e7433486a967493e301ac028986e93bb0dc47c248f5a16a3edc84248bb993a1c6c652487d854a21f243fcaff02722cb2438c52329f11b567408e830dd239ea32dcca3194a1ba464e464d8fde5ff43f84623807a5e422f1c0890596470a2eecc7919d2382c6ff8e05042a34a22c7d4a107da0e0c69244f9853215ca20ac7770ef61b721eac5152b721442159c2b31c021c9464e42b38e4663f2107c7230e422c2a0fac53d2a1504ce3d5862f2bad02de14b820e8017173c00580b71872002c2e780b70e3630c438e9109181d02de2e5800b0b9e2e8c05b85cf001604cc0fa85a31cad07d600580b70b9e0acc099c13307aa16240b885cf00160f141df81f51b061c842d192aa83eb173c00583bf2212367c38d8da6826704cc1ea813903ea074c00580b70b9e0efc7e6885b225223bca5698051b290f562e3800b0b9e2dfa159c71b1cb907d605b83c3001607d42e78dd083eb002c1e182b31bca0f0c00582b303ea0e7638d8ddc83eb0f0c00581f5056636fc38e8db30d066322159c1f50b920f0c98d861a83eb0f0c1df8133168a2bbc59d41338b9e04ca0e6ccd5179605c465e41338b9602dc1e2800b077e0f0c3e781331a3233345ed8d0302e2337468481d3039a244432d85470a9633ac2e38cf30ad253b438d8095279234420e6cccd17b6340c0b888fd228e171c6794133878a0f0c2e5860f0f92002c05b8d031a12184c68e87a90fe20f245ed8cdd03a650dc1e283bf199a2f6c0b888a511fa0e741cf87670516179c26992f72f5903a60de81848017171c0e68133001607d445b889710ba03a405b83d522c60aca1eac133039a03a40fa80b72cc2002c1ea8c1704521772159c7c92cc222dc44988b9112e245460981d322820accb2683c91c2e1ea43f8860f0cb61d7470a43d5916e225c42e871b1832458c70a41f5839a04cc1e181f52cc2171c30d41f5816e0f0c07481cd001604cc3e485c72cc222dc44891d322660c5c6db8bfd03ea05c43d8862283eb22dc44b88f1062e52b48fb8d2a81d3073400583170266172c05b83c30542105427c8dcb180229fc2e381711b7215a40fa8d2f116e350444888972266474c42e88f1272e178c1ce81970b1e149c0d783d501d24de20fac3c30b96002c541899b039a04cc0fa8dd50f1a0c5c1e1915d0dda375a27cc1cd00160c5c09980b709f21b540b8864c8dab0734099800b116e225c47884150b9602dc60e85c7182a15a42c78459220d13e60e68133001622dc44891d322660c5c2e587c9073a18b495683c90daa13e45f18c2b0b8e1ec43f88c150c1e451a36ac1cd0266002c18b80b70c9b1934a5a44f9839a04cc00588b71122474c18b839d07924ab444b885d226610542e587c9032e02542e386d509f24e5c2f288f51c391b560e68133001622dc44891d3062e0e741e492ad2266172c3e485c70daa37ac58e85690f525d3236ac7cf08e64c7428b86e709a65c5c8ae4415839a002c18b81330b9602dc1e187c9082a374c6118e4b02e222dc448913323a60e7431692ad0792356473387b10fe2183c2f185690b8e386220ac5cb07861c6c6eb871b039a002c09985cb116e22644a694e71cd20734099800b116e22448e9871b0b9602dc613841502e2393a20ac31714724ab46ad86d51cd90c66ac591b110e1002e18c83bf0b96002c6cc871b1b2e1c7434198c91af90c660e683bf0b96002c09996611b09002e1df83c300162d120c9c71b1aed002e1df8aed039a04cc0e9800b082a488445c87632a75002e0e988bb07920efc3e4887f0eb6002c371833b0f121e2c44b89152296183c3f88da880171d6c0e988bb059e1a6418c87bb0ec60cdc44b885d122a064c0cc93a12296) (ReplayFast.packedGroup 6 0x3fc057401b80362ffa592c01b164930de00d8c36995b006c6564bdb80362f6a5e8c01b17a132de00d8cb6993b006c64e4dc180364532326c01b0c992f8600d8be099eb006c67a4dbf80363eb26dcc01b1f0536de00d913e89b7006c26d4d73803635ca406c01b101918ae00d862a925b006c4964db3803657326d6c01b2f0d234e00d88d29b3f006c8d640c580360312225c01b0895365e00d912c82bb006c0ae424f8036093a6cac01b31a134de00d8d369b0b006cc674d83803649f26bec01b2ca1354e00d926a9a83006cc1b4d2f80365cd2695c01b2ff534a600d97fe9a3b006cbfe482f803620ba681c01b2f9133ce00d97d887c7006c1f14ceb80365ed2669c01b2f15333600d92109967006cb3c4add80365e0a56cc01b2e4d2b5600d972c959f006c9e84acb8036535254cc01b29bd2a4600d92569507006ca314a6f803650fa52bc01b28ad293e00d94669497006c9c84a4780364e1a521c01b21e528fe00d930c944b006c93840e38036038a2acc01b0ab100de00d80369427006c8654a0f83a6565a4fbd5d106f5278638093aa9227074cbb689130f1e4e6a4e9c62f27ad110e09c844293a34d642fd49c58c5a43140b6828b1eed26e63d589b88ed322643b446e58d121b924dfc28b0e2526e600d83ed22bd26d62b487b7128623b434acf7d0d2a56aa364c7ab0d9126be373899b84a249322c7c3c100361eac2c74995936619dc7cc49918d121cf438c498d85325bdc248441d8036107423f94da92f75f5407f831092d325a41d685ec92d313941ee87150d124bc24b3d3d70ef2259630284e507ba60a42fd483b80362f449708036906b180431787790ee617dc38481ca900f1dfc380c01b25110a4611693a883db1cf453541cb8c5e50ca09ec01b2f2904d630294ea81b75c743b583bb2d5e05fc0be883481b31cf4a7440d78c0a13949eb85fb0b0a0602064c0f1052101c61d6818480df04740b24025af76059200dc02500360e4c037801b19a6006c2e781ed232625a2037c06f1336006c09a861112ce265485184c309921c04891883a80df175c00d406d808204da00dc02500360c244d7406b85b62a0a014c43b08b9009e21d8964803700a4037806b050e26d40128387005201ac0378283004e006c679806d131a172c659802719e61eec4a188ed29de455c4c8406d99e6084401283870a8e266c0e5813d01ae01c403680c90c1e170c2b294ef292e25ea064c0c90cad035e51291ff1485032648989450f761e444bd40298992006a013c01b0992032200dc01b004e009440083c10f0e036c06c80d700520e340f6842f100e54b4096834b2f9a1df43bb877b26ca102499b89b909da328a4dcc02512f31824bcb4807804a0546400860727c9006e013801b09860326012806f00d60e34143401b80d6009401383c101ae0324037801b071a07b4403827f03ca02a421b87c70a322a444dc402792f226fc0a88027004a01bc036806b138a0e1cb469255050e09fc1e483e10dce1c1437f821113a22b3c56c91131595274638d8a6f15ba0c5c69449c5804e01bc03589d3050608a44e84027804a009c1c389f70e3e295a013c06f00d6006c013828704fe1c1411b4151937e1e443dd894311262714037806b13c21c140a849c592d633cc4c649bf95aa01c4037806b0e0a1344141847304522a643928a12937307b41169550934f132433c49a18f0a50220f6c02500de01ac18481ec930b148458e497f863e286a4b9c60327e525b6108865c92c3466440c937e80c3045c03041eb8a3e1232030c5db02e900e604580872001009601285cf136a00942e5899b12da26140e98ccd00c2269c3c692210f76250c4a5894d10b2245445f93a12296197c208852101f20b3c0d7875d22f61c9491f402592da009400d89bf028a07ac4c289c51336175c4da8991131a43444a1894d114a23b445f915729de0e144bd8961031618b44bf8039045a08944d0872312e525863c3898508225a141e483cb137225fc1de89612bc527160f58653027a0e442ec49bf999a269c2ea89b503d617444cd878d19e60e144df89c512da26142e8899b0f76253445f894b122a250c4528cf300de01ac0e992210cbe0bcc14187050eba283c56749c5930a1eec4a58915148e27140e9914b2eda183c32f8a4b0aee4f5c51f49bf83d60e144c280d70192078c139822d044a26fc0e98ceb149e1c8c4fb49bfa6ea26fa675c98500de01b4a2983c9200e1bb43758ace99ab1df42cd4ccd83d6333466a89b4999b1bfc666806f00e21bfc36f8727130a33ac1e49813137227cc4bd4ceb80de01c437f86df0e4e435c4dc4b45845a1972570c3cb2c9e4312507c9850e46283cade83c52d7a29ba56acad515c12a4638d871d15212abe239924893cf2d1480649e193ce1c6c4f040b3816622c2501c7f92ec925a65018723155d07b6112827e83d707ac4c685d103d626342e38ceb136a266c4c890d1129624543c7898512da074c0f6914a83d733ac0f589b492c3035c012883483d7340c4c280d700de01b401281eb133625e43c3896107920ddc4bd83d3079626e44bf83bd106a578a4b0c99b0b12035c037806d00d6009400d85cb132243449dd8943129a229447688bf028a25b4be6897f0302103c8ab818b1e9a18b481189331ff907ae0f5982300da01bc8c386531a0616246758979238a))) (q (ReplayFast.packedGroup 6 0x5b0461a444b8f621e0c4d286e70d064ea498e90072c4e5bcc224d00f1b2e112c22483251945403e1178221006d403606680e10ac5401e3c186832f612bf657e81d3173d4016b5f82c2962b11b43524acf8d5a11b4567464fa37e193a1fec7ab07fa18dc3f8409795f62da404b8b14a003159ca3c4ffd9f5a0f527e6c6010fa129fe53f8e4a9f73603c1bb4fb7897a166a7d6c0cb2ecd39462e8859b0b8e180c3234e3f8f0a15dc3bf4e3b88f2017a69bc785142634da71bc0ef26ed38469fa89589bff17dc3e5877e99f30fec07149afa4f213422fec141135d17760de85fc855b17741568c1b8dde62e22eec6e718360ab437785dd31712ace2e88e268bbb177412887af055a1bbc5968787063a0e141bc837d037e1a240124187823e061a2eec2ad19f20ab42ee8ab30ba21bbcb1f8b7c8bbb0ab437786eb0bba2eba6e2d4a10a8657ba686c7231941177615686ef17420ab42ee8cf98dde2e2a2eec1fb0f0a5e0415686ef19f226941c387af04a21b9c3918b170d120c242ee4cf995660ab43778b5d0f1e074c8689221154a252c4a68615122a22fc32f9141059e1c8c3908f6297eb0c941f096652d8d2ace15686ef15fd28e65fa8284877b1c8c5e142ad877a172c15643bd877a2ea24d7c13f006d0ef61de98ba880b07841c3830f08590ef64d78b87077a0ab44d283870f5e0944bc08a390ba253cc5948c2d2cc22acc6c343bd880a0ab41de85d119f238442c48c87866253ccb3042df8f5e0b7a202c2ad077a10142e88b78880b1624a79916c877b09443d786e7063a0e141de837d080a321a16fc2e305ca0b7a64dd2071c41325e3448d36990f09441bb87af06f25e8c37393f9134a5e042508ccd02ca01fc06e80cb31ce0a145f0831098db453c4a688bf21ae1d5420742ad855a2e72616c3e1070e5b12156c2ad17512b36167828c855b2bec15686ed159a0f841c394192d8a1c7c14c8c98959b1bb45668e3b1bb12b3637387590eb61d344cd8acd18371a242c743bda1ee08ac36683bd0f0e0c944d286e70f5e09441be91cf027a36cc2278e5097eb2fd4bc082510f5e01fc0408ccd06f20df41fd932a97eb127c3a38734880b06fc202921705e2639c25c873494730c74096868b023a0df2367d1ed2f89163e128974886731d643a6971485f3159c09c83390b190ab62c782ad0d9e2ea417c86e70f5e1a2412886dd1ca21c9c2508a3917ea185c40b4bf58e3e321a51cc71f193d1b3e1568e188d172b745e942ad855a1a2c5d486ed174e1e144d286e70f5e1a2412897810d9d1a2e1568b9d0f6a163c373880314721bb43458c2d17ea30cc6018689079e0944b478e510942306a345c7b51b8a1a2a51ccd9d1bb639e461783cf192e5a3c72a8e3f0016606a367c309070e1776c1c91ed17c10ab62c789a5055a17743678a3905f231b46868c9b17831c7c5e04d0d8e3e31fa64dd6c10e3e310a636cbd3025a1e1c3d786892f025e9456e4a399cf2388464d8fad229e04b43928943129604c46ff88ed122a1634a5685910aca39544bfc45914711b3e70c85dd855a177437686cd1a1a0e1c18486e70d120944c7384b91ca117763668fac855b163c4d286e70bba386415687af0d12094436e8e510e7e1d04250897f0d9e1c7c3ac8c7f1782310c63695a9190d1b3e18e838506fa1b3c1bc497f92fe30ba70cce650e3e324a2eec58f0f6a1b9c2ee86cd25563eb43768d0d0d12094470c8e511866300c25083cf2d1e306a686cd0d1c3d38662c785dd0d9a3eb46e2c6e70f5e1a2412886dd1ca21c9c25087590eb62b368be8ddf2e2a37124bfcd9d1bb639e40e9917e8bbb1b9c6118e651c321bb473186cd04a21a246828e51027212848b68e368b1f26947db8acd1f7257bc2c7873d24aa26e43e782f9185e17742e384711ace25fa2eec7b51b3a343c64d83170e4a17727dccfb7159a2ea43da86e713361a2e7dc868a959b269456695ef0b1e1cf492a82f91f5b30bc71096c11a1d2b367db86e71f5a3efc156c2f919361c9415642f98dda1c7c64c42ad95a22b346ed8c2f1ce2326c0e9878d2dea48843dd82f505f20ab44a1894b129a216448a88bf273e197c20881a731fd3efe92690dd30e53ee630585c708e2359c7dc86ed1bb230b472989131c793ee6617897f9b3a38fc4bf8e549f6f1b9c7db4fad9f5a1b9c71086ed1336387a7d6c6cd1f593ede73286ed1336398a7d6c6e70f6a4aec376899b1a1b3434b608c2c9f4f0efcc084dad871a5f3418f910d043e08ac3c38689125a5bc22bfc57f1b593e0e0f08e6e9f03047c0a2435f89c60d7a614c2111851312e1eb97f70c2605c46254f7f836a45d40f246958ad21a527bec3d721a6474c8a2860f2fa205b40a94f6787ae05c47abc69923a93d5630394e09e9b062c8f8453387ae0c6c3c589f3219a5a1c4a18941129a45a40d188a5113622fc297983d06ae485407a85329e8318242824e818e7e1d040714e7b8e7e543c29c937c92ff05c49ce48fb91f6179a1aec97f06b9393e2ba8dac9c771d6c3ac917c9c3b0c1418580e29c2f3d9ca498fbe9c131e9c39e87f49baf06cc0b44dd5819e037c0f14dd38c86038a326c7fb084219326e8c9771a55372e5a8834e86bb0f9c1c6835d1efe5c94bf0830f03c9354e1878d5292ff0d7406dc62f01b50d761f395e312fe0c7c1c68f7f2e4a502c183835c97ff) (q (ReplayFast.packedGroup 6 0xd449858ceb227e43d465684971962115a87ac38d29860c1c18486ff21ee0c8419190f48c8743dca618321053e1dec3bb877d07820d445e9939b08624ad4321938303864e7e25b85c28c8732b424e86430b854e6e3fd9366a72b0f041a885c726154e4e86e937b05de1c629c8c4e325ed4e3e983857ea6b30f049ac5389838610229c3d4c3050a0c8412a5385a1fa10dc21687fb23a13e167c2934504a9352e8e890fd1a95422692b834e8aff1a242bf4ff78f5a1a242d386e08aff42242bf80369feb542c7ca4ff39fee3fd47f9538397a643dc204537ba8ba1c5a9bcc287268246ac7c2880126894dd6b6383e126e757441bb536f971a2e643108bb8a68b4d14216533f99d64cfa9b4c60b0a2d43d6be990f4a14f09ec13095ea9f87491491480e71f8530863a183f10c6a3082358c6b10d661ad485346b1a0fa1ac48434af18e3a2bc29b3c0170e25139e2738710a6cb0bac14f50f5a6c2438400b868f21e94d86389871501261c021c7c3c1071e1ffc21b529f80b640aa337c66f253d4d66a6183211f051b0e09686c31f025b1a9a6c033004605129a5d30b06a146de3c38131067a46da9a2c0cd01ba07929a1c03d007600129a0c2871f0a10ba7c3c0ef03b93e0e7c3842e9eff10dc7bf842e8b0320047c1413d9b6a04f2102c58104094cfe2fe834a9c6749ecba595d6840b38e473686210409160671985810409474607091d0a67b070c25280e108114ce60858562a1d30d241a5805921d108cea97823325734ae41a846fd8f420e4437e491d923a1ee2997c7ab03954b2e23889729473094437f8a38a55b4ab496588b68d2b23b434a532b8eba197a343d3df08fa1a1c11a801aa3671a048d952afa2964abcb105323814e11d402f5321879618b40c593b89b8708cca6683c52a5e0d24234847b19d52ff66e18bfca63f20844468302a61b1c745b45301973e152c5b552e5a9e63f52970c46f19d54b5e3ba95d690ff21fc5be4dd38a66368a322c6451ba54aa6861827e9a5b1c141168d2c9a2b0b8412a4c45988a3452644cc890e3e390a57dcafb2d362d62879c791293136d63be8db48d531c143544231878a08c2149c02b05250b7e17082de9b5b49846d6458f8dfe163a5e3c0f9178d1e763c7879c9aab1e546aa41db81ee076a6d2c0ef1b492c563bb90f280e306ec038498d877e2632270c60509c10ff63fc83fc8d0b1a1458a4c15810e305292cc36f255120ce2bc92588ae301a4419411b823615c2439c2cd10e521ee43d87128b6f0e242db4f9780c650e26dbc6051f2d0e9e1d38db688c300fc23052cd8a86658a438c2d110e136560468d94926b010449a44db8122136a5c1c2f31705359e3028d6690ef0b3443b52c981ea654a0bbc1a302ed1076a51841c9b0b63946c252bf8f9263a20edc1a303b54af637f97229a5f5cac6975271877e49c295cc05b26154ade977816706464f82955c78b0f225e7c94ec71b1ac54a660529616a51319ac28c527d88ae1dd43705271a2065b9a92bc77d067a495a879c77d21e64cda607c05b09091d1e3a38cac91a7119423a88d281a7034c607526d863a1ebc1c2825106fa1e1c0af943115b949ae3be9257a4b236d2908c5fd15ba0d426dac3210bfa1fa467543f987f20fdc52b4bfd97fa36d2905c6ff31be13428fbc38d07821df42bd8579027947161148309051146fe6d186eb1b3946deb61877ea3671e9c5ed51b19cf21bac73f4d338ff234ca354c77b06420c8c56586a885770aeca0e4d33871a34ca8d6cddb0dd63782737d8b9175134ce3d38d331cdd461e8c386ed3091465e18d83a0a30f30d43758c2ea2ff0ab46af86eb1ac945f68be8d46a0234044bce4c2589421eb461296d0a2fb5b045f44d4d8f1e1e446a64d518f1e1e446a85175855a351c3778d42a2db0b34937516b83764a628b4c4710a31459620081e70389458e0a1803708ce006a8b0c6eb0b6129feb498a7e9a471e443c68d5c95ab47ecb668d22846308c405082c685270efc019801f1a5e2b54149817901c531c649286f08b6316c4638515f8dd62e1a8adc4ab0b85353e3c68d4e839b07343a8514dab6e5c0a8a3caef037605341a5513f88f2119c6754dcb8642372a896c49f0c91353e3c787911a9d401680282bea023404471350f38c5e43ca895c725162d444e972979ea2173ef46d450f395de575a86ac1010585393e3c28e4e9a571e2c3ec4633a65218cc8db8d2aa19756ac68050978c022e6a84acbd102f64e3a737cdb9195a34a473744d99abe5af46ce444ba19a253445f89f30a5e5a14bc981a309b111262b78670855b112c3d582ad0f062694373868327524c74b1396f3045e112401983290efe2f6c09497f107ea449c2b992f70e8611cc27644498d061e0c2244cfb8f1e1e3467d5055b3024ccc3f650518ae64bdc3a184eca0575e940a24515814a14526fbc12906f533a614483610505112e22582ad18ef1b9c63b4c8b8dce4c7263bc4772639311638f8c4489831c94674444b889640ac15686e7263a1a0cb1386ed08e61c7c38e8c7688970ab4373931d0d06589c2258c8108e61c946f6444b855a1b9c3419627263a112c6fb82ad0dce4c74341962708e6322c260931c9b6336c43928c6e9bef329c23987251c19322e64587251bed40ae15686e720434c743d782510956549a80bcbd10bed112e22582aca023) (ReplayFast.packedGroup 6 0x33ac3bd877d0bb220cc89f859b0f8e21d4b98830f04de09b487e856309a2113438b449987820e34009834b06460744112812d12ee08ac67597cd043e1ddc24c877b0efa184c89391d1117624dc96f9360926f1dec3bb981c9177494c17693890b85184e36184990c264522361c3072689184e37f86e12a1e095c12d90dd272610b43458447267213422c7cfb908590d7e344858e8027004c1af86c30c26176443cc7072a890d7e09f801303a216642cb835f126d1a2e271871686bf08ac11283c10f0e5fd43e8835f0d15184e0e8822d00261ec41c683430782171c874837d04a20dec11294c1079224dc6db8879196215fc58d88bb0c26255243cc2ad17a5184e58d8613162115fe5d18ba1174a599c5cf4497898a130c14344378afe17621c7d7370bf1004e21b887903a20d0c009822b092e051408f85d903a2087c1c683c10ffe0e3c383842f1efe4d0487e8953076d21e624b8437071a5c242ec47b38d1234fc9bd4497886e125c2ea87b3027e0f04a6581d1043e0e3490891f706861e1c347877e892f04fc1e094cb03a2087c1c69211093647dc233822b1b66115c116822509c6083a21bc87903a208ac00985c7028a047caf183c106860edc1748497044a0e346d6821f045a2b9c9bc8081101e132c52b81e5086e53641074ae78b8e074411685cf10f208ac0a2811f2bc60f2411283c1071a0d0c8748dad2996087c49681310dce12dc49b85ed17a628febcc894311da2b9c5bd871b147e38925bdd66716131c7c38d8c9895cf5ccca2d840312aa1c9c30785c30ee61c442698b090e46326c72a4add9c161c8473b445b88b638aa51fd4ad1cb126be116820e926f07441168225041d21e60e885c70f7f089411687478e8e2b9a3add123041d16b65d98b89281e2dea228c6ef0dda387c9038e52802707441878307299608b411291c908a22b7408f80130b5a578c24b83e3126e14e42558513041d16b62d6801308a20e343ad97091a96129a3adc1d10b5a532c228838d0782087c115933f0bb11d1e6db820e8b5b004c2d581d12996114456e811f060e0c3c009849d01c6125c116822515ce51c4107c20f0e3e1c7438d8c74892f0f94af1401383a2532c2288add02460f0410f838d04564cfc137826d045a125c2ec87ff002616fc3239731267a28fc4b489ae80270f040e8821f071a08aca658451267e125c2ec8add023e048c112822d239e0c3c183826f04da16b4af183c908420f941f1801309d217fa009d4cf0f124b8c3068cb3002618e438f87590e36327c64996930f7d18e66588b168b5b0e340e8826f0782087c11594cb08a24cfc24b85d9299e1dccb8483070e8d125e0e894cb08a22b7408f8123071a08941e0822d239e087c115933f04ae0c1c137826d0262173c24b86390ee616b43ad8459097a1d1caf1842117a6004c43c8aab19da45fa3adc1d104de0c1c12b838d044a0f0411694cb08a22b748e78123092e047c187826d09a21d1caf183e502ba367c3884747a8be4d9a31cc1d104de0c1c12b838d044a0f0411694cb08a22b748e78123092e087c115933f0b9e047c187826d068604c410887870b86183c3a38d7d2bc65f7433d83c9147e295c268863908b21d6c5e9c8bb0e3e279e3918e768eb71d6c73786ed0dde39d470f8e63292a394a43cc71f0e361bb464c475baf3225544a1891b11da1a7c2c88e248e8f505c187830728be1c5429d80e30c7a2b9a24bc7ad0dbe170c2a192f488a307441158033028a171c2ea94cb23ee1e1c1a1849709361144bd54497806605142338257061e09bc13684d1092e1ecca7f868f08ad125e0198db30dbe49f429b84e30ac507461c683c129861ddc5e994cb092e020487b874703a24e1465641d18e8e07443ad89e68c2337a443c8e610c2239224f3c38d05021e1c1e0835129861ddc3bd832117a6532c24b89f100fe1df49858f85227e126c15f952308ad1d6e267849683a30e34a61877729821d1c3c383c106a21dec1908bd32996125c4f8807f0d521df487b880f1efe4c2c9ca87c7227e4adc26584b9099e146422b828121ba3e14c7084eb0e4e0744323820f0eb61d644f38df4841f083c5d441d183a22c6460087b71282434c853917319063214b878c8ca14f329c38d8c9e8e8f0e3487b94c306420c1c184829f07821ddca65849701021d1c1c694c30eee532c24b83c106a20c243c3877b064227c485390f7060e452614f9366a14f126c8534497871a530c5e98321092e0a2413f86ff1f0943d619193608e8f1c646564497871a43dca618321060e0c2414f87772982532c3bd84970c9a1d1c9b34e5d8eee1df49cf461f8c3e39723a3c38d29861ddca608bd32996125c18390fd15060f041a8928d0dfe43d42ec873f8eee1df49044497861e0c1c1c694c30eee2f4ca6583c1092e4e1c39f8cad0e8e127cc70473f892e1cfc2ec90f5871a2f4c183938729860c84191877b0efa532c1e09211227e126c26898e108ae14dc271947a8e7f0e3424b8bd3060e4e1c87b94c30612532c354877b07820d442e384a125725aac268873f28f636dc573ccb115cd2c266538c95190245246474ae7960e2b9c5848b131622312c58d4cb18e3e190e3918ba8892f0c241c683c106a20c1c18794cb0dfe190c24b81410bb11c663bd87770e8659cc29d8718892f0c3c1c694c30ef61ddc3be94cb0782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb4b55877f0e4e15945cf8bd3192654cc95593d30969324e8a7894311da163459c83d30c352e7e5e990d7173d323693086890f0e126c25094450da217f42c39555041d321693086890f0e134424d84a10bb2164c2fe86d11f19320e1e282c698431a2412580b6862304349a3975706212ee60e286d11c3a0a0a2dac68921ba16d43894b9984963e325bdc31f24c21a2411295bd27560a6418591031d012d7e1128bd296834d4c9be4aed87362bb258dc71b1ad52c3630492888f3b2e343ce8bb916022d3c5af8b9926de05c48574aab848a500a51fcf5920be4124bdf905c92fb3864391871b1929028e5a280a292ef13141a540a381460f1431c448389064b821a6ccd5069925c6beb8ffc877b1c6c1de48cf97a217e2423c71b17591f065da871f16311efe07096948e8f3f2c85d84fd216d1cfe423868a8e330334067874a8d871b0c6c746d58f2e1f648b7895a8d87233c1eb8d211ae11aa67188e828ceb14ac71b466d8e361c84705457f9b0e36ec8988d42886f45d46c488a31b790e363c38fcc86bb2aac71543519b1635bc1e783d31a3d0d2e1448d1505090b8638b93650e21048ea5186c32421028e0518971024608945938dc325724d2c02985b91379074633a866d0a09048e4bb812282f31aa436a412392e20d243bd92b92ec64d2c1a88053014616e410740a392e2028c115812303a20c7cbe68f81076608b411285cf2f9a04c41e48cb102f22c6a0e8c0a3045608b411281d106961dec3bb877d0f0e328c049897c83a3028c4b887be82f32c34589940f161d048e051822b045a08944b8801305c2074418f97cd16f60e34098814502f25f7409183b307920d743a385d9097215fcbb88bd31cde31b45cf435d83a20c7c051822b12e2498410f8787086d074617080a3045a004c0e8835d0f821c621aec35d0e7e2ec44c1c6e917691cfe3778e6e8e3328fc009897101461a24357840104120b8411581e70f0e17642ce84a10f5a2d0481589a5069608ac11682250026079c19183430e7e1c64bae8982968342e48308f73202a03bc03e8da5103242ec46584bd2bc242da51fc9710bb21284051822b045a089400981e726c643a4a488343126e437445d89828f83028c12d82e112e21e1c2ec84b9126e3fda3a3c0dd09ce46aa170c0a3045608b4112821f12e2004c37f82e1063e5f345bd838d026205140bc97dd02460ecc1e486e7096e17642bfcbd3041e51c451f42e18e8e0d2c3bd83231906058c06e914883a3082417040a3802625c41a8834921ee372c95c934b0eee1decbb1805300fe028c0e88289050a0c1418582550afe173c73d82c515221f046db89bc8f834bbc0c3864722c915fe144830b21ee004c10482a108021764250986309a214dc2b184ef1c2d074638386ff0dce25c41a490f7002617640e88e5d0c1e08242bf8c2116822d7c5dc87c116010746383897106a20d2495c80130ef65d8c37f86e7062643dc0a7918b0412629c06e97332f320b849b3894312820a2c452889b03a12b7656e8ba58e3a1c6c70041d187361c6c0e842e18802079c5d241d186b2349a051c07f0ef65d8c00981d105120a141708255190a01fc144828505c2004c3bd97630eee17643e187c70622028c1074c858942618c92d84d083a343dc00986ff0e0e07448c58c838dce176472e860f041230845e94c758e462c62610c955173d074606e80cb03a125c62e88970974b2bec8294ba398b645846d54b9f96c254cca298b428783115c29884eb0ac6032c1e0497192e20d2c2cb80130baa200c9a74971863e2e7c4b8913e973f2e7c11283430efa08b4ad7820e93071004104898292e3528c4b84b9f8f0e0d442cb85d50ba2004c9434b7b863e5f347c0940295cf2cfc38d8b3c94af502c10749bd9c1e1c743908ba8933f316c38d87211a7a38341eb8d8093331824a214983ad9e3ebc6e4413d88d604f24bec719041d25c64be899f137a260c4b88c4b13311c6618f8ceb108e22ea364c68f22911b0e019860309d62e6a273c0dd01960c421e0c18328050e369b192b507650d7620081e70412418496a871b15f50746188988c82a3165c943401380261fec3648013071a0f04a6581d10b020d740a8821f09ce1dcc1128a570ff61b0c31a87430fe5139e6dc8cad07de30820a8c15100260d741c683c1299607442c08d330ff61e1c1a8910d0eee1dec1908cad13e23e0c18497d30e310546009838d0782532c0e885810066008c0a8814506961ddc3478cad0e86139a52bc7e7195d26be3d487432ef507460e8822512ef08b431cc63912a71c7c95948bb8ef61a2c675485589361bfcc7046a9a3621bb43778e748933486472c4013871a1264593801327d21aa2361c581100210bcb98830703be038a309c42f04ae0dda24cc0130932089430946a992f2083a309c979135d126600988010f0e44343bb877b0ba240ac03f861306121262309c3c130820e3442a935889330e3400990f70f0e44343bd83210ba21ddc815807f060e5f4c94f9367071a004c886949b0d521bfc14284990dae61da24cc4d10813156c107401387820e34009834b09325f3409691d103a208944bb822b19d6087c893840925be43d2204d1d10ef6126c37f98e1126e1d04345825b08124dec06584472e5d12661c680132f9a074410f82250d860a7c24c83c106961ddca6089770456) (q (ReplayFast.packedGroup 6 0x126e317883513a6259496b44518f1a1e446ae878d0f221c6c6b244099b7a34d4a578dce873b1f74ae043458e0238fa02fcb450026028c1c88787073a017c5e983c50ba2200c98a8adc80bf102402f80a30722004c1a28225078a11445db82a1175e2d742c88ba90dd6539c20189551e92250c4a687310e662d340d188a5117e103cb5e80f514aa29648bd4451ae6611440bc84d888a31404225c71b174d0d1602f84090026126c1a28451094216445d486eb080625543918733141a315c508844a894331bc3918dda8937004c02f840908a25ccc1a286ed0f7225048698c4d28d111462288b091a190e76204805f0026028c1c8849b044a128428686a91b560f145da946912b2257c45288bf073a38d4b5e871b1ac114367398e7c8943126c1e2822501460e44204805f00265ccc25081790f72250c4a688a5117e13646d48de72d7a35aa26cc4d91c9a1ee44a688bf12862294b5e929c89b31c6c6ef44a180be5ccc24d83c5044a102400984a1078a0894009850d0a8a161c37584d90f75161e2c887b91286253445288bf0b0d16461e783d31a4d161e1e282250b0e5af459f458788061ccc4aa82a11a4e29c4536844a89b3253445f8943114a13622a2d1ad1a6a35dc6de8ddb0f723e8c1eb831b0cfa25043938955101636bc3078569198a373a286cda31aca14cc6f044a189421406376872908061c6c62d44a18b621284b9987b91286253445288bf0a021c6c6ae96bd1b35140638d8dd88937028c1c88bd301460e44204805f0026126c1a244a1894245fc8d68533237d12863778c6d1bb1126e28084a11746083c8b3849b21ad140628084b508a21bb47374501ae661ee44a090d312863134280871b0e46315c6478c810d2a3192280c45128d22ea225ac71b0e461bac65044a1841e31344aa84030937183c3938cc48813102431c445199321c7c738443788a20d749038e5b0dd63952204c31f0026089414c95bd060a49c2203c71b04631c8c58b41518e461c6c653405f82a21bfc0098639044a0f149838b7b069e10043be8777064639ec02f85c7227e49ac2e8816712e639440f38d6d038a387464198c726e20a5407181010142134424d880c80bf18e437f822502a20f141a7877706460c4c3be801316f64c1c34480a307221e1c1188727086e1764335805f0472097c13286d7318e1344145870d08b2234c84b84b508121e7486b8e032215017e31c80a3072210dc1128151078a0d3c19182310e4e1bfc190801316f64c1c3448937093612e401b828300be0bcc4cf840715b910de11887270c721bfc1128151078a0d3c3bb877d00262dec98386890d5e028c1c8859d0942172c370880304be09942828c83318e1c3421b860d184a18f474081010412079c2008a3f2a662bec86b866c886f234c28684d0846318e437f822502a20f141a787771cf60c8c19083130efa004c5bd93070d12028c1c898772e9e1b749be885505160a542ec823904be099401b805f046213b407186310c0217e40b6899f08132b7460087bb12862504452889b07460d5c599405f878a0d3c3bb877d11a6029c02f4407980210221cdc6890e26437436e43459962429a188c3b1080e07461d881bb076d0546051815107360e441a3833d068a07449b88277086d0746009878708e2182c18885110a324c1c27181d1101d0e6e051815104ee0d1c1cd9371086f320c107439b82a2132c0a884c50f0e028c344815100fe40ac3d6826504ee020437f83910736631c25c85d90dbe18243868510873702a42dc85d883a330842fe41518f0e004c0518391068a05440e843118ab6200c98a41d181460c441c881d1068a1e1c33585d886230744009831101460cf41a386890dfe1e1c3d684a12d561dfc81586e10e8215f42d485a50b960074029825f030e45946418cb3041d074605181d100260d141c8878702a317440a841d180260c4420080a3068a0d1c34483910f0e4d341cd805b253e12140a28f810f5a36dc015811d086e4a6443d8295095617640e88f410cca07140718e8109be151225ac3510d86204c6d544378622028c3c38689253e1e243ba8b5107220cf41a386ff002616d414182f32fa61c4c3938c4d17a610263dd894d117e435c2078b608737028c9a6839100260c442008345067a0d1c09886ff0f0e134424f84a10bb24bbc3298409260e074425a85870c023f343329843028a014c64182c505e6387414581c502da1b4456e8c010f76250c42c88a511da10dc2c8858d22ae1d9c34b86c315da0e6c0cb85011afd10de2bf86ef086d1b4620086d106a21b0c6f18daa8da342ec8378f730e8e261485e45878b0e19dc5a044b583a24c1c3c391231e82061c2c386651771102605183910dfe134425085d9269a0d1419e83470f0e083c8918b0d0b0e4cb436882828623028c19e834724c20c4425a840908ce17f225ac68917311026188845916f6028c098868907221e1c94f878908122f4c3dd894311da16445bc86ef0e463202204cbd30f7a250c47685910783254c5be431181460d1437f878706220f0433584d087830c445bd840909361bfc18885cb16f617443ad80a3068a0cf41a380130f0e161c368828309ce2aaa188cb7b24c2028c1a2833d068e1a2437f839100261e1c4018c8506220a0c1258c8d096a04fc2c985fd262a0f0225ac33d0a8e04c434487870bb2) (ReplayFast.packedGroup 6 0x222a1c2d8cb00ae20e21bec2d324bd0de60de80e2869f1394aaa8f950e320d3629b83d48697250c476858b04550d269d283a1063632e21a1c8011f990d0637393a8867f18042fc433d8ae64f6414f80e12a15087e10f8c5f0e3a3192190c73d0ae50c76a5f82948617032cb9442bbab6e0aea162d10303050aeecc08714852b1d143a180e280ab015415d40d38f4e1cf406c87ef01a661c2148c7a729d25d3c3f786db038644b2115c22b1bda1c94640422b8e3e1c74639421f8e4a1c7c6c0415f8ff60fbc3a4414198ae1c9469e40d38a763e6205bce1b0e3a37aa051c7210e363602050c3f10301017e05b8c7b0e3a3292009c05f070a0c740518251043e02843d683790026050404880931322034a0a0c0a3063a1eb41c282512dae057c936814114720df20a0c1411c9d087e05180a100be0c741c2878727c6087c115938e80bf017c05198690143028c05083910dfa1e843e487f700be0c7412896d722aa08b608e97c4844b1fe439e987701b2280c14a830a8143028411680a1176a0894608422d845a2d7a112d4010147028c8c982250d9a18e2112c0a32a62017a09eccd321e1048e2be96a0814702845da8c111a5a028c18f813d052243da051c13d0246028c366833c83f709241269148824704f43c38123067a1b34112940b164e1df43bd832103f6171c31d949d0f524d344f88631069507ee19e81230b8e07ec16285cd0fee183428241fb827a07ea191c45b1c1508ce29e87ec84331c5c388874528b907ee1e2823282470d2409183430cba0284a988adc8247048c1a481fb162a54c42ec41fb827a2c9c1a483210eee07ec1078d5720a2111c97b412386920c8c190877d027a0864091860329460f1419f8341069a120c107421986921e1c10c87f7069e0d04245434f827a08648c98b27041d08661a4821906861974162421981420d241908777027a2c9c0fd82b3043241421a4c13d28160cf65a2820e852308b452b413d8522089409e839101424ea456e429187220284159813d05210c2e31b83fe860b1f3c3e489a6858b028456e413d8722028456e85a3027908662378d5683f70a7c89380dd01c21d145e487f4838b5f2c45081bd0fe506ee2618972828b1c4c38a868f09d904fe0c281bb037a1fc209ec39101421c1415940b78e4a1c7c70540a18f0e1ed42dc86cd044a0f1402f8fd3016e1cf434480a1069204f489a95c11b6a1bfcba785d8827b16e41e2822501420d243be86cd00be02dc3d3873d03da3f4c09f924d1cf62654b59830b24a2190470494e9228e04f2050c5b90d9a017c05b873d16761a243d38fd3078a08943c380a12b8204fc926825f058e029c40697a5006d04fe37f80b6814316e4366805f016e3e643d38fd3044a1bfc92689b31cf6265422680a104be320a050c73d16761a243d3878701420cf40298bda81431cf4c3b83c5069e20343be80a11e8a190470494e9082e04f63e385f8816f16e41e28225016e0d24190877b0eee2c9c2fe86cd1fa61e1c09f813d069601444f888bb2616138c23582b526d104f62dc813f060a17f41e28225016e0d2419187770efa2c9c3c386cd00be44d494c8fd30f6a04f49a592b9014e0b142ec84c9096e191428985c30e1a4ad48cf413d8bfa16e41e28225016e0d2419183211fa6182c908813d09c6342a09fc0b70cd6133c33640b78f0e004c2dc86cd00be2d141e285fd226a051405b87a9044a3f4c09f81fb04ee079c7bd9299060a19141ce833d0432007c0538475058a20e41ed81c508a21eea1edd1e92aee1c2c8cf41c585160bcc0e2877907b612c42e141c5929a22fc4a188ed030e0cf40988787236e169c2bf84d1081232cc1e481c484331e1c00985b90d9a017c5a283c50bfa44d40a280b70f5208947e9813f03f609dc3da81e71ef64a641828645073a4d34098825f05e6372c2ce82a1066200dc496902b1f02047433d85c3090e12ac258849d01c607141e483db086e079c3de8949129a247c45f846508261e3435f8ffb110221b410c8afb0813103c38d840884333d7c10c904a8827253445f8b5b15fa104a232d00b20d241d47b29031233621bc10c43db856a1c3c289439da64611920fdc5b9078a08946e586cd00be1ea42fe92991fa60b1cc6380a721860a541418465125a574c32284b90b8504fe09f9088816f1e1c2dc86cd00be0f142fe91350f6a17642dc86cd00be0f142fe8fd3044a535c92b83db0e0207ec12f80b7073907ee2dc85fd0d9a3f4c92b83db00be0894c638297073905163c385b90d9a017c1e285fd226a089494c8fd304f20b1cc6380a7052e0a541ce81fb0f5211940a2892d023a19149cf4465878a0d3c406877b09c61194bb0439d878a287ca6b92570e0200dc1ce9814886f114421b466d8b721b3411282812186631a335c5b90d9a089495498c68c634e7c8c592b50c6118f6c658053107118c663487c730b117f65a289bc8b732d1431c45b58e8a1fca2d8c5b10e3a44aa2d8cb6d0e3e2c2a2d2d37307650df618e837d244616922d4c7010e7e00da2d2c31d06f2004c9f190f7242e0df4ae9827e868b528c1a245919d021c4a2c3c5431f2915d638d8d0c8a8b2f04617450d8dfe1b72280cd5f0dda357226cc4d90e361c8c63244d998c61c7c6ce44a1a35a1bbc3768dd8827f15d43c3833d027e050438096a087371e9c39e86ff0735))) (q (ReplayFast.packedGroup 6 0x480a23ac71b17d107de09e871b1a69073620382a1027a204cb0787b9128625044a688a521a6226c45f89d7039a11d424590c50c5a0f2cc0b831b22861044207806703ee0b4c07a8f91093a05c438d8d00893b2f745ec872d2ce9122e38d8cca88eb13944e28ccb199e5e842f08504839b337c65e8751039a234c0b68f7488272f144e08bc3069355ec41d43118d12234a148c83910de029c56c41cd839a337a0eac299062104f600983490dde1b9c349813d0f225e7c6a881d522fd04f61a486ef0dce204c09e83c3082611d43fd8a1f096a1cf43449555052111d640983490dde04f44d2841308ea1e1430584710b8e1074102848b05321a2c24e868907c61df43bb832d15b2166c0538dc11071127637786eb2f3a35947348e5b186a390c18a8aa5273a062ca5a448b90260d24377813d082611d420e85c70c8e0814245849d1cbe442c736939d1c8d1276238860b0d12205c34b86990e4e427c83887130572146412c961a89171bbc375979d1cfe359472d8da31ece30d223ac813069204f44d284b50d120a5c23a829907c61a2c1968ad9014e2f8441c44758dde1eec4a186970d3223b4260848b1e7e127214bc6890c0a114423a84e509c234fc9be83dd052e00dc3468e811966145225ac6eb0dde4042209c3c30542102c27786530c122004336855b0fa2051c43f8ec506123af407c83031eba154a09ec8130692104c09e88130dce1fec31984b505231cf434482908c671a4c2728f99101904f637586ef134a1b9c319813d1f7e5e746d18c351c86110c559441386921bbc20988031a35104e1a486ef229e250c39186991126311cb668c568693004c1a4840708261e14409860b220262aa209c4070d2a0f0c49687fb0c7a1c6c209879122f9104e38d887f082524b64a98349125a30a48e649658c122b4ca7087710eda0f8a4a9c3490e3638b4bcf8c3b0272104a496cbeb0906352234ac4070786254c3fd86950c7b0f9c31e469592a61fec49683c310261c6c6788cb91a0e332c3c887b91286252c4768695122a34047bd913919fa1dbc4bf911692a70d243ed492d9026182456994e10ee21db41f1881306921f6c24d892c8c6720044d78632925b1c6c6788cb92226332c4da8d008fb71c6c68d413d90020eec30487d10ed61dc41f3911514365c84b8e87ef037a4db43868cd303c204f428895bb08651b7e38d866b8e46311a327d11d079242a223ac0a708ea536a2f0c72726f915d63938a6a855f555c15785e088a31394248898d0ef21b7a1f1c299274e2d1ca1683e28693004c1a4441d89ca15dc2e38471246217b40de864e869310241a48953240625048698943114a1c6c20383c3083a473410883092b7a0afc145983d169910765ec8d011a0e312caab97f70cd6332a204c71b167d0d2640992031282434c4a188a50f16139420e84090aee48c42f6860f02da1f6c8b983c90e4e3e9c38a828b0e360d245a64409883a114440984e52406250c47688930e3615d43bc849111a6332c97e84088aeb480c4a090d3128622943c585ed27ae05b430791f10fb645cc1e487271f4e2fdc66596c11b11114638d8be91972120c6a3441d90261074344892d0aee114220ec8130c0a480c4a090d30f161f4c1a787790cf61a3c34885ed27ae183c3ed83c908a2259490189411efa18144a188930d261c8c38d857509b2311c3cd83bb02fe361420e805722a52596901894121a61c8c62b965718a911464b292031286224c391871b08a2311a4b2c7230e36315a4a9c8130c12101ca70866d12f20a84184871b028e21fc75f8ec91d7a099c13e82731d723a1c75b803f22d924b6aaa93d70e4e5eba469d203128622947d1983d0e4e26fa3a0c29914d61d041884731863e0a649ee86a9220600cc0c1432b86561cc245dc943129a224c45288bf255922864af967491170c9443746358ff218d243dc00b078d18d61fe87ab052a1fb4a84863519f121be9d391592b791a7609c833b0d3a4542436c6ff133521560f682249077473418a97a127ce5e4c1e9960922321cb40d696ef2771204e3908dfa901b1bac37798b722fe5b4c6504501855a1402405c65d1379200e65396d31ad50b6616c87f48e8b1d14af747f59a1e1c74673479da9e61d6e38d887e8e631a447c6468d803e1cc2129c68d04a51d263e792be8d171a3c34547478026615a08dc06502351cfe00992c48e6703dc91c473181a2425237ec64510751b7e4b489668da303845a443a7811e0e9a366c0ff1b291b0e0d881528c7b0a6494895f8858b0a64c6583850c7a007c01189730d521dec16293dc8d5312445a384ec8cdb1e147aa466b87921c9c7d342d98e420b62322c08f012617ea31bcd03202d18c61858b248bfb1c7c38e8c6a855f1c9c15745c384923e322dcd64903a64caa2d3c71118261fd22d2c7b10b49094e19382528aff5e8cca383768ae718eca50445b87da1eac6dc414188b60502289c013086d14166678cc92af632f2260ce5f2b5638b224ecd932b563622245d0cb19e110de21b84c1188d120e09c94a92c221eda232c63b2e85116e38f871d189d1146640896b178510de38e871f1879105e38e8ce488274574ab683171a4d102689d83372cbe351a1f7c3e707761fec34197252b2a10ca1edc1711a010f1627295550c0a12447ca854301be27421cec3bf053221ea1c8c2cf081a) (q (ReplayFast.packedGroup 6 0x3dbc85290b11f8e0b3c29581af1f75227e12e964121fa292a30fc38710de5f9c216861f0362228230fc387085a21d443785bb0492187c44f828891435b1c0fd489f849a43f452581e5021645a412e880a90df21e42ec838710ea574421681b302ca04a41c78033003e603c126824910f2102c7db859b098611c414482370542214e32390fd234e13b43a58c1510a60ab456e4853a13a424c7b790ad207a42c485a82d100c6069c8c8483b84fe059441cc031003e08da40ed07d0a56420a409c2ad0805203643f98fb0e52294a403c12f100d05468488151101920463238b911eda416481d92a51fd92036848908d254241b2401c8010862077c91d474f8e9e5c323edc6052d151d465f082c08b030f0cb128581271a441a3a2cdf70efd17f62fe8db0812f025c00246cdacd21b3234cc6990e0a21e4366805e8d331e0c34c472d901e2ffcb6782888d931b2458c4613ad8e0f841dd95d10c251b362ad918108e6453487346c996de051c42480af184e2c02361d2490cba401c234900e8d331ebc95e82510d021b3a34ac60509ca2e6a1adc7b7128623f434a8a7f06b51a567208c331b42152472c468d88b24c7233dc6832aa9195e32b94112cad19ae3d286f52b12558c340878104a2549c8f68445201d193e582871f10fd18ce19289f70765187e11b91f52dd5178623684811999170ec7784d0845b1ebc11645b7814a043a2c3c3c308b5155e2208946869b033c26f834d041914ce8f680368a2b0c941f083bb0b6d1416262859a82c305841f580df18ea0c245f981c703665f9c7ca84d30e3639ac30f8e4482c30fac30580130f5e094486d92352f46058424e9682806b0fac06f80dd00261d2c01a830910ea2fcc0d985bb2fce1c447fa84ed0c96166a01ac0df01ba1d2c10684ed006a1b22270c5bf0d851306ae8838e896b033c26f855707a912863bc877d0d9d127637f82510f5e007c03f84792f8a0a143be96ea891734643748d1688eb384494d4449864a4e9a15ec7ab057910263018408883b0c941fa93a688271bfcc7344098aee0e3a1fcc3ed1b8a0ff4202874501c50f6e272912329b60b8401092468797016411b435b8c9e2552116c22d2dad0d6619285c28693077c5f94311807649ba15ec3f52be508ce1f095f2846300c419382492f8901f691b807c844b08dc0ff92d0842f161c3884213a43a489a0fbc69b2cf90726a568cf683271c6c102416f8c5608ca0a8c0f901e23daa09ed5c10e260a7401b411b80260544409813d039205bc08d921b014d046e0b781c902361bbcb698b1682df046c0a8813d0dde5e740f6866a827b046c349813d0dde054437589a510261ed4bcf819303ee05bc18a8213077e0a640e6868b04225b34448889b06b6085c0bc8be1065a1d0210bc2a1062a0f4c9738fc9103a5dcc44a819f0e4e0b4429780f514d626a48bd42138dde08c20b7c13d02361bbc0a889a510265e74391816f188d07de08d8693027a1bbc0a889a5102645fc391816f18ad073e2e8841c8327046c0a886eb0dde269409e88131bc21c8c637816f877e0a640e687410d1605ba0a8c1c90f22046c37786e7102604f40a88c1b30e63e643448fbf249a26ccc32828b09ca089411c84870326073c0fb90c5225e605a0fbcd931b1a244c6cc41cfa2622fda0c9cdc71b9e3074224415182a207243c8811b027a1bbc40981f704261a2410b8193057a0f2c0e78fbd1ead0af63778b4c83271a24aaa8727057a064c5db42bd93e636a210bcd771bce3d9c1eb8dcf2aaa0f74393828b2ce1084e09e81c902361bac37786930942374c73f41c98392046a0fbc11b03921bbc09e8c3b17ee301c0e7c6eb0a65064e4e281932aa907263778b3e82a3046c37786e7027a204c5ec8cb90f220724bce8cdb1996054492688a70472227a0e4c13d02361bbc3758cb919b6332c2998d1a832722ac39388a082371c6c409811b0326627420491cd0422029c11841938e3610243c887b9128622940c9989d2ade04f45ae93211699064ec4e84090f2204f43dc8723239a250c10988a50f221a4c38d8fb317ee43141e593b9102203d48e5416f865a2f820a8ccdb199627141ed862c814f0efc14c8839014e0294345808d15b234bc0e883f9052a137c38a411b827a204c08d840902de064c8e68211039a05420c9c13d023610240b78791027a1ee44a0889b062a0d6c391894d117e434c40991cd042207340e4871b18de28440c941cd877e0a64ade88390d1602340538ad91a5e1efc36641c98e461e443dc894d117e250444d90d308262ef20b7c7910f72253445f894121a605bc3ed87910f72253445f894121a61b7c38d82a119b628c45178193ac125e4cb3a81cf29a505be5e58bdd17b25e4cb3a957b05f61c9c5eb8a6b1775046e09e8407054207340fb8791062a55bc3dc89431282253445290d3113622fc15e811b26423d2c3c8835b2f2659d4a699609223203d4166852f03921c6c538917a82371e443dc89431282226cab791cd0426085c0c9811b0e36379a08dc8a52bfe0c543c883d711a660f48f8973d06b219ec7fd816f1272046c44042bd827a1e443dc894d117e250444d90d3128622948e682a1057a5cf41888411081e03d41a490c512524d5ca34885286932fe45fb89c906910c463c887b91282434c6048bed062230120fbc1cd03ee11d47eb8b1b1176) (ReplayFast.packedGroup 6 0x4dd4329887903320ab458f98fb08061c9c0dd849f0e6906661c3840b06a621247ed8fe11fd60b3407c819905420bf4444888f23ba23a4abf99331fb209d47f74199870e3f847f580f91fb60fa4205880f000a0664140820528ba07bc43e8fdc83330b341a982751fb221ccabf407f82c20e1c0a89375029a00d41fc880110f2102c9d1807f04f6193c1bb95d1246a3afc7f782312fa600c48dd8165328e05e406f90e12c6901fe03f8801070e4e8c1bb834902ca00c411b84cf0501058601a814d02a205841f5822d1aa6146c20c842106120fa42ac838726ea194c43c8199055a193c7a18feb1fde09bc7ec880b09de2c720ccc51b10923afc7ed8f431fd63f5415d8249304206643d7977e84933afcae8837502ca473c7e894851fb2021c0ce8fdd007e0b4c922422d806a05340a8816107d20fac2ac838707f2194c20982870f3a3d0c7f58fe101e23f6c24b84b71fca3f9c020991d0a3e3fc4a8c98c309e23fa20b0c3871002102c1bb93a32ba20584116864f04630d4c7ed8fe31fa210d47ee422d90020e1c9d1837726ea5f4ca2f8031064e0a144019947084e0c120b0c801070e4e8c1bb8349107505460a68035028e09441268249070e0fe4329887908160544040826104d20d242ac80e30a3605841e483e1040a06ec42442059fc23fac7f780f90ebe64cc473888d060657a415091271fb90586126838702a209841a4855904b609a44008879274610bc0b0880f0776212400290dd1fc23fac7f78b830ebe32920ccc84917622dfc5a78bab165e2e342b383170ed222da0a8c24d02a20fac2ac83e1070e0fe492982510ca621e42058353314e0ab40cc826308423fbc7b79013215a416c08980f3241d0666329840b079206ec0cc8fee837753ccc7d887f101a20fa0cccf431fc23fac12e84c3096e3f647f28fe7007e621c28f9519104213c44468fe9284e630c7f84151870e0544156816104c61e747f74161855a20041c393a3080a09341a48875085e038c1dd90dd02c202bc405825d1fde531c582416190020e1c9d184b482a320041c393a310f221247a1815104ae06647ec415180c60e1c7f18ebf10024e8c202824d0ca6102c1a48875085a3f842ac80e31356199c0788feb0a3643747f68fdd035e0224afb883d1fb209747f7414d8ba200d643c85d902a201fc1c380350f56116c1f682310f9e458c0dd8329023a0dea01ac151010201fc1c380352f020944666822d060e06ea01ac78502a202041c3835b037600d41308e0708460dda01ac035070e054443c808106b6133c0dd858f07d64dd40a684090c8e0584c53403582a21e1403f8249049a09a412d8a13006a0db41b9877f01020fac07183e106b60e1c10283c3057e5acc387841a840b0d344054035870e10b403f8249142609a4126887901020d6c2df90fd30b6075c2fc96c70e9600d415684cb216242d484990ad0eae08121adc387060f182c183826d101506ee3c2807f0376092415d8504860f444421241bb898a006a0a8c87902a217641c387ab07da52842bf845b0f9e08c46e2925510f20d4c0dd830f0c9a354c13181bd038216ec1bd832922c611e42cd91a1060e0ab4809905b1ede40f4ab98fc6860f49545e941bb870e1eac1f694a10afe093492a845b0f9e371421681b7148e292c8b4820e82a321e41c381510f5e094461684130dfe08c41848307050a0a7c11b85d9003e1274b7697c50c1624dc20a849f0cee4c220ccd87f163105460a88193861218e20b0c2ad172242c201ac38702c200d20a8c8790bb221e41c38151050e1b9c0c983e107d61e1415d81bb00de0d4c0a684090c8e06645c88d7883771b9c0dd981f0332109215dc775094106661e490fd03ca061496f810b314e191c5c89091215642cc81d89550eae442a0a8c8790bb20e1c0cc842506b6064c1f0837306da09241f583e910f2102c325814d02a20a241e583c305760ae4c5382ad20b63dbc81e92ff1f8d0aee16182bb0b321344659890e82a305342048785081609740a883c32c820afc0298a130efe1c3c405841b99664d220a8d0dd0c8e106cc2f91a10aba2e440a844258f8e523220dc4c922d2202a1adc19303320f841f5838708160d6c96589bc86b706144084199832609241f58425083606642338a1f12160d6c33744678796287c405419983260dcc1b6824907c20fac1f48387083610943c290fd03ca292cbb5810b03320d6c2ca84d086b70974b20419983320a248fa84d083331e14929825d037638ec0c28a13100d064e43c8387085a21d40c9923506ee0a1cc07981f0bb1064e43c85d9070e21bcbf385bb049a21d421688790816187c150889f0362138423381930512066415c9366833321bc06f8387081621e42168875049a16ec15081b109c2119c32584a71e8e1d2c0db819b2fce1c44276816109de11c415690a1213a424c7b790a521623f1c02380f1059e14ac8ca419382620e1c21681b12d8e13843c281c710f21b9c12e9641012a242c02996832f4a1e240b087bd128621642058199177e44740c9835a82c30e1c0b08baa88cf3edc2cd981f08ce11c4429489f8c3e0f0c1c3824d085a227c450866f8f0a43f4325866f094e484a450c61f070e10b443a824d10de16ec44f8289044e21e47db859b095611c48d290fd0b7e1d2c45082ad02f22eac84c8bb50dd24c02450d09d2126)))) (q (q (ReplayFast.packedGroup 6 0x207c4338819108212d484381071ec2018c085904d02023ed4086907701ca032c2828525103a41fc28a859d0b5e40248cd815720460444b0645158cc64a9c31490792046103499845059032232c8ec808525920d2483c90730a0a16749539083060a01bc804450593b21306386907e896b041c7b081011f6a00ec07288b1096241f429684b52106043483b82d1020e3d8403181011f6a0214085904d01ca20642608917033a408a25ac4b520f6043483b81071ec2018c0808fb50216413429781a32a0e47649c044f9a44e3d82260c81b104e206425a907b021a41dc16881071ec2018c0808fb500760214085904d01ca1304964891720f2067c804812509c213dc4e6907e89c30274152946b20e51306296852920fa41fc2ae94fc896b12a483e852d021a41dc16881071ec204047da803b010a0394914810b209a068c0ce819f2106408c7529008894f16bc80444a1807602140729228893f2ddc0e98af2893b3b243e8448b89164ea224cc3871e3d122e27283aa89030ab44aa4365ad620d9434183dd053a120437e443184220d02216c7c910f618ecb6c442b8d0a403c567412f9baa2cd461b9277025d0ed62bb8694874f0f0c9d382991f4e2634948868b0eee0ed4a16853d1a8243841d343ed87860a647d3898d2522587429e871921c240121f4c0ef231d0f66a79811b10910dde17790c326cd0ce630b83390e9d0d3eacb8c42861f185c925929a853717cc60641498b320522131c48b1a2109863c68cdd29cd08ce156811a841b022498c42058ea6153a0a6cd690236357a06ac5db0c8d0346a5f80130d86054203cc01300f2172c0a8407980f2004c035801d005652fc0a180d5294a01ac03c83e907da034206ac08d011e0fb41c38f7118ba279438d89ea81a3035404980912612083203cc5cb070e004c0a880910056024c06881652fce1c5a035c32520ca004c1c3807900d605443d8935f17e901ae1dd832520ca26e403c8387185a004ca0c829d31425b1c1f0806b085a21d4102880b04664f6438882372fce053400f91a284670e1c21681b10e320792102c079070e0eec1929065137230b4a0c829b314208143888773029a2fd4523959301fa0f52102c1610e320f52035c51531425b1c1f0806b040a017c11996632d1a098c12b93a917a50816c50851500d60eec1929065137201e4616941727b22f4a035c205061e01e41c383bb064a41944dc8c2d28320a6cc5096c707c20ab413097dd282e28946a9853f069e17ac1ea8bff1016095c136826f210a3dbc85a90a500d63f1a1a7d66327da191a130c2ad070e5b1c1f090b104de098c40583770466598a102c38709325b1c9278204846701e41c383bb064a41944dc8c2d0c0a05341fc42058c1e0c3c03c838707760c9483289b9185a506414d98a107c210c43e3814d0e2205841ea880a829b1de43b985f717e901e61c383bb064a41944dc8c2d28326284b6383e10a2a0e5c205870f0e1a01e43e388012b8a08140a6842b07b209841c3823284c30d4c131826127522f4c156880b216a427482d8f6f069e06bc91e80ef2cc622cc8da901287b30d4c84d90b320da41640d082dd07b222bc8ec91dd2afe420c1308f6d007e5e420a6c32520ca0e1c00983e1029908161929065070e004c1f0849d029b10b4102968d27da0532102c07910021f1c3e294190e1e0eec192906513725b1cb3194e30bea081224ec3870933095c119407987c20eec1c384312d8e10bc19290650362354c274966300f1085e10b85f684670f841dd83250b4a08ca244c113019111e69ec86772cb10f8e1088f8e873b1a0cb1c8783077e114414c93ab09224e446978ad931864f741f191030e82433c64b43858d060a64ab3839d07ba0e121abc79706ae5e9c8a2446784224ea222dc9631e5d113e47688930d3910d61e48448884f4d0c4584425ad62403a211c32f0efd10866338c5888370594679816288332be457a8b0308ea2bca197c201065d10563bf82030256365a209c069011614948e14409859a55fa15dc2bb14fe3902202c1ff002608da1ffc3bf0ff618f21fcc605078a0d3a1f5d3dd0ef612421d5d2f70da251721b6c5670f26185c94d84750fae25644ad895d11da23dc48a91570b421964025893d0912302a0eac3bf0f06114434184f9053258e43458d2f15b20bc49ee910303aa433c987435b89fa439425d434d819a032c1ff42af9286250447e90d3055d0d2607585e2867f1ec43d586508653147427891b8864f03e48bd923f054213bcbf64307875650ea182c8411196167c29595392b350b4e02088b1310e03bc82742bb94fe1262142c44f20a90a065ab8b8484d3199c9ae833e84931ff47a04231ad9613b2116c06300d23da2102c1b3098106ee163820e833306ac91441618a6e1d2a0a8c38700fe05349ba870502a217440cc8161055a06ec0a3864f163d06ee1c3908506a60a1c1428f6f28be423c92e91991032489c8e48fc683330e1c884858082c30e1c34c415199b205420a6c07f029a09a412d93a8829b01fc0a68cd9028d053603f83870e0a47140a68161055a3fbc1c38f8b0e0a0ab42ec8801049a2c14366865d04ae184ca2e96cf298d05861c3869902a33e2c2ec414d99b201fe0a6814700fe00d41fc814d02a205841f483eb0ab20204071819904da0c2440586090969066628d83c9070e) (q (ReplayFast.packedGroup 6 0x3d8407e904d0406055c83d80ff20ee147c07280cf1032208441188d7111a23a402b85510ca6130c842895720f212943e987eb210e1ac439c42038b3a16bc6d2900880af00940f4815720f603fc83b810700ae42020abc0fd209a03fc83b80fb1ec2041c840907d0a3e01a4072804126ee22c435788191046476446088e902ae1d5c84392f120f20684ca89273098241ca0abc1072102232c932859d01fa413407f90770a3e01a407292050aa241fc32986292046021c0ce823f0bc6055a0f4c4b703d23ed407d80ff050d07a677a80cf004a12dc84284ab20f616ac083908101ca13f40f49077020a3d842c78205210e080cbb587e521c108162918204840741ec083908109fa025401280e51dea4d4c101907f0a3a1534329873d1f59080e2f78c1321ce0c2a0f4c025095641ec083908109fa025477a80cf096e42142d582f30ebe12e47b0810f051e199c87681e90a4641fc84395b70bde4d4a012c1072102033c06580cd210614840128655209a040c52581091ec23ed483b81ef20fa080c25b828f820e42040729085244e1d7ca204203804a07bc83e80cb019a033c0839081210619548268a4b0b023ed20f7c0cb019a033c0839081210619548268a4b1f6a040c7b0803b021241dc101907f051e152c0f7908705a249bc84084fd20f641dc15082a9054a418c839805d0b290a3e101907f019603340678107210219548268a4b1f6a02140818f6100c6042483b8521051e0a94839870d210e0b443ab887123be187439b88e6851f032c06680cf020e420432a904d14963ed408194931ec1080e08390810caa413406580cd019e292c7da81031ec214842208107210213d426b8071895e236a012d08300e241f40128fb504064134081816b0b4241fa0b5c1031ec200ec0b5810721021484a8c81ef821241dc0818f61010a01a408390810a42039406780cb018e3bd427784fd0e1a1c2483d9073088e542c16581ef1102471c44191d91062540427681a9201201748118125083507be15282cb00d20a3ca1581ef20c6365c2578349035206b481181252011080e0428069020e420429080e50346080c39981772386237c257854d1ec213f4082907b20ee1d7c2639084840705ac08390810a42080c7b0810520ee0b3c165907920e60d6c47188e123822364386907f088213d44ec894f09aa167c81185db20120eb40c4435b820e4204072854d09ea1302101c1072102148407284af11c613fc2a6416b820e420429080e502d641fc22084f5326105ae843816b20ee04147b08109209a01a4083908104060d6c2c7918886b705ac83b8109209a068c0828f61020e420429080e5019e1cac397835b20f612bc47189070a9a189c27785db2a15080e8268085020e42040bb881909f105ae0428069020e420429080e5019e032c77a82d10eae2f1c39988e311c2237c82691d9104e245c1468b21020613b40d6907920463d842d09009007641fc09284e109de13f40b195d120f60dd4c2982031b2d0096038907d00d2420c083908101fe03f483b904d02d641fc0458025210e0b443ab8732804b41fc07d8f61020e420484185a5004a41ea2d2c52100825e6a012d07f011603f482680ff20ee01a40839081004a41cc165873300af1d7c2619084804b015c83f80fd209a03fc83b80fb1ec2041c840802509da0ae42cac6a3080913b67b0994320c50096220808b00d2041c840852101963bd440c88cb2592490c24690790d5e16742cf871920121f9c3858024895b1c34843416b81fa41340d180ff20ee01a408390810a4203942569933178e4214843870d20e6178c27691c102d513b621d8453898641ea0b5c107210203fc83b8bc7210e1484072854d09de1c2407e904d034603ec7b080cf01963bd424689310b3a167c35790090e1a1c6483987d32502242431385db08a613b43bf80330f5605aa256c0fd209a03ec7b08107210203942d2859482471674ae84071a106048c038907f095a3ed42d2c0ff0b4912b6841812300e241fc2568f61020a169683b82d10596055e0ab90868b1f238c257d1d9244d12b608390810a420394913882311d2163a038c1072102148425688e311c2476446c807120ee03fc08284f91f6901c60839081059e0b2c83c90730b4a3ed4038907b244e12bc7b04071ab96176c2ef80712045169607d99991ec112b6083908101ca153427a84f11f6a41ec07f85a520ed048e0839081210614842bf8fb501f603fc07e8f6120ee16ecc998123210a41fc256832920f516ee7b0904d020e420407285948247041c84080e50a9a13bc091459580c6238c46f91d902ee000c45841238cee041c8408ef5178e64cc84390850d8a1c24adb81230e3115fe08390812106148407280850afe402403281ad122e16522bfc1072102420c29080e5019e0334063857f209a040ccbb8f6120ee00ec4589519104613f4474907b0b4b64cc25690848b433d8401d810721021484c42457f810a041c84090830a4216842bf81768b43041c84080e50b2b237c2c7c54d0b0313f4255907a8aff018c0408f608abb3f6c25a907e8a5323049394515ab1609d483141578e1a41ca083c101020e3ed47b08157244d12d60c69023023e568a0abc4b5210e042c82681011f6a141428a8fdb0962055a28ac81b104e611a282c1a30342067c8419079201216bc9534157a0fa) (ReplayFast.packedGroup 6 0x41cc0448aef20f20b540239083035e01847b08103209a06440288fda80c3041c84080472106148401d924480b7041c840804721060094072805b1f6a0214030904d020604247b0907700c600ec03681ef20fa01d405f9009024660b48118199020a026483c8acd1049048e2578850820b2bbc01240bf824e16ccb054075808e07bc83e9083004a06a40d681af2046402483c836f284901b6030904d0206016c7da8047210601b405f857f0b4241f40b5907e80db03940839081008e420c290805b1f6a018482681031ec2042483b806d00e641ec01286250b3a01d4804925920f20b3c101406d895e241a030c05b1f6a041c84080472106148401280e5019619540d1806d20f20184804807320f601d43128907108a60340a44075808e420c2cf84b480e713f4bbe92ea80db011c84181a3020e420432a805b1f6a03940ec80472106068c08390810caa021429080e510c221a448288e90c4e15343ea84f5210e41fc38682d50afe245c034907c80b7041c84080472106148401280e5019603ec07f80fd1ec241dc82680630caa068c02d806120f2103416781db10c2241459086250246408a030c12706de058a02dc1072102011c84180fd209a195407d80e5201235d443291d908a5011e012810721020394023805b209a0c7c039907b00c23d8416980411032206c40f884d104e219c0369023020a4bac03a81d91f6a194c07f830b20ee176c206817520f2045c122410580e641ec083805b00c23d84169882311d2207c4338025008e413418f908101ca04147da80ff20ee050c1858653178e0774843840d0b8241e20a1c1051f6a016c826806d2046062c7ed8053004a0484039907b00c2055c0838f6105a620644609081018e176cae5907f089a33ac0a1406d80e641ec083805b00c23d8416988191182009484080cb0256060cb06806c820b01cc83d810700b601847b082d31032230482680252102032c0c681e9204641fc09581830bb6572a030c05b209a009406580fb1f6a01840c6819120463f6cc75805180a24b6a030c07320f6041c84080fb1f6a13f40829077004a011c02d904d063e4bac412882d109a23a48ef908708de496457785c120120184811446f820e420407d8fb500e641ec975882b10ce041483b8025008e016c826831f01ca499c83c4349897241f2039c073098a3d8218fc1a1033e41e4122d259201107a60c88244818b3d6c811407380b641340f49009033e01cc0318025020e420407284ab20fa147c1a480ff20ee48bc8ec85e320e6082c18f808b010e41fc811812b01890c7e012807300b64134255907d069203fc83b806303d240240cf81072102147c072922f23b2178c83980470efa0c7c83c823f210e4b34095946a863f01cc02d904d095641f41a480ff20ee041c840851f00c64b2440c845283d300940238127328d016e0f4907b018e033c0668a8320ee032c5258fb502063d8401287770efa041c8408ef5244e20648f0831f09de13d483f84470536408c237893f031e3f6c090805b006e37041059063285641ca237c025019a031c15082a9054a418c839820100ba2b6414f431fa44e206c413803b004a1ddc3be80e5019a031c77a94932b16026c15082a50332418c83990230402017439f829f031e2b64237831f2d023f6a0f4c0c7019e033454190770196292c7da81031ec200943bb877d020e42040728ef509fa07a481193272926063c15082a91fb6418c09080591b821cfc21c86932a9907a606580cd019e292c7da8107210213f40638a8320ee040c7b08047033224bc41288c10cce0c2c314806d8bb601b20ccc0250ef61ddc3be80cd1dea0a8415284a080db572c83f404780da011c2d5907c808f066483d80fb1f6a011c083908109fa167493288cd11b2209c0f4406d8b3a066483d810721023d842d5806d20f9066608390810332147c25ac4ab20f9128665d907288a748bc7b041998b3a00940839081033216ac2d7907d201213147b0952521f2466c577902286eb004c0a5420389423d820ccd079018e033c0668203209a2a0c83b82cf06ea3ed40818f610076021407285af03324022101d0790b3a03940d082031ec2041483b82cf0b5616bc83e823b201105267ed801302420522101c107040642021bac107210203ec07e8f61209a080e2d5820320f90d6e28e907e851f041c27f9080848b12d47ed41e981f63ed4081904d2b223f6c07280cb01360d6c0c685db00af09148114025804a041c84080e503d241f4034851f00ae3ed41478105020641dc826837520f613f4023845320f2133c842875f1ef2238c47091c111b2209c93284bb06b6167435885db0b81114e081904d020a41dc04281072102039416781a1259248fc412875f0a2a42121bac4c5051f015c7da8107210207a483e851f004a033c06680c71ec20d248268a8320ee0dd41478453020e420428f80e50876131c91344d58b3a4992263c03b1036208c46288e908be1c6c2a74375804a015c7da8107210213f483d80c7019e03340f4907d06924134541849686933ed47b0803b020e420428f80e5095e080c414886511b6238c1a4907b06ea15348ce84ef09ea106e811982b20fd0dd608390810ca60c2c2ed84ff06b703940659591013649fc2ae43498a3e13f49ad871f0a9d015e07d80fd1ec241349178107210200940f4907d01f6))) (q (ReplayFast.packedGroup 6 0xcf201dc0291fb6064432a803a8303093c164828d20f105dea9290f90a3e024c0148fdb000236948cd988b2b3641348119079210618ac14d8a4305c613bc843926920ed05ce0148fdb2046063c7b0800120f64c9c840853102d719cc2b1416580ea059483e80291fb60004077816b1032207c465886702e606447da86b92402577c2f9907b2106207421d8305091a40242ce81b926d6508c6cf8299077e0fca0b9c5310002158c329866303b2068c841416b8052188c7ed416580523f6c2658f61007a03bc90f907d09963d8407780291fb600f4811819d0316151c26981d9097a22c47ad907b103247649ea88cb108205948cd93052012070440e416780523f6c27785072b223ed20b2c0011b3e14c40148fdb10a24a2c0b2907715220b8c7c44165833a00046cf8165210e059c258907c82cf067404380690a5a08fa0b2c2e505e241dc83c80f524cd058e2ce859f2ba240220abc0291fb607040db81bd20124134811818b1ae9054e16f82868293621c91b8328828714fcadb85f3096e49343284029805200962e88024824713bc284835b0a9900ee07392270076207c84188671a11041e03a809da44e039c992409b8a6a010483e89a500ca0004077819f304e01dc9bb88190d62213448b92a7059241e407183cd037a05cc811407b80f63d8201dc0f70076489c40d881f104e219c04d944b233a13bc20d407d81ee01f202ad2a31ec100a60128055210216242cc85930b2e41ec2e385d5013a13bc0148f610972133c83e9085020e048405f84ba824310ec46691c1118a238cae3906304da41dc07c875f1ef102fe05f98811755041e88396fa817f1bac4c140299dea03cc02098871036208c46288e900521174231907d087210f425b907f210a024cadb82050d36421c83193550da6370204ec09d0b3241ec02a90810b8e13ec5b2409d8b3241ec02a90810b12175405f907d0876041c5b7878f0f76250c44981211ec2010404e9886824317545b7859920f604c4267908500260ab4591931d166e07dc5b441078b3213ec83d40bf8baa166483d8589000212e425b8f61210a0104c43881b118a02fc27e88dd1f6902fe5b784630dde2db204ed53f103501562cc907b020e41fc21e809d0b12132c2c985970b8e13242ea8f61210a118483180bf263a421483f924d1bfa0a1c27b80551f6902fe09080bf2461041e04e8001020d04863238b912105041e2988562820b14d42b140bf8bba5f5a04ec4ef013a02fc82640cb9712457c5c640bf8b12132c2cc8f6120f603bc02084b1116241f440d88c50051027630584ef0b1211c42e3907b2fea603c80484cb099212c47b0908520fa010401488c31192232c182882331e6420cccc90871a3a41da04cc01302a205a203ac4cb1ec101ceada880e80db293c14340618002079202dc2e50a7a49da02cc0ed241a026a02bd60b201101462918521210e34748414047808e12e483e80690996420428f80f7099e421409484c520f6408c7ed8115031606740438ef5210619540398fb500a241e493d92fb00ae41dc3af832705960b44839870b210d015e26790850026131483d8fdb04da418c34d93712b5e437ca794051810e20f48719077318a41ca023c4c520f6408c7ed81150316067404391a32106132c26784b92102421483e881d01ee19544d2806900e63ed4009804702ca059c0a881bf20f220f4871907720e60ad427340478caa03dc2ce92652382238c9a840258026051a000c0011f6a03ec7b0806301fe41dc023908300b241340d18107210219540288521004a0394065805b20e6015c150922f0722206440f882320f2219c474830703ba462481182f71641016e03181a30a42178c8ec922e80af00047da80fb1ec2018c07f9077008e420c02c904d0346041c84086550a4200943bd87770efa03940668ef504160a7c65d83a9204641e4043840d23190006023908300b2413408390810caa14840728085051e153447088df11ca209c433805703b6026c0008045007605dc8318f6104da41dc17a809e80af016c7ed8059209a0144065818d00ad016e0839081008e420c02c904d0caa14840728043032201cc83d805b2efa026a02dc051020e420406784ef09ea542c83f4059808e420c01280cf0196033452581091f6a41dc02c8fdb00b6214403082a1054a066483990230352082c14f818f022a4b1a030c05b1052032c06680cf14963ed40818f6100760144083908101ca4d6c63c809d20f641fc277950a80b7032c06680cf14963ed408184af1ec1016602880472106243481181a9004a016410080cb019a033c5258fb5010a040c7b0803b021241dc0839081008e420c29092271f86206c16782d10596209c83c908720e60ea414f870d054231e483f4059819603340678a4b1f6a02140818f610076042483b81072102011c841852120c6489c7e182a910360b441658827210e41cc63c84c080a3176c02d8051204601847da818d031e41347ed8103021201b402c827e80db00942ed805b00a2408c0308fb5031e3f6c090804702a60dd2030c047004a1df42ed805102a617fc811805b018e03f4826818b1fb60484029976909d633aa028c1072102011c8418521004a032c0958aef030241e41d781af20e601447da80fb01fe03f47b09077209a4a0432a840d10ce3e1a028c02500b604ac0658181075e) (q (ReplayFast.packedGroup 6 0x5483f805120fa1494034808b00523f6c000907b009e14d426584c91ec24214077937700ee269435888190a0a245c16480e3037a070481190090316026a027d07b002a41fc028907d0882149484084f100ae133c0274057a0f641f484284d1002a41fc84084f100523f6c025852500b6015c831869b2a29016e278804b0882238c463869708bd015e00a907f048209b483b4051802a41fc255907b087a12c4840851d09e212e4027cf61310e008ead98818802b00a47ed804f209a008c7da8191008612c40118fb5009e41340148fdb0322010c00a907b0096059427781068047008c2839081009e413402b90830caa1484028907d01ee13bc2a684b900fa3d8202bc05120fa013c82680230a0e420407b80291fb616ac02b84b9096e56dc8118f611eb6176c0628653249a191a02bc5ab037a050a028c0291fb6013c826806520460674043805700a2008c283908109de005483d8093000201b416480e30386016c83c406d8a3e10ec03480f70096245c91f88c31a49019602880010126015c0de80e3059217cc01185072102147c027904d01ee2734b0680e92012007c0cf823b0152167414983f70ca1015e01185072102005483d851f009e413407b84ef00523f6c8418057034619540ec854d0316238c81191c102c64992028c0230a0e420428f804f209a03dc27780291fb614ec26e908300ae068c32a81d90a9a062c46f9023060a598c8044023809e413400a907b00523f6c0008051210203dc01180df0a3614e429d853d20fa420c02b9087034619540ec818b26e202ac8118f61003e621c9bb807d030620648c485db120a1ca4313402380a24204027904d002a41ec0148fdb00ca008c2ce85ab0b5e41f4804851f260a00ce87d980c80470194027904d00523f6c011907d0cee53f42ed84b920463d6c7b0402380464dc47b0402380a2420428f801520f610ec03480650c1e013c82680f700523f6c02584d3310e4ddc40c88cb109a49943cc80230ca618a48118087022a06740c5813b02ea4a2c40290bf0ade0c5c33f893a80470144840801520f6621c40f88670a3e01a4032804f209a03dc04980291fb600040ab80e3059201b481186290be60a6c33286510066008c22a8295038a4eac056406d810e06740c583e880cb013c8268051210203dc84185210caa4dc47b0807d26a1015e00a907b10ca4764c438f610692218404a801520f621948ec98871ec24704841804f209a00a49328163060a011e023900880a3013c82684b102c9013e00080651f6a013c298850702d5013e00a907b01260004840804f1ec2018c07998871032015c83e853900a2038c3158c37036a420c81190790a422c8402dc2dd095a0b52028c0010126420403d804f00ae41f429c95b7096e016c804801520f63d84c4391d901ba42047b080f300c60004036907903560a1c0288a9132a241ca02dc1b302d2054c93b4057802a41ec0278f61310e208c474881911964764079806300f601947da80010976015c804960b024a06cc0b4801f2046021c02d81a9034e420c83c853b0c560feca3e405b8a3e024c00091c30592038c29e9087041a1cac16890731ef241dc277946c80af147c03d8057002a41ec0278f61310e206442091d901e6018c000959b2106199c314862b20460b2404381a52385015e0148fdb0222044c02b404f80ca3ed400a907b0126000425c84cf20fa421421d851f009e04840cc848f0d6214f4127809d20f2210402d90770ebe0b3c1bf8f6280b7024c000805b1a3a4024acd9082813b10ec0148fdb0096230c46f95c708be418c374826d1ef203e483b404f800201947da804f09de02aa03dc01520f6025440c988700f63d8204ac59d002a41ec465884124ca41f42d58177210501ee2ce80651f6a005483d804f0972133c83e908524ca048427791a480cb005483d80291fb601942ce807b012a41f42659081008603b427e92650a3e063c8e0902311c613340eb4095897201ee0328095002a41ec7b080e700f616ac841817721f2207c03b407b9ec2167400a907b00523f6c83e84271032232c420930501822074be384a680cb00a400a8fdb00ca408c0c7804309963d8483d804b013a13bc0b94065802a41ec0148fdb024a402408983d121060194258907d103a00ea032c12520120f4484181ad00523f6c0898065010a005483d804b0002420407681810a4241f429c8c3709720b248bc807a8303147c01dd59b0b3e212c46a9304802b00a47ed803b1f6a0054255907d097a420402180ed0322063c8269023098a3d842138819024a402418283d121050496092960a82cf19a42b140c58a7e113433b84ef012600a47ed8001266603140ab81bd036e070c431886110d2408c8269079104e23a40c5816726264204839870d0a9a148c84340c58d12038c32486510b2229bc5f1405980523f6c0d981b9018a4132021c0591ec242040148fdb0086060202cc4c5210241ec9938f6100523f6c021834925d620a446384fd00b210ec692419980523f6c08981152012408ca8f95d109aa41f202cc51f09fa01620c0c4ff013905de0148fdb0b3a16ccc5a900880771424000938c802b111c2ce80930002021425584c5097a130c83e8f61045a420484280f3244e147c02a881911c6232c2468493002a1ac40bb853d201216bc841803b209a060493b418d83ea) (ReplayFast.packedGroup 6 0x1dac4c440758c5e036c3fc860100ea01dc2fb84e90c0218bc3fc80db00ea01dc2fb94b107861f443b587f10032072c6df8d290e1a0c3486a97f880ef1dd42c280a10fe101d63fc8601266e1dbc87f404f809e17545da8cd91821013e2e3807500ee2e2c3c7807d012a2ea423b8c770f6e250c4a58859122a027459f804f172e25cc32e8aff0262164c2cb92af16ba0eec1f08013221d013e3c787b7128623f40279121218213cc5b6409d80ea02545d4809b802601b44b691fe812b01f408d806b01290266277880a812b046c1a985c700ea2e2c3c7807704661edc4a5891500fa0e5c4d689b10ba22d7457f92d52296197c91094f727d6185430c80f9059e0f7a03ec075169a171c5c5807715fe01f45d4811b055a1ef44a189bd11fa11c46b38549172d01f603a8b4d15fe01dc2e38b8b0f1e11dc63b87b7128623f42a48b9712e604c4a5d807a80ef17445d0807580ea174466c871b173901d62e385d500fa01dc03a8cd9002602544a18893317a01b48fd871b1696473459e841d0c7101d62ea807d0b8e084432e8075012b1ef486880ca80eb08444a1871b0cba01f45d386ed0b8e2e1c47e8013012a26f43058075172644848b890c0812b11c4986407780ee3364423407d80265c2c03b88472e16025403e86890ba2171c39e87a701360264286409b8f4e1a2439e850d04a2046a04cc23900da1e3c3db894b122a250444d894311fa02641e4973d04a22cf204ccf991c12134c3078629218257ec5c9984b16d1025603e80770dce0ab43778c77167a2eb4009873d0f4e49344d9806d0472121c25590d112862504449889b2e7a0f2470487ef0c1e1f1c8a9867080fb171c03e871d16c901f6b3498a880f7004c036407780f611dc3c580770f6e2504869871d263a1bdc03e86832e1a5d7c3938b6b2aaa013c5ca407d8fa617442e38b651712073c5c8963280f71c6c3c580770f6e2504869894311fa1f4c38e85c716d22e1cb86975f0e4e2e9c9be81cf09a65a6203bc7d30e3a1e2c2e386ed0dde31dc5b48ba7039e1a245c987bb055e15bc5c3406d80da01dc591406db13a2ca4277806c80ef1c745964075a9b615dc4b9804b0bd901ce035811a80e311a46be406d955e2c8a034d7cf0d4d0196302959307aa203c07f828280c31ac447a405b8fa21dc41d840598f9a1dc41db40478e7a057c3d3804680af08a41c240558d0612441118235319a13ac01b40518ad20aba027c78f08fa322c890969f0a8e134c892404b80a65a22023c68106421b94a2e92f280871c6c0098b290e36321c5bc403b8f1a247435e4033b16e098a011d889016e008c8848c7c805306d4c2d40238e3e386a00cc62f03960bc4aeb40158ff657c2000c0191ec2000400a907f096212ac840805120f5006625c80018046006483e8033209a005483f80291fb6010c840800121d63d8401e85568003010c84080230066413400c81b320fa005483f80011dea194c01d80471f6a03b427a9894808f4dc4039850f187100ee0219081002a41fc83e852500763d82021c033209a19cc019904d003206cc030403b8066413400a907f00523f6c01e80f3029222c483d882311d2153427784f5234e3ed2011c59d0066413400c81b300520004b05802b0252049c04c812e803341f4019904d0002402400c859f2506420a00cc043002a41fc83e84410a4a00ec00a907f20fa402402180470882149424a802300523f6c08980690066413404580012f8e0564acd919b3116066c1a99083204641e40478a430d62421413a90630092135c46d801903e641cc54c91f9075a18fc0c24047802a41fc22085252b05008e804907d002a41fc0148fdb1ec200f4011804f13b100eeac08842804700ec7b08043201241f42ce859f210600a47ed803d002a41fc83e84410a4a011c84080f3004622c2023d07d0066413400a907f21de011c2ed850b24fe01c47da403b80523f6c7b0803d00864024089801520fe41f42928033209a41ec01d804b2106167402a908121de176c93f931111b5015600a907f00a3621c2948818808f00cc826866700020412021c0291fb64024089801520fe41f42928033209a000427780432102011c83d803b210614d40b3404b80964c14027c8d111aa43e441180b32f8d011e02184bd2101010e277801520fe00cc82684f509e23ed48d3907a806700cc02890810caa005483f804720fa010c83d814909723d82023c047008641ea023c01520fe110401980512102195407b852709e205242a68f6111c6011c8e081ea808701440218fb50066420432a80f70002131402a88e3009d014601981a3002a41fc0148fdb097a41ec0258051099612c47b0907d01de22c48ec841280a3014403a40478b3a00cc307802902c6167c0234051816a00a47ed84bd20f6012c00a907f0066149c4588819096241f49bb8305201213240288057210a41dc4d2815d0d61015e00a907f03723f1402c405180020b3c16582d120f241cc8438091251d013e091938c806700cc841404380523f6c0c880428067014483e801520fe00a47ed8057009e16742d789d90066402202bc01520fe014483e84410a4a01a404580291fb6000425e84c5098642047b0908501ee00f445889a500aa206442888cb1082123c3588a4320f20684964995120e62c940de81c12046402408a818b2516609c4518154809f))))) (q (q (q (ReplayFast.packedGroup 6 0x2241e1866d1552044c454812d14e6259414c81511f9a1e1c02c8ea9146605fcbb481391d75054654d89ed010e022c0428ac1272e240c42f93b314661cc4341872115ad04b61e180ad1002021c0428089072e57fc1cf83a114660f2418d878714b60d0c1c19335025a061c21791c905623e72089c9ed015a2004043808b010a217448093b3272e28cc1c68ac0815b02b44db8013132e044c2ea898e822701b49e6813912dd02b605681670226004c4b783bb0ffe5b24c0d860500da054454687250e42280404a8aa282a3021c04281392766216c47791570b9e264a089c01302a2044c38f871d13f61f6c530411382a2044c0af80470b9e05a20afc087010a57fc454885d2766057a089c1510e3a044c4c586032d1615dc2e484e5076a4f5c2f6817b12e1044e0a88a8d0e361f6c089871f1415057e38f871d02bd05a651b8a2900ca270a0a8c08315ca2b1c538816914b2004c0b58aa70b9205420b5c087010a28c4aff88a9276a27a20b4c08701120c6c1eb83a31156257c8fe85cf1569059e0b38ad70e362b8a0b3cae302ca442438e8a9a82cb285438f8ae2815b021c0428013015a28cc0b28a732bfe22a442e89ed2766065c554813112e6059c3c28603220228520b3c72315ae1c9423e8a9a82cb1fec00983bb08ca2adc4f68a33010e0214c0d9137155102b600980ad02ca27d43ed8a230e3a28c20b2c01302c71c7c51840ad815a1e7c39194dd1345057e4e787db138102b605689c10fb6273c38e89e8815b02b4301968b12e902b6043808502be065c056885a82bf04e450087db151a1c7455340ad91de44a4041913b066e1d9c2c68a45015a28020aec299131a0fac8b5871482b34e844e1415780da22dc03b41539c3a16da0a4c3d902873afc3e8413b8e3a1c846af41338c2e1ca432b854b0e360db2097c7ab077e5c1c1fa97052d5a06f431887ee824b004c596412386ba61ec71440bf817e2ebc5d386ef1761048624f8b54822b314c08d8c5880cb1c7408a81230896049437d87a102424c1c3448397025e139414b83dd21ba1ecc1ed86e109520192097c1250df61e843448123024e05c42a4910511fe1c9c47b86db090e3552093c71b1725049619c812318210456091812106721ca4baf871b12b2257445288ed11fa24542a48115024a013c7114125824a175470941258fa6073c5bc4123955e0486090871b16d104860908b6b024604942ea8b6282470ce4091812117620494b858dee824b185c3ca812512222564b4b412591da436488b412386722e92090c7290e365d7c4ac88a511da257448a8115009e2d8a08ac6170ace0db42c68f4d0cb1044e341848b0dea0fe2086c0130729041e3739404820b1d8c07ec2ad0f7103de3c880eda2522514b6684310f7101de0768077169503b638d8b4c81d310d42084095a97e0252072c69106b1001e080800680eb638c03a40e18eea169a06fc7832365036e322863681b30c9402a892a819700fc4b08408818b1c0cb79838b0f4a1e0c34194bf26364ea498e80690cd607ec1d584470a65030615687bc816f0ab490140b58d0652fc2488d9703aa6332059c79f2be902be1d383ec815b0e242c340ab861241ac11491da808f011c68340a186261dfa023c0a1082e442402340a18e363412023c0a11881005639e87a7002a011a050c71f1a0d02762348a34812b01541c240778d061974b8d822908e6087a03ac60b0d0d0096b5b865c803f3a0c1e78de480331fe431780d90bae007cbfc94b1004a0ff43d580190ab1009600f97f90992004c03a8395003e5fe4012862f0ba212f426584b1263a0f647f78fed1e863f947f38fd5017e19d200fc0250c5e1fe403b96ad0c020ff4a5887ab013a274458a8133265e00645258a4f012a004c05085f526ba00c400f870d0e0a20d424d877f0f9a0b0c11b880a8143004c99b85830b0a1dbc31787f92d5a18041fe89d1265e01d4a58870d0fa21d441e3409d80ea375204bc2ad017e2ec204ac01300ee19cc099932f0c5e1fe4b5683fd00ea18040f189d10212040c07e80950e1a0b0c3e8876f0f0609a4018801f046e33a204ac62f0ff25ab430083fd13a22c54009932f0f5601d4a5887cd085a0f1c14296cb0e1a0b0441a849b1c7e1dfc2c28cf50b8501f6300944280ef025403b862f0ff21fccaeb8775266e06c4a58829480ef0254994862f2bae1dd499b94230ff21fcc30085f70e1a56dcb0c801300fa01dc03a80e50216040c07e83950ba20f640028feb1fba3f847a18fcf1fda3f9c0428521059606b42cf8570812b01f403b8075012a03f41a6849b1656083a03bc07502124a5c03b4095836a01d40f14077821218bc3fc86012bae1fcc3ba82e50bee14f403b407d8f0601d431787f90c0201f42fd85f703621dd43f88951074a3f3203ec4eb0c021e0c3fc87d10cba08a403a8013296218bc3008425078d01dea58862f186e093c96b933680eb52c431787f900ee01d40ef8d2903c216d4071407580ea1584bfc407580fa5fe424d8075097a492203ac5d100ee01d46e8862f29425864bfc82b30ff210cc08d8749012a156c0574095802653cc2ad809680fb5fe403b80750c5e52840868dd10026586424d80af0ba212f492481470d92046ca79809680ef18bc06d860101be01dcbfc853113a101de3fc80df019e038431780db0c02274429e816f0fe6) (q (ReplayFast.packedGroup 6 0x276032801528020884041822f0df20b5c1dd8087010a59a404e882f15b236140bf83e5076e02c47d48c1509d21c346a98fab0eaa3e7a07bd66b1351005600580730236004c00a8a2d165a168c38f89f4802b002c039811b004a0054076d0cd14a10056039800b0236009407b85a3030a1e4400a8a712bfe03b44534015804a019400587b90dda00544d441138e3e27e207bc00b010e022407b89a92e661ee43768ad1022629c207bc00b229e021c0448adb14ea063ca00407380160304012c0651286229407b802500e5058e4528859010e0214aff8162826b2944b668a2c824b580c51640d191fa2294043808b025e0344aff813481a323f44528a632bfe04ba039c00b15a201cc53895ff024900960098943112603440124187810e02144e393b314890096518802514b105bea0089a8826b4e5c533412f810e022c09740f792862294032800b01ee046c09a816f0026061c1ff816b914a021c044816b1432465c50e4187802628b4aff83ff14d105be4a181350016046c452816f14a22b6c0c5818714d105ce3ec946902e5062e04380892731061e4f1894311fa224c42c8087011602140098a2d27665b3455182110cda202c5628451279e2af20b9c72730ee26a20b7c135002605bc884871d144505be09a894302d6224c0419109070a01541089711125505ae45295ff1126009451d416794c201d45314163a766272209ac00b02361c7c50589f90cba250c47e8893010e022c1088135140e4e5c500871d13fe058c3fd8801142e4f3c50441638c164f94b6689f4826b250486981350e3a27fa09ac6830f06002c33d860507ba1c9c175945d026a1fec1b29747142d04be5139397145503de032871b128603444528013145a57fc0358a6880cb2a1c09780f7150e002c0b3894121a6058c544806508920f244099469030d01960b38943114a01920b1c1671286229407b8013083a058a0b3c00b018203de0b78a8701ee04be38f89fc81ef0cc451e800b150e020c0748a8501ee229c0b181d502d5044e0c7865c81d3046c00540658026058a02cc01313e9002e02c800b12e9016638f89b08017059c04580650016004c3fb80e90226172402c89db13be270c4ea90c111fe240c89488ab2bfe27241df812f143e271cb6682110589016600581670226172407487f70026019402c817303162aec53e93a110ae474caff8a67077e287c547871d157d062e02c8987001603a40b3899d010e022c9d081d310ae217489988bd203617920b9c087011602145158a21008e28a40e9856f11f5044e074801300ca0164043808b010a044c5158a211386011c0d4856903a623ea089c06512de263cb51899681d3059c2e98167010e022c074885b10ae44a489991d302264e5c2f3856f0b9a2a7a089c1670016004c03289db14562a84aff813914ce44ec1df8a4d0716446a074c01312de044c4c7400b937603a44ce8167263601944cb80e900161c844d14163944257fc52f400b82ce0164043808b02c629dc4cc83bf0016062c53d88a912024fda0b1c0870112058c48188ab27e205cc1df807682e7059c4cc898a82c7021c045939727ee05cc005816282e7059c3fe87810fa226643038a8c82d34e5c55340e992de01640328167010e022c04280e915862a240e988fb0ad215bc55685c9157103a60328013010e022c02c81732742215c89993cf1456217445e816910b644a40e98199154204e4b2980e914990666032808303320e7455f871b157906660418a8f058a1c841088abd2d9a0364526406580ca06640cd819902ce01640098019138628840de8046833306640b38059010e02144b781ad03721fdc0d88a5f077e606c53c93b302724b620d8c96f0362059c0dc81bda742074c42f885d123222f420883c9032106c60d881b980ca26ea0d6c19900ca06b453a8ae50e3a114454e41ad833226040b387f70f020efc9de8605035a290438e8a58835b5c1c2f596ac833325bc0328167033206b40d885d3159106c600c899c835b06640438085035a004c00c8047275a008a0d6c065010e021455681ad115221749d9819a835b0194aff819a833301940b98167010e02249d0885723a657fc1cf83c9033106a60098a26833306640cdc013146d06669d0885f1232064615b961882e701644c3406582ce1e0402c81910332272c54381730c0a11442728a5f00ca29ec3d1857d24661a54095877f0d061c6c5424173833201640b941998322021c044896f2742215c8e993f10332066c54b872114e20254568419d8e4229420cdc199010e02240c8896f2742215c8e993f108a229c20ccc087011206444b793a110ae474c9f887d30e3a1c6c0cb845114d21a0cb3483c4832f298404a8a92832326742eb8166831f0844b23418b82ce016452f8a77150257fc1248a20830f15d44d4418593f21c7c52c4183a08e40a435d904082f7141c9ff4177a5f21acc98140ff8d763e9207dc08301c60d4c0438089244a40b452580fb01fe0d8c1b08df082eb2b6c3908a9c82e705ac543416f802628820b5c71d14ed05a6043808923a605a453e8ac327e2299a0b4d1d32266021c0458089279e179c9e58a7482cb1c8438d8a9682c72ac438d8ab482bf18b450c415194161c7c568412d82c627d2056c9fb0e3e29c202cc0ad0bae0162089c087010a4ecc036405982ca27b40568801010a) (ReplayFast.packedGroup 6 0x14c01c871f0e462b42029c0031126002c32e8211002600e438f90c9146100e60018893001627d4b668335020a27e2012c0250c5a57fc04e4025943a5b3451d401b914a224c04380890ec60e8419a8a1c8023002c006c11b0269000e009800d000604b2006c00d000600944a090d310b20054009801102b2011a008c3bf0532005400585c5134228a45968a370f1e05cc1e483d308922862006c013001a000c0128785114a00540418087011228749f8862d074228dc50c83130f56004403986830cba58dc3bf822314250046001989c801b000c009812c80072294aff8003015a00340018331004a229400882110036049423e95668037000c45295ff0e3629c2008c4ef114a57fc00583310b1223f4449891b010e022c19d83352d9a04c43b287671476059c15681250d3e11646b385e714cd003600188a52bfe0cc4530872513f61c842d181248007009447e8893010e022c05880030022006c108833b066a04c43b38973001a1c942f38a8e801b021c045800c8037000c4054011800602c4012801b0cba0044391872113fd006e22c8211003611dc008401b8016224c19a87652d9a246c391869f055a27e2008ca0b0e4a2a4a001c02508e20094449800304220cec0988833066a1d9c041860b0162166c4b9857b201e0042001c0250c1602c4449800308fe559c8a9801b09ca004647e80870116004200dc60b112611fc8a988fd010e022c9b4805312e6004603a8723001b179c5034003804a182c001857909c61a3c235845709621442001c08311260094076860b0162252448f80f7019a0a7400184710035000e04180ed019a0a7401b8a13062a003405c8087011604c408f811d067617b407d91ef248e02a4407932d22ee033c00180391ea2032481b4003823a047c3c2800b0022000c043870d0e1e142432e97a502ba1ec43d7833f055a56dc4d48151030604f407f90452006410c7a9859f128d04f63b18765027a1afa0a8c015010e0da41b9901920721034819413d801a021c0c18ff9204a060481340ff8d763d3c80e8fff126640d207dc083053a00dc08f8785002a102c00587b5010e021460a8fa10e1a1c3c0868fab1a6e5e94a7289a906d256dc07f8f9a819b0c543b2808302a203ec0669225023e00dc32e813d02b903ee0418087011602248178717023e1c02066c08309be1424ab3815d027a00dc08f80a922ee0ee406680fa82bb05940054151862a1d94305800b01064f7c0a8815d0a12006c09e8165823629420aec08b0112419c1998fde82a302140448fb10666001209ec00b055a020c018832b0d22094c09e823913521c9c01d40f7816200944498083066e04c49ef80f714260394005811b02a103de0128893066e04c466140ed8efa0c4c19b813110661fa456c40b1802a00944a688bf1126020c14c80b10d160a441df8a1f0c16005400582990816084419d833502620c4c9ee93a703a20f2420782f3165633042cd85090e2a057439387e3102626ea058c893004a002c03283bf1282434c04180b13036202c10896ed066a0c4c9ee93a702fe0f241a289e10fba1c9c6958174816302c4108880a8163224c012806511fa0cd43b3816500eb021c04585e7157901961c2821106760cd4098831300ea02544954025914a009402c8065151a03b453184510162442455140edabfe06a2058c06500b2253445f8aa1035223f44498087011602c4108967b06690196012805911fa2164043808b010a4e5c03280ed0142004c09793b313b503b60438859010a004c06cca232766273a058c00b002a0cc4068888b02350286228801302c6627451640658116021c47e939700b2229488480130d26288c54795ff032d016603280590e3e004c0438859010a28c49d989e880cb280438f8aa680b301640438859010a0282012c721004a01940438859010a1c9400989f501434ecc4e0406589de202c108806480e7004c092406589de224c42c8065002601ccb66818680e723f44528015010602245168a19025e431402a8a1c80cb13bc032801300d723f445280150106021c0448a2d025e1e0c3418235044603645e88a1d27e228dc1d087ab01410196012808709de229442c80852bfe4ecc38e89e301060364538402589de229444980831546197410887251402004c51396cd2bfe291406c8a62802b00941088014804b01cc005806501622b4408d80131462021c044964700d629c200ac0730016009403280b115a2046c05b8ae5002628c43d587fb002a021c1c39255196e284409f8215203d02c60398015004a002c55f87bd002628c4005808701160ab41a08c8b14b208441148a112d9a1c944488a97226611f40b44073801600943dd800b00ca1e443c5878d135201cc04e801330ba28da04ec013143101ce005878d13521e2c3c7879100ca01cc04e8a4914ba28ec1f3873d262d0276039806500161e344d4878b00d6617453a4073810e0224aff88a9120201ccb238211013a1c6c005878b0ec20054032808701162b6c55e94a10c1e17a204ec00b0f1a05ba039d5ff1152240400587910ec20054043808b0bce293200ac00b00e6005452c8791004a1eea00ac00b004a03dc005801500e6046c0128083013a15f43d680ed05ae500437c8681045e327434284a304b2022c04284eb01623f02076c0ed0015027600580730236009404e90d11561))) (q (ReplayFast.packedGroup 6 0x1fec04687850056182c87f8638811b046c69187b5017e046c3da83d90f6e250c44988ed2d3a52b4677407f87fe18e203ac0431c4100be37f9744805b004c015c80b0422049200ec11f002600ac047802d01220074a4f82371eee202a015c02b023e1ed43fd8013005e0f0c92a981b07b100be00980d7005604c431d811f0f6a01fc1ec92cb041d00ae03a81271016035c31f811f0032004c016801d005600bc0468093018e528c11b814b0ac6121492a8ff302362a52093c075011e02447bb407581ae18ec03a811f002601fc08d8d4d0f76250c449815681af1fec03a81270fe20fc406b880b0422047ca50811b00260492093c013023e1dd49eb880b0422528408d812585b247fc043c13b1a7501d603a83bb023e1fec0928087041d0496096812707ce63941dd89b908ca047c00c87fb0e86354ca9b8125023e01d42f893d7041d04b6320817d2d5d049e08f81270e7a1ed405f412787ce63941dd89b90236047c3fd80130fde021c3d3880b316e486c280407587ce639403a4125823635340e3860f223a2e7206cc0d9086d047e32e8cd900321ed42ec857308ca18ec2be8683023e1ea43c180130d4a1dfc197915a823f1ea43c180130d42108c9cf411d8c8a233a089c799200104163c186810f422f6a06dd6b101b503fe060979881fb52fc0ea40f5991203f42d18e3c816359d4b04852f07a60c5445f8899102a103c20896cd223203d40d180b081fb1c6c72140a181f2148405040fb8c361a0c38285a3280a08aa06fcfbf065a037a07bc763066a33ea076c6df0016310a074c0e906761c7497e40e99af6120c5f740d9a3f6087a068c71d19a103362598e668007000c14640c980061cca05ec0031f2d02ee00192288173000c97440b7800647aa058c0032aa502be001923e815b000c40440a9800620c2050c003106d027600191d68117000c8bd40898dee4082043d3af227101963df84a480af015c5cb405992da47ea02bc0850b46015c042805900ca021c02b871b011236442e885cb1c2638bc2218c1e81131fe41df8089143e172c7098e2f2c7e307a043c08700ca1c6c6e6809d1c5e171c045409da1a2252c4a68915117e392c60f809583a65912045ce132d82307a044c71d1bf1021e2d1925502362e4a03ac3e703da02ba02cc059010a168c03a40858e3e2c42041c7050f560c941fa97f10106598c1dc40838f061c2c3bf812909b501d638d8e5680e761d41f387050f061fec66c868329d65014306866103c20c743f9406b84421c143419249043250140c6406580261c6c38e8cff249211cc67140598baa049c009806d00261c1c02c8bfb15ed01665ba868d08ce55e202bc0570db2168c72c40579cbe1c7c648405580aa0a9c1548f0480ab3b8c1528ee4805310cc01440538f8a1f3421992c080732a2c1a392dc8053173c086402590920ab41ec401b803600943ff93a30bae00a2012c7ff2819006eaa294d10ffe0f0c18491ab2682091c1434015a3fe0502008c53506f1003ec528bab0d8e44243e0400d943e051a005c71f1659000e005800312860304001894300164334007800d01d2294402b8112801f29640018943219a002a006c00d001e29c4005800d001e28ec00189430f221ee43738a750dde1bb453489a905ae3efa007c003128622740058015001e1e44c0b87b904721b9c008819b0026493451886ed13510046044800b002a003c04396470422000c4a187910f721b9c45182f3113a605c11c840b0f6a1d1a007c0031286002c3de801314320224043964704220d040ae400d8006250c005800d2406003c0438089002a002c3c59613000622e490a875514b1003e0438089002a002c3c596130006250c44e800f017a02ecc0b88a302ee480a006c0031286002c00a8a3b24062564b3a88b92f261d545384003802600e4001800b001a084402980110036107405b80fd155a1e3c2e38ab88037003410880390022202c00a840b014e0732008c8a5002a021c008801b02be287200dc0110006229400595ff219a28ea008c00d0422014c00188a5001603f43c780112bfe298c2e38a648023289c2e38a28801b000c005801b001a004401c889300aa009402c8a19148201940ce40599126004402a8025001a00e4001800b0f225b343dc86e7023628b434180952fd61aa2012ca272d9a2912006c02500aa00e444980150816002c04181d50019015601c80031126002c20e80b701fa431c51b40258006002c00dc01b114a224c00a80870049004601c805500e6004202ac0590116021c47e93970b1200e444980d1025e1074b668a4c8023015403580550006224c00580110037006c07e405580b2014c01c88930106107402a801080b3014c01c88590106021c042805900ea027402a80a10e4228b49d989e28143021c04280d8813b01d4452809d024a1c8451195ff14c102760298229007101ae34980530b1200e40b1806b02d501d601c8073a212028202cc08b010e23f49cb85890006224c005812f15865b3405b8a4c80a7022c04388fd272e162401c8003002a102c00580531016028402c80d1158602dc0e6405980a6162401c80a701420342029c00300a500e601c805880a7002c1a087bc8073004c0298003114a002c01c807313ea284450595ff0dde539c4fd87b913521e443c7868913f2539450240738e3e28c410a8ad08073) (q (ReplayFast.packedGroup 6 0x3ac15482fc80331c6c5bc40158fee563a005c013002a00b420e80190dbe00740168015083a002cb6083c0803b00640168015083a0ef200cc02d0182253445f8015083a00740058019002600dc01a8544806f0124596403592fa5b0407d8e21141e31fa016c00b00d600640098035023600b4009801d001600640358d23002a1ed43dd8943129a224c45f8037014e089c14c83bf04221a2c69783c900b201c40198cb5116a4ee466b4071ad9a4504698405982362f948c391cd17a900de005801d0032046c009806b1a461eec4a688bf0f6a4aec02c80371781016608d8049916a0d3c66b4037806e5b0407d959718fd00deb6081d301f500b6009800b00d6046c3fa880b0422046c3da8037239a021a00ac01d001601ac00c8013002a00b201ac11b008e008c6ac8e651846398c09c86ed2add00b63da8035005a00de8c396c1024500b601a811b1a461ee408d894311265a74063894d117e250444d88a5005a03ec03a8d42806b046c6638cb5116a5a1c66b402d82365b04b3080c715aa2f940248c02802b002c009801510160844060802d1285005600e800b00d600640098015004603ec02184ef0182253445f8943112621644a082ad165a389c7108c191b121e3433e914103a647ecb249479059e0c642b2819502da05c42f68e14802b002c0098043165a21fcb30400b8056004c3c18683297e0054060894311da002c01b8059006a1aac22c85e1012100d6009806b002a03044a1803700b2002c34180d311da224ca5f8211044208a42d482e1200e139407b864f006901664498073101500de34180d3002a52fc3c1802b07ea0c943bf8037101603841108bdb010500de01587830d060054192877f0aca0fd400580c1128623b4a5f8037057a0e041b5858b08561164ab4403780561e0c341877f0aca002c00a80c1128623b42c584592ace0974352400b8d06034c00a94bf0f0600ac005821110161a9c35585e108da1dfc02c83f501ca00dc094874504ce567202cc0150b460162005c01d01f6006401180150182253445f894b122a004c0058071165a02545e74071804603044a589151286224c15691fb066a36245f887630b71002e00a80c11286224c009841d011a002a00ac01300e201ac00a8d4500f21eea00ad24908b2004c341806b00fe1b9c1a0962704220294376973f0029029662291ff2c462f9a03fc01300e21ef403cc94311261a0c32e973f00e7168c0394049809201fa038c071297e00c44174071803a004c341802b297e1e0c035807125ee1c149d480690d4a59b41088459016a35f456c8d4f0efe2f6c2b290510f76250c476858b020e01e2038c06b00e2353c14c86830f0600ac38286a5280a136c22c832d0efe15940524071a97e1a0c01587050f0601a403886a480d700ac068806a81a708bc32e40d186421cf4a8994012cd228d437b81ff08f211ec565822901bd033e009989c818f46f45ef406b90da004c08d806a802b005459640a586961eea051c015086d0246ad3877e80b32df400980c11286224c048871f00b230fa048c71f18c101ce10880d8803301cc04880c11286004c00c804301da01ac1de8723089e3202048c11b00e6023e009806b8f6a01aa039caaf00e60064289407380260064405821100e603044a18893011b193c19d40738032023440540198ff20064015801300e60ab40608943083a172c04780910fe2183c05188fd165a1c745e68cbf19c26024671409180e6004c00e82ad0182250c20e808f014a253445f83c90122071c0518b2d08220342052d4bf01460b62048c0730c6a158404840a39016084444991fb01d102460398635019e023c4058211002603044a188930ff200640158091057205143f586790f96028c97b823106260cd403640a3811e26f2048c0730c6a0ff40678e1d0102043a047cad300e60ff431a80a50abe439c047855f019e13140a9408f80321fe403982ad003a172c56986350abe029401580c1128623b44a688bf21ce023c1e494c4811f116404881c729ee023a048c4590abe023c20782f3098a16da047c0fb17fa162a039c5a3003a1ed442a8073017e004c03680130f6a0f64ab740738b46046c047402b805601cc04880130b460b62048c02b002601cc21b402b80e600aa047c0431abd01fe8988ae106fa605a035c043257500ae03f806b0f561e24047802b0236202c10891f315a9023e03f820e811b084400a407f80d61eac32e82110452005203cc0790017002c61f4079a39a351c38f8c5080eb422c60b40738f5601ac08d80130f3e01cc03a92ba80e701ac03a804280571dcc3bb802a80d71e7c007402ba74e1f9c9d54005ac0e0f2c002401d8056168c039802b003a01ac32e40758ee65cfa039c02b003a01cc1f74035a2ae1b8c0e4402b8056495403a80790182250c449807f002602342e384710c165fd401a408d81da136432788b680eb00ac060894300fe004c4058211005b224c01682d923f6028a016c80b0422224c16c91fb087d00ae08d807f003a00ac016873d00e900b6009802b023601fc00e87fb252a02341e1866d1676051c01695c115a6213c6559135027e38cc6188036811b00ac03f811b003a0e6c03ac0130fa6015c3da85d107b201d4a5688f311e222644a5969d316e1ef2015c01d0ff600ac39e868930ce034a015c11b003a004c03f87d300ae) (ReplayFast.packedGroup 6 0x1db43b587710ede001ca9189b31bfe015402d85171015016e25889a50202038c022855b2bbd011637387810ede011415697a90c21011601687cd0f8a1e0402282892b5a04340df81b3086501560168e9f1e563c448f28f32800f010c014808700420bbc29b8727008201ac984805b000e015202dc0110f961e0c3e687c501060ab404890d7011a0f2402d4091993e1bbc653408d8f061e0486b811b022a0f5c63140838f0208e43b887cd0f0e32a4624825118b20c5436a83c90762108202ac02d00aa3aac75382a31d51008617780110dce010401687830eda1dac3e687c50f021e140b0828900161fc41b090c304aa0afc38b80210cb605ec02a8eab01063a9a043c0110962010c373876b0eda1b6c3c087830e2601be04b90c2805312c402180110dce0104016866300520a24373876b0eda1b6c0378361166101be3b5876d0ee21f343e287ef00de1c4c38890dd2b8a0eca037c02d0eda1f34163903f0e2100a633180430f021e1417780290bb101ae3c087850f06002c5e9404380221b9c020806a8053010400880430a6a26943e28a4700de61640b0802d0f9a1f1400886e700820a241af802880df00b43e68011134a01043c180e3196604040dd4043934a070c1788cb310150046020802d002212c425e84c900e63c9c7508f131e5a4dfc40c88cb00861674af093050d5e14ac2968f3b25e23cf2021c4c91d42010425e8073005a3c4c9bf8819119600443c087850086198c2ec40438962132479684bd1e4e10ec3e587cd0f8a1e043c28f3b0a56123c24686af0b3e3b440df806f093a010c29b92df05e2002c4f785590bb1010e0df86af0ed61dc43e280430fda0bb41b8936321865722008c01109923a8203ccea1003b099c7494011803a1abc016876d0ed601e425884bd09921b8479696e51e4e3c4c177843b01e248b440c88211196223424797e50a563cd479d8093148e004476f407980821324777401d808200742648ea11dde00fc79286731dbe12c403c401d8f8a1dac00e87f10082021c8068161099200b47508f131dde3c9479d8f3d01e200fc16781af0a5e02ea043c76d0f8a1dac00e87f10aaa3e5481f84ef008200b42648ea11e263bbc75882132b15020e74292751d5101fe74b8e991d16009c746406b805a0a0a00ec76d31aa14d43078041005a01ac03984c91e4e3a847898eef1e4a03c4167801d021619a42b184ef1162206440d91d911962304413958b1d6240fc79a84b11e5a104c49a97e524fe06ac0d387992dc1007601684c91e263a840208eef01e201ac0398edf116220844468283002300b47898f25081a0b3c3b887cd2bba46bc00e8f0b05423ac417390dd020200441d94079834200b478982cf01e23cb445880bb104214b4292888d1e7a3cd4aee870d1e1501ce01a8e97009a3a2a035c4a9097e01040168ea11e263bbc7928f2d01e200fc0358a470cd2403445884ef0a16206c75888272b1501ae750803f005a3c4c16787cb0f061f343e287851dbe068403585251e6a624c22385031d62303c103849c80d73a840168f1301e202ea020c4bd0081010e77c98f08083010437380430eda1dac2589759006e010202ccec30d6a3ae2020c4b100861f2c3e687c500b201ac793804100e2127412c802d1e2603c479687830eda1dac3c087850f0e1b84780991d1e7a01cc78592c300eb0d4c1ec40738a6e1e043c28f930016003a038c7850f0e051a035c2730085016602182731d410146166918526fd010e016804309920a1a021c25d009100d6020803f1dd100b601a87850f0e051c01687cb0f9a1f143c0800f008609e40a140438f0a1e0c3c3804310fd00b602c804904ee09ac3c3802d0f961e0c3e687c50f0a01ac76f8ea100a203bc9178653104623a40a38099101612742ad94f31e6e1c6c2a9406b8f02003c3c182ad03264b02024c7811e3e003c156804880b30164035876b0ee206d40d9837b009101ae3b697d50f02016478f81090f061dac0718e7b017d016612f878108520434084876b0ee246a494b838080a31e043c285d8808b1e0c3c0861102360aea016c045005a097c024402d805a1db401740498f961e0c3e687c50f021e143c3814702910116949802d805a09ec13c826f0b3a3b9c749803f0992130c25b8f191e3a04dc78b402d8f02003c01680450b961e14c51811b01821e14005876d0e3639fc734872100a238141fc8e5a808b00b43c28783008639c2016c02d006f1e0c3c080be805b00dc3b6878500165f549b380450e1a3cf40248f010d763cb42588f370f0a002c3868f3d05b61e0c3c68f1f0f72250402c806b005a1adc3c187850f0e07c403887291a1e38843cd82770ad615b475080f3017101c63c187850f0e344c71282770f363a842b5856d01e600fc05e406b9ac61ca46af40599e6e0d4c78f802d04ee55fc7509199007e2064c9d404984be3c7a022c78500161db4bea859d1f2a3cd4388851b02c2150479b8f2d0882012446688d909e6135a01bc76d0f0a002cbea93670b3a1bac0228f3d02c21d2c2a0853d1e6e146c7968f350882012446688d909ae13d475882b5006d01264ec8f2c808b1bac78f876d0f0a002cbea9367080e0ad41588eb11dde0114375827704be3a8478080e705b607c44588819233208f41a9811a806f1db44bd8499023500d63b698d4805b3bbc1358f1e803b)))) (q (q (ReplayFast.packedGroup 6 0x24166803b05fe22248ec91dd003a21da01dc7830c8500ce3c0878313cd00a600b8009000a00043e587830f9a1f140388143007a190c8b64017802e01c4743401d86a64b0200bc01d0012001474682cd00ce001c74e80f90f0a58c40058bb70052148400b90d7035e02bc392808a802f3a4c00b80050f061db43b587810e4e143401940298f0a00743c0963100162edc7498017000a1e0c0148817006702fc75084b704e601fa014c785003a58c400580050f061db43b586ff0dba3a843938817003f08cc73c401d8012001c3ae8e9c802f001c74e8009002e1d7c00f8ea0802f002400b805d003a3a1401480051d1a0b340038e9d01f21e0c3c282ff110e209c019821d007613bc27a92791b2e3a6a01dc7cd005a00740038e9d001203e400b8e8500ba00a40028e8d059a0bfc4438827111e23a401982c31ec6477c28e8ea30e1a3a6a019c7810f0e2cb43c1878523c6320465284ef2d82027a014c78305420a942028e8e803b005cc4c801d000e3a74c498e9b0a3a005c00480051d1a0b3407c87830f0a1d7c7b182ff09de2224c7791c1088a3a6435a97e4803f625c00b401db126005c02e87830f0e0a841124017800a00b4bc4400980e200b475e87830f0a1e1c3ce4005800a001c01687830f021e1c0048f0f002e3cdc0198011003a010400f8215054639dc78482fb21860e1c6ee401f805a001c00287830f02002400b8f37003a09643e6801f00de0afa010c1471d89007600380091e39005e1338f1c801300b400480050f961dc43e687c50f0e007400b826700420a8401490c321ba0d4c6748367076600ec7898eef1e4a3b4415481ab1d62012c244849c80771e0c3c0809680530a8413387830f0200a40088bd2805300b47898eef05463c2a010c01704ce00740168009000a1e0c3c08021218633a41b38097005a001cc5880631e263bbc7928ed1007e0b3c0d580b71e7a1c3479a851d0175008600b8267005a00143e6801d057e007c7898f0b001249d4777401f8f061e04008865a802f00740168007001262c40028289002e430c7868ee724ea3c1a00bc6e7047200b41268f0d1dce007c1558785001648b441188e9103621ac40c88cb007e00b47868783002e49bc06182d1059e153c20192b0802f1e14005803f005a3c343b687571e42005c7c9870d0a823c6c78c92430076098433f821a803f3b9c0168f0d003e00b43ae8f0c803f48b441188e9007e1e0c3c08787165a39dc10a926f01861c842a7401d80120014003802d04b20074786825904ba3c7c008824d03fa00b4c58875f00520a840219255003e008415c8f151d5a0b3c188404385421e1c3c18781006608443b6817926ce0a6414582b91b4e3ab489e931f244d00a63c087831cee1f2c3c2878723ea581c78b85190645008614587870f021e0c0198211079200841fa92ed1b4d008614587811bca1e0c73b8787006608440bc913d1b4e0a64a2c401f84b2097478f875f0f0200445d892410f0e1e0c019824d03fa08443b68f070596007c1e489dd1d9a4d9c3c087831cee19f41a987cb0f9a1f4cb828da723f64754448816d034a045c89981131c8a0274aec851d0a424cec02b401f9e0e1db43b587710f9a1f143c083b12fe23c546d38399003e3b4c3f881890be61c5a00ec0050eda430c91587128013002412c8e928013001400e8ea100221e043c1802d1d22001c74e875f1cee2b7c3c3803301f21f341448e8b00b623e410a82c7057e624c8618e9b19d20d9c28e8e951d120b3c0d5808a800b001403c86ff005a001c0148009000a1abc3e68f37008a3cf436b8f2d09a23c7c12c80208053002400280070052010c36586d71e6e3cf4022c0451dde096478f4045807e1d5c16882ab24dd010e00380290496002400286af0f061e1c37f8f2d2dca13448fa8eef007e4dfc40c88cb2fca3cd438692751e1500a6002807880430b1c7779893007e4dfc79a926324850026002802d0dfe3c4a002c009005a001412c8f0c8013002401680051d22001c78786af1dca650c4108925008900260168005000e1d6478740058d5e001c01080050eaa1d7c79c86d71e3a001c3738f2909a200b4c588259008200fc916938b10363cc441398931d5e0264ac5400580421abc003800505a200a412c8045005a62c43578921124e232c41188b1245a00240208ef112621b5c7754029800a0b443578021000e094478e80551e42248449386d71196208c78c993b001224c2002c6af0042001c12582510f0e2cb401698b10dce1e0c014804100860a2402a8923124e222441182ff3276489c150803d0009015635786f102361bca021c02d31621e0402180458de608cc378404392462224180840b0219010677682591e3900a601f937f24de208410a8c70804309443c380071d3a1d7c59680f90d5e08e43c187850042002cbcf811b0de2357c73c89230f7622244a0894d21a6226c058973d059e0c02010c0071d3a1d7c01687830f9a1e043c386f31cee24844658e9304b23a2c02d88f909560b1c74c98932fca3a6a008c76d0f0a002c15683771661001e00889a50dce0104016876d0ed61dc43e6876f096212f403980430052021c29b82ef00421abc00382c7057e040407189b30e1a37fc02a80450ab6202a02dce8b0d363a5a003c4b1008600a404380210d5e0bbc29b8041097a01cc00886e70f96) (q (ReplayFast.packedGroup 6 0x173c010807b0026013c43f8b8b2daa2cfa014c7930f2a03d2002c0050015009e383800a804b1c0c005402190f2002a00ec4730039007ebbb800a803b002ca6e87032d69006e1e49412802f02cc00540118026079c96a81471fa9003e2e7800a801b175c005c00f009e00342d1800b011d003631c809b00220034060894311da224c31c807b002e084419a87670b16116492440178cba18e2008c639155e0502006c639155e08aa005c04f019e0cc43ad989b2cc2033a000c0010d9d00263af9090800f1e943e1400380060034003800909d21d0c9ec4009a97e20bc0008009263a11dc003800b176200ac3e3868300d252fc018858517b635cc09592d32bb217e496787e100c1001e98e84690f921a0c03493a9000e1c4c0ff80111b0a517c00b82e7092d005e3418713002e4ea2008d3a90d06001c38982e90022005e2d1945c80234c7423493a90d06001c389871109d252fc0348ad900021f1c0ff80db17b60ba43e497dd0fbe038a003c7c70d0601a4a5f80072de62f44c618216800f4c7423487c90d0601a4b7996271b0a4524bea8006801b000c04486830012004cb13940527520844051805e801352fc34180692de62f4498d80130ffe428c3e4807d0f8e4ea4108931d105e173c234800d018a00248a480dd071e05b403b806d04124752004c0010ffe1a0c03487c900fa428cb7994bf17a220bc2e7931d08d20034062840126364ea41d585d5155e00243e384590f42041420a97a5095624dcc70838f023a095c39381b70e5a63dc20c400d8ffe1f243e38d852d625ba40324009a6361ffc55785fc800f0bbc24b40058e0e006a001c6c11726000c8848b670e3a2e5a001c085172d00060038003009209c400184b9098a000400480051e790026000800309725b9401b400580063cb47938eef04ca009c78040018006133c01684cb001a1e0c3c080010eda13143b584b9241602fc7898009000a58c2006c00700e2000c000826500121f2c3b6876b0f9a1f143c0849d099612e4262920b00b22ec2004c01100121e14005878304662eb2004c0030002002413e800d1e76005c8f38f24802300040048727102e435c0088017835e000c138802d04fa09947898eef1e02131426584b9059e019c0f88f271e6e3cb402680f90a42028421d80a9230602b4acc957f0222090c76840118002000c26280030f061db43b58781099612e490580be801b1c9c3078817005a1f340008003001209c408181b7164a0afc2a1860f038e1e1400587cb0f061db43c0866728fa360c06682ef099e553cba2817880131e1400587270f0e0024307800d002245ccc7d401180120004001802d134a0ab40408a4300a50036004860f0e4e000c3c287870996133c40b8147005a1f143c2800b0f961e0c3e68ebd1d8a12743af801e8013000c26580710012000c01687cb0f9a1f143c087850f0e12e426785d92b5a053c0068ebd1d6a3b1c7628ec3093a195439d875f055a011c8798d5a801b1e0c3c087850f0e0094b0a80232c56011a004c0030f961f1426586788003000c01687810f0a3c3400080071e3e132c25c84c51e3a3c6478b80f90ebe17642ce92652382238c27d8f78800f133c0014001800600042678f1e800300b478680071e3a03e432980030f061e043af84b9098a3c6478b851f0e76154400088e304b6470477384bb0d361abc0088e76800f132c00140058eba3cda001c0070f0a1e1c0018021003a0024003800500063bf400680170f061e043c28787017e3cdc1398eed00ea032a00ec007000a000c77e801700121abc0388ec50f061e043c28787007a01d4028400380121d74001400d800e0024001875d1e39000e0168007002e00240028003001a09fc14382110dce00043c38781005a30ac78e8ed9165a2d74017800f239a2cfa006c0030f0e00b40038017316200240028785003a0b34006840b060222248ec88b1007a48bc0a38eb4801b00240038005002e000c00e82cd25820d4c0658029001a00bc5ae400d8f061f343e287850f0e3b541398edf055a58c475a968100720a840068ae931de3b6a017c2cd00c61e14064840d005e002c2408bb6805f1e04007402986a61e0476e8eed126609cc7678f3706c60ab4791840d1bc9007601698b11dfa3b5c00e8033116220644108841111a255c77b87810f0e2cb4960835306c63b2c0cf893d02b6003c0aa878f023252d200eced7005a1db43e687c5081610ccc5f803311622084411888d11d20c04a13918901863c0c77f855114861fac9788653005e3eb2001c02d000e005cc588009000a1e0c3c08029003a102c1c3841f029a000c15080351dee0b3c180888923b222c4019c03d006500d63c18787059a0c0444491d9245a22c401e80711d6e3b0441c8355250a3aca001c02d3162018c3e587cd0f8a0c0c444888523b248b4458803d00660b3457580711d6e3b14760827306aa000c24e8eb31d8e01642de8dd680671e143c3803a803b071c0168007002e62c40048005003a0a0c37386ff006600d4458916d24de208c77e80c305a20b2c474854f1e063bcc38684f31df500d62618034806700b4c58803f00660b343c38b2d0f061e1400580ff0e46250c4a68ddb1cf2224c45f81f929a6653201fc2ab1dc100760148273000a007478087850f0e4b0415696310077051c75c401d805200b400380173162) (ReplayFast.packedGroup 4 0x145ae4015802a2bca00dc00b000a175c2e7870721461754009806d215a079c0a3801120ae3fac14081212a6658ac3a6830e803300140f34015803a00540068019000a008c3e980fb03a6447ca0983511a8e1c7438d871f1a72350c07e8c508033005459c801300da00140068b8101f6008c00d821116fa197400c401b80160c540e996cd112a225c1e489150321005600585d7000a03ec01181d300360014005838b0026051c0f38fd5002a63ea00dc005001603ec01181d30716004c00e845b003600140a381e716a63f5200dc00b000a008c07d81d30716004c00d814703ce193c7ea401b800a03ec01181d3003a002c1df838b0f4a167400d863280431c6c008401f915a000a00ec00f16e5005e1c5800a8023001443f8010800b002c1c980050056003400b871f1625005e005802b0b9e005cc54800b00f600742e78af5027257d43b98013009e051c38380ab2e7e2c3c3968c2716c9005e00e8013009e008400f801700f6159c01698fb16862ecc5819157062a23ac17c8211311e19745d6402d801600acafa87730b9e007c00b8013009e1ffc38e802d14a616b45b583c92e7e4e8c31c402d8016007401595f50ee6013c00987292ebe1c6c23a895908b223b4b8d94f322ad0076015804f0e3a1c6c5b1801d16f100ae0278b7d0016))) (q (ReplayFast.packedGroup 3 0x2c00e8025000e007c01594bf0d0649249d480031ae612f406a86210002006c85882570011007e00e801f1c721c745578df2803f2e3c01480f5004a2e2c01787290016007c003401d970e013c5d38bad00160d4c5ce8ba902662de2002c00525c9002e0058025263a002c00e822908e616c200ec00b28020094b7989770d59002e007800d00162b9c013801300da007438d8023170d0076009806d003a2e2c0188ba08047008c5ce80318c2e00c2005c027001500b6013802c80630c541e997732a560f8c1ab400b805a62b2003c007001500160028afa805f00145ab402da146002a015c7a50015008e0028b58803b) (q (ReplayFast.packedGroup 2 0x242b3965d166e2c1c8848b3c80132d945879109170d001e027801300da00040078b8b16fa2cfc43f96d4800b013c00a400380064424c4f4003809e193a000c017005a0034000800b0026022402780110e36004c0a3801900090006007804f0002004c01040018026013c0088001003a2abc38e8b708003) (ReplayFast.packedGroup 1 0x3800300260004007806d000a002409c8af08007013c002800f002601b400080070006002638e871b0e3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41164 : (runProg 6 (evenMask 217) (s41164,get4 s41164 0) p41164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h78 h84 h100 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3306 126),Z7182,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z4215,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1601,(R Z4984 u78 78),Z1601,Z1601⟩,⟨(R u126 Z2377 126),Z5741,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3521,(R Z7592 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1018 84),Z4443,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1757,(R Z5274 u120 120),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3739,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u54 Z1943 54),(R Z5394 u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u100 Z2706 100),Z6442,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z3995 u12 12) u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1393,(R (R Z4867 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u121 Z2125 121),(R Z5539 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3357,Z7320,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z4263,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1640,(R Z5035 u78 78),Z1640,Z1640⟩,⟨Z2413,(R Z5776 u120 120),Z2413,Z2413⟩⟩,⟨⟨Z285,Z3579,(R Z7746 u28 28),Z285⟩,⟨Z1076,Z4559,Z1076,Z1076⟩,⟨(R u100 Z1799 100),(R Z5304 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2590,Z6022,Z2590,Z2590⟩⟩,⟨⟨(R u65 Z421 65),Z3793,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z4786 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),Z5422,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6566 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4026 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),Z5576,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z7380,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z4327,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1672 1),Z5201,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z5806,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z315 7),Z3620,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),Z4643,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u100 Z1857 100),Z5330,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2642,Z6134,Z2642,Z2642⟩⟩,⟨⟨Z486,Z3858,Z486,Z486⟩,⟨Z1320,(R (R Z4811 u12 12) u76 76),Z1320,Z1320⟩,⟨(R u71 Z2022 71),Z5466,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2864 117),Z6728,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4055 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),(R Z4931 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2235,Z5616,Z2235,Z2235⟩,⟨(R u108 Z3117 108),(R Z6995 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7459,Z88⟩,⟨(R u84 Z1002 84),Z4379,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1736 u36 36),Z5225,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2484,Z5837,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z332 71),Z3690,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z4722 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1902,Z5364,Z1902,Z1902⟩,⟨Z2663,Z6350,Z2663,Z2663⟩⟩,⟨⟨Z538,(R (R Z3895 u12 12) u76 76),Z538,Z538⟩,⟨Z1372,(R (R Z4837 u12 12) u76 76),Z1372,Z1372⟩,⟨(R u100 Z2074 100),Z5497,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z804,(R Z4098 u78 78),Z804,Z804⟩,⟨Z1580,(R Z4953 u78 78),Z1580,Z1580⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5644 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3245,(R Z7118 u28 28),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4227,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1605,(R Z4990 u78 78),Z1605,Z1605⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3547,(R Z7633 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1022 84),Z4467,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1779,Z5280,Z1779,Z1779⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5962,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3754,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R (R Z4770 u12 12) u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1957,Z5401,Z1957,Z1957⟩,⟨(R u117 Z2757 117),Z6474,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z651,(R (R Z4006 u12 12) u76 76),Z651,Z651⟩,⟨Z1427,(R (R Z4871 u12 12) u76 76),Z1427,Z1427⟩,⟨Z2136,(R Z5548 u120 120),Z2136,Z2136⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z7329,(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z4279,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1649,(R Z5040 u78 78),Z1649,Z1649⟩,⟨Z2426,Z5781,Z2426,Z2426⟩⟩,⟨⟨(R Z294 u78 78),Z3595,(R Z7756 u28 28),(R Z294 u78 78)⟩,⟨Z1088,Z4583,Z1088,Z1088⟩,⟨(R u100 Z1845 100),Z5312,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2610,Z6054,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z428 65),Z3818,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z4793 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1993 7),Z5429,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2830,Z6634,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4031 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1484,Z1484⟩,⟨(R u108 Z2219 108),(R Z5585 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3056 121),Z6930,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,Z7402,(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z4335,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1694 65),Z5206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,Z5816,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z319 71),Z3641,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z4671,Z1129,Z1129⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5335,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2647,Z6162,Z2647,Z2647⟩⟩,⟨⟨(R Z490 u76 76),Z3862,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1336,(R (R Z4819 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2032,Z5472,Z2032,Z2032⟩,⟨Z2869,Z6761,Z2869,Z2869⟩⟩,⟨⟨Z761,(R Z4067 u78 78),Z761,Z761⟩,⟨Z1553,(R Z4938 u78 78),Z1553,Z1553⟩,⟨(R u108 Z2271 108),Z5624,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3203 126),Z7006,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3475,Z7510,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),Z4399,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1741 100),Z5234,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2489,(R Z5844 u120 120),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z3696,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4735 u12 12) u76 76) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1911 117),(R Z5370 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,Z6370,Z2667,Z2667⟩⟩,⟨⟨(R Z544 u76 76),Z3939,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1376,(R (R Z4853 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u57 Z2089 57),(R Z5506 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6841 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4111 u78 78) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1584,(R (R Z4963 u78 78) u120 120),Z1584,Z1584⟩,⟨(R Z2321 u61 61),Z5652,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3256,(R Z7131 u28 28),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3333,(R Z7254 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R Z4243 u120 120),Z864,Z864⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5011 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z5755,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3563,(R Z7694 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),Z4530,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1789 u36 36),Z5291,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5986,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z387,Z3759,Z387,Z387⟩,⟨(R Z1232 u120 120),(R (R Z4776 u12 12) u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z1971 u118 118),Z5406,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6522,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z663,(R (R Z4014 u12 12) u76 76),Z663,Z663⟩,⟨(R u84 Z1435 84),(R (R Z4876 u12 12) u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5560,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7341,(R u65 Z31 65)⟩,⟨Z907,(R Z4303 u120 120),Z907,Z907⟩,⟨Z1655,(R Z5045 u78 78),Z1655,Z1655⟩,⟨Z2431,Z5791,Z2431,Z2431⟩⟩,⟨⟨(R Z298 u78 78),Z3610,(R Z7766 u28 28),(R Z298 u78 78)⟩,⟨Z1103,Z4599,Z1103,Z1103⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5319,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2619,Z6094,Z2619,Z2619⟩⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,⟨Z1288,(R (R Z4798 u12 12) u76 76),Z1288,Z1288⟩,⟨(R u71 Z2007 71),Z5437,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,Z6654,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1495 u125 125),(R (R Z4896 u12 12) u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2223 108),(R Z5605 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3060 121),Z6947,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,Z7421,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z4347,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1701 65),Z5212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2453,Z5821,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z324 71),Z3647,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4683 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z1867 100),Z5341,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2655,Z6226,Z2655,Z2655⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1340,(R (R Z4825 u12 12) u76 76),Z1340,Z1340⟩,⟨(R Z2055 u36 36),(R Z5478 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u54 Z2882 54),Z6773,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z773,(R Z4082 u78 78),Z773,Z773⟩,⟨Z1558,(R Z4944 u78 78),Z1558,Z1558⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5630,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7058 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,Z7543,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4411 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1749 100),Z5246,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u108 Z2497 108),(R Z5854 u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z340 7),Z3713,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1925,(R Z5379 u120 120),Z1925,Z1925⟩,⟨(R (R Z2689 u20 20) u36 36),Z6398,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z609,(R (R (R Z3976 u12 12) u76 76) u78 78),Z609,Z609⟩,⟨Z1384,(R (R Z4858 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u57 Z2097 57),Z5512,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z6853,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4118 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1589,(R Z4969 u78 78),Z1589,Z1589⟩,⟨Z2334,Z5716,Z2334,Z2334⟩,⟨(R Z3260 u125 125),(R Z7136 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7297 u28 28),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z4255,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1634,(R (R Z5018 u78 78) u120 120),Z1634,Z1634⟩,⟨Z2408,Z5768,Z2408,Z2408⟩⟩,⟨⟨Z268,Z3570,(R Z7736 u28 28),Z268⟩,⟨(R u117 Z1058 117),Z4546,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1793 100),Z5298,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u54 Z2573 54),Z6002,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u1 Z401 1),Z3764,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1244 57),(R (R Z4782 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1976 u118 118),(R Z5415 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6542 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4020 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R (R Z4881 u12 12) u76 76),Z1461,Z1461⟩,⟨(R u108 Z2177 108),(R Z5569 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z35,Z3390,(R Z7353 u28 28),Z35⟩,⟨Z917,Z4314,Z917,Z917⟩,⟨Z1659,(R (R Z5054 u78 78) u120 120),Z1659,Z1659⟩,⟨Z2438,(R Z5799 u120 120),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z308 7),Z3615,Z7780,(R u7 Z308 7)⟩,⟨Z1108,Z4619,Z1108,Z1108⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5324 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2629,Z6118,Z2629,Z2629⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4803 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2016 71),Z5454,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6686,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4046 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R (R Z4903 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2230,Z5610,Z2230,Z2230⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R Z7450 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R Z4359 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5827,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3663,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z4690,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1895 u53 53),Z5347,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2659,(R Z6310 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z517 u12 12),Z3882,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z4832 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2061 100),Z5488,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u54 Z2890 54),Z6784,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4090 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1574,(R (R Z4949 u78 78) u120 120),Z1574,Z1574⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5638,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7085 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3505,(R Z7588 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1014 84),Z4431,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1753 100),(R Z5265 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2504,(R Z5861 u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z344 7),Z3722,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R (R (R Z4744 u12 12) u76 76) u78 78),Z1196,Z1196⟩,⟨(R u54 Z1934 54),Z5384,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u84 Z2696 84),Z6422,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z637,(R (R Z3986 u12 12) u76 76),Z637,Z637⟩,⟨Z1389,(R (R Z4862 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u121 Z2117 121),Z5519,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4195,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1595,(R Z4978 u78 78),Z1595,Z1595⟩,⟨(R Z2344 u125 125),Z5726,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3293 126),Z7175,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3315 u120 120),Z7187,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1602,(R Z4985 u78 78),Z1602,Z1602⟩,⟨(R u126 Z2380 126),Z5742,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z194,Z3524,(R Z7594 u28 28),Z194⟩,⟨(R u84 Z1019 84),Z4444,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1758,Z5277,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5872 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3741,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),(R (R (R Z4750 u12 12) u76 76) u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1951,Z5395,Z1951,Z1951⟩,⟨(R u84 Z2707 84),Z6446,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z3996 u12 12) u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1421,(R (R Z4868 u12 12) u76 76),Z1421,Z1421⟩,⟨(R u121 Z2126 121),Z5540,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3359,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨Z897,Z4271,Z897,Z897⟩,⟨Z1641,(R Z5036 u78 78),Z1641,Z1641⟩,⟨Z2415,Z5777,Z2415,Z2415⟩⟩,⟨⟨Z286,Z3589,(R Z7751 u28 28),Z286⟩,⟨Z1077,Z4567,Z1077,Z1077⟩,⟨Z1805,Z5305,Z1805,Z1805⟩,⟨Z2602,Z6026,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z422 65),Z3795,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z4788 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z5425,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6582,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4027 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1473 u61 61),(R (R Z4887 u12 12) u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2212 u44 44),(R Z5578 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3047 121),Z6923,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,Z7382,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4330,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1678 1),Z5202,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2444,(R Z5808 u120 120),Z2444,Z2444⟩⟩,⟨⟨(R u7 Z316 7),Z3632,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),Z4647,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5332,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2643,Z6142,Z2643,Z2643⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z3859,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1322,(R (R Z4812 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u71 Z2023 71),Z5467,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),(R Z6738 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4059 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1541 126),(R (R Z4934 u78 78) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2241,Z5617,Z2241,Z2241⟩,⟨Z3119,(R Z6996 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),Z4383,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1738 u36 36),Z5229,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2485 108),Z5838,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z333 71),Z3691,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z4723 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1903 117),Z5365,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2664,Z6354,Z2664,Z2664⟩⟩,⟨⟨(R Z540 u76 76),(R Z3899 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,(R (R Z4849 u12 12) u76 76),Z1373,Z1373⟩,⟨(R Z2080 u120 120),Z5498,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4099 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1581,(R Z4959 u78 78),Z1581,Z1581⟩,⟨(R (R Z2318 u46 46) u61 61),Z5646,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3246,(R Z7128 u28 28),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,Z7236,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),Z4231,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,(R Z5002 u78 78),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z5750 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3548,Z7641,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4514,Z1023,Z1023⟩,⟨Z1782,(R Z5282 u120 120),Z1782,Z1782⟩,⟨(R u121 Z2547 121),Z5974,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3756,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R (R Z4773 u12 12) u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1963,Z5402,Z1963,Z1963⟩,⟨(R u117 Z2758 117),Z6486,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z653,(R (R Z4007 u12 12) u76 76),Z653,Z653⟩,⟨(R u84 Z1429 84),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5550,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7332,(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4283,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1652,(R Z5041 u78 78),Z1652,Z1652⟩,⟨Z2427,(R Z5786 u120 120),Z2427,Z2427⟩⟩,⟨⟨(R Z295 u78 78),Z3596,(R Z7760 u28 28),(R Z295 u78 78)⟩,⟨(R u54 Z1089 54),Z4584,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5313,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2611 u118 118),Z6058,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z430 65),Z3821,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z4794 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1995 7),Z5433,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z6642,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4032 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R Z4892 u12 12) u76 76),Z1485,Z1485⟩,⟨(R u108 Z2220 108),Z5586,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3057 121),Z6931,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,Z7409,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z4338,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1695 65),Z5208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2450,Z5817,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z320 71),Z3642,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z4674,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5337 u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2649,Z6182,Z2649,Z2649⟩⟩,⟨⟨(R Z491 u78 78),Z3863,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1337,(R (R Z4820 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2044,Z5473,Z2044,Z2044⟩,⟨(R Z2876 u120 120),Z6767,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z762,(R Z4071 u78 78),Z762,Z762⟩,⟨Z1554,(R Z4939 u78 78),Z1554,Z1554⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5625,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u126 Z3205 126),Z7007,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,Z7520,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),Z4402,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1743,Z5236,Z1743,Z1743⟩,⟨(R u108 Z2491 108),(R Z5850 u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z337 7),Z3707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u117 Z1914 117),Z5371,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6374,Z2668,Z2668⟩⟩,⟨⟨Z545,Z3943,Z545,Z545⟩,⟨Z1377,(R (R Z4854 u12 12) u76 76),Z1377,Z1377⟩,⟨(R u57 Z2091 57),(R Z5507 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2949 121),(R Z6843 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4112 u78 78) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1585,(R Z4965 u78 78),Z1585,Z1585⟩,⟨Z2325,Z5710,Z2325,Z2325⟩,⟨Z3257,(R Z7132 u28 28),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R Z7255 u28 28),(R u1 Z15 1)⟩,⟨Z873,Z4246,Z873,Z873⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5013 u78 78),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2404,Z5762,Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3564,(R Z7695 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z4531,Z1051,Z1051⟩,⟨(R Z1790 u36 36),Z5292,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2560,(R Z5990 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3760,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z4777 u12 12) u76 76),Z1235,Z1235⟩,⟨(R Z1973 u118 118),Z5407,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6526,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4015 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R (R Z4877 u12 12) u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2166 108),(R Z5563 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7343 u28 28),(R u65 Z32 65)⟩,⟨Z908,Z4307,Z908,Z908⟩,⟨Z1656,(R Z5046 u78 78),Z1656,Z1656⟩,⟨Z2433,(R Z5793 u120 120),Z2433,Z2433⟩⟩,⟨⟨(R u7 Z304 7),Z3611,(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨Z1104,Z4602,Z1104,Z1104⟩,⟨(R u100 Z1850 100),Z5320,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2620,Z6102,Z2620,Z2620⟩⟩,⟨⟨Z447,Z3825,Z447,Z447⟩,⟨Z1296,(R (R Z4799 u12 12) u76 76),Z1296,Z1296⟩,⟨(R u71 Z2010 71),Z5438,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1496 u125 125),(R (R Z4897 u12 12) u76 76),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2224 108),Z5606,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3069,Z6957,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R Z7444 u28 28),(R u65 Z66 65)⟩,⟨Z958,Z4350,Z958,Z958⟩,⟨(R u65 Z1703 65),Z5216,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5823,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3649,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z4684 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1871,Z5342,Z1871,Z1871⟩,⟨Z2656,(R Z6254 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨Z1341,(R (R Z4827 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2056 u36 36),Z5479,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2884,Z6778,Z2884,Z2884⟩⟩,⟨⟨Z774,(R Z4086 u78 78),Z774,Z774⟩,⟨Z1560,(R Z4945 u78 78),Z1560,Z1560⟩,⟨(R u108 Z2280 108),Z5632,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R Z7568 u28 28),Z141⟩,⟨(R u84 Z1011 84),Z4415,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1750 100),Z5258,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u108 Z2498 108),Z5855,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z341 7),Z3715,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R (R Z4741 u12 12) u76 76) u78 78),Z1182,Z1182⟩,⟨(R u54 Z1927 54),Z5380,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6402,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z620,(R (R Z3982 u12 12) u76 76),Z620,Z620⟩,⟨Z1385,(R (R Z4859 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u57 Z2099 57),Z5515,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z6854,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4120 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1590,(R Z4972 u78 78),Z1590,Z1590⟩,⟨Z2336,Z5718,Z2336,Z2336⟩,⟨(R Z3261 u125 125),Z7146,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7298,(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4258,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1635,(R Z5023 u78 78),Z1635,Z1635⟩,⟨Z2409,(R Z5771 u120 120),Z2409,Z2409⟩⟩,⟨⟨Z269,Z3572,(R Z7738 u28 28),Z269⟩,⟨(R u117 Z1064 117),Z4547,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1794 100),(R Z5300 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z6006,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z402 1),Z3776,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R (R Z4783 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,(R Z5416 u120 120),Z1977,Z1977⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6546 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z705,(R (R Z4022 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4882 u12 12) u76 76),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2187,Z5572,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7359 u28 28),(R u1 Z36 1)⟩,⟨Z935,Z4315,Z935,Z935⟩,⟨(R u1 Z1663 1),(R (R Z5055 u78 78) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z5800,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z309 7),Z3616,Z7789,(R u7 Z309 7)⟩,⟨Z1114,Z4623,Z1114,Z1114⟩,⟨(R u100 Z1854 100),Z5326,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2632,Z6122,Z2632,Z2632⟩⟩,⟨⟨(R Z461 u12 12),Z3837,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4806 u12 12) u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z5458,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u53 53),Z6702,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4047 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),(R Z4921 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2232,Z5611,Z2232,Z2232⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6980,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R Z7451 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z4363,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1729,Z5221,Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5829 u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3665,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4691,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1897 u53 53),(R Z5349 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩⟩,⟨⟨(R Z518 u12 12),Z3883,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z4833 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2067 100),(R Z5491 u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u54 Z2891 54),Z6786,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z782,(R Z4091 u78 78),Z782,Z782⟩,⟨Z1577,(R Z4950 u78 78),Z1577,Z1577⟩,⟨Z2295,(R Z5640 u120 120),Z2295,Z2295⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3506,(R Z7589 u28 28),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1015 84),Z4435,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1754 100),Z5266,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2507,Z5862,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z361 71),Z3733,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R (R (R Z4745 u12 12) u76 76) u78 78),Z1197,Z1197⟩,⟨(R u54 Z1936 54),Z5385,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u100 Z2700 100),Z6426,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z638,(R (R Z3990 u12 12) u76 76),Z638,Z638⟩,⟨Z1390,(R (R Z4863 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u121 Z2119 121),Z5532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z827 1),Z4199,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1597,(R Z4980 u78 78),Z1597,Z1597⟩,⟨(R Z2345 u125 125),Z5736,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3294 126),Z7176,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R Z7192 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4219,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1603,(R Z4986 u78 78),Z1603,Z1603⟩,⟨(R u126 Z2382 126),(R Z5744 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3545,(R Z7595 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1020 84),Z4447,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1763,Z5278,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z5954,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3750,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R Z4768 u12 12) u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1952,Z5397,Z1952,Z1952⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6450,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z3998 u12 12) u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1422 84),(R (R Z4869 u12 12) u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),Z5544,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7324,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z4274,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1642,(R Z5037 u78 78),Z1642,Z1642⟩,⟨Z2423,Z5778,Z2423,Z2423⟩⟩,⟨⟨Z289,Z3591,(R Z7752 u28 28),Z289⟩,⟨Z1079,(R Z4578 u120 120),Z1079,Z1079⟩,⟨Z1808,(R Z5310 u120 120),Z1808,Z1808⟩,⟨(R Z2607 u118 118),Z6030,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z3799,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z4791 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z5426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6594,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4028 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1476,(R (R Z4888 u12 12) u76 76),Z1476,Z1476⟩,⟨(R u108 Z2216 108),Z5580,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3425,Z7391,(R u1 Z41 1)⟩,⟨Z943,Z4331,Z943,Z943⟩,⟨(R u65 Z1689 65),Z5203,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,(R Z5814 u120 120),Z2446,Z2446⟩⟩,⟨⟨(R u7 Z317 7),Z3633,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),Z4651,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5333,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2645,Z6150,Z2645,Z2645⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z3860,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1326,(R (R Z4813 u12 12) u76 76),Z1326,Z1326⟩,⟨Z2024,Z5468,Z2024,Z2024⟩,⟨(R u117 Z2866 117),Z6749,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z754,(R Z4062 u78 78),Z754,Z754⟩,⟨(R u126 Z1544 126),(R Z4936 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2269 108),Z5619,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3200 126),(R Z6998 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R Z7502 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z4387,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1739 100),(R Z5232 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u108 Z2486 108),(R Z5840 u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z334,Z3692,Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z4727 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1905 117),Z5366,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,Z6358,Z2665,Z2665⟩⟩,⟨⟨(R Z541 u76 76),Z3919,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1374,(R (R Z4850 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2083,(R Z5500 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z6827,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4100 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1582,(R Z4960 u78 78),Z1582,Z1582⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5650 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3254,(R Z7129 u28 28),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,Z7243,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4241 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1614,(R Z5005 u78 78),Z1614,Z1614⟩,⟨(R Z2396 u78 78),(R Z5751 u120 120),(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3550,(R Z7649 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z4515,Z1044,Z1044⟩,⟨(R Z1787 u36 36),Z5285,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),Z5978,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3757,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R (R Z4774 u12 12) u76 76),Z1222,Z1222⟩,⟨Z1965,Z5403,Z1965,Z1965⟩,⟨(R u117 Z2761 117),(R Z6494 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z654,(R (R Z4010 u12 12) u76 76),Z654,Z654⟩,⟨(R u84 Z1431 84),(R (R Z4874 u12 12) u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5556 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R Z7333 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4291,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1653,(R Z5042 u78 78),Z1653,Z1653⟩,⟨Z2428,(R Z5787 u120 120),Z2428,Z2428⟩⟩,⟨⟨Z296,Z3606,(R Z7761 u28 28),Z296⟩,⟨(R u54 Z1092 54),Z4587,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u100 Z1847 100),Z5314,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2612 u118 118),(R Z6062 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z3822,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),Z5434,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z6646,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4037 u12 12) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R (R Z4893 u12 12) u76 76),Z1487,Z1487⟩,⟨(R u108 Z2221 108),Z5598,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3058 121),(R Z6936 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R Z7413 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z4339,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1698 65),Z5209,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z5818,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z321 71),Z3644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4681 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z1863 100),Z5338,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2651,(R Z6194 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z3864,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1338,(R (R (R Z4823 u12 12) u76 76) u120 120),Z1338,Z1338⟩,⟨(R Z2052 u36 36),Z5475,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u54 Z2879 54),(R Z6769 u28 28),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z768,(R Z4078 u78 78),Z768,Z768⟩,⟨Z1555,(R Z4941 u78 78),Z1555,Z1555⟩,⟨(R u108 Z2274 108),Z5626,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3206 126),Z7024,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R Z7528 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4409 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1744,Z5241,Z1744,Z1744⟩,⟨(R u108 Z2493 108),(R Z5851 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3708,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1919,Z5372,Z1919,Z1919⟩,⟨Z2671,Z6382,Z2671,Z2671⟩⟩,⟨⟨Z599,(R (R (R Z3974 u12 12) u76 76) u78 78),Z599,Z599⟩,⟨Z1378,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1378,Z1378⟩,⟨(R u57 Z2093 57),Z5508,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2951 121),(R Z6845 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4115 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1586,(R Z4966 u78 78),Z1586,Z1586⟩,⟨Z2330,(R Z5714 u120 120),Z2330,Z2330⟩,⟨(R Z3258 u125 125),(R Z7134 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z7263,(R u1 Z16 1)⟩,⟨Z882,Z4247,Z882,Z882⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5014 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2406,(R Z5765 u120 120),Z2406,Z2406⟩⟩,⟨⟨Z247,Z3566,Z7713,Z247⟩,⟨(R u117 Z1053 117),Z4532,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1791,(R Z5295 u120 120),Z1791,Z1791⟩,⟨(R u54 Z2566 54),Z5994,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z392 1),Z3762,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z4778 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1974 u118 118),(R Z5409 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6534 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4018 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1443 u76 76),(R (R Z4878 u12 12) u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2173 108),Z5564,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3030 57),Z6899,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7346,(R u65 Z33 65)⟩,⟨Z909,Z4308,Z909,Z909⟩,⟨Z1657,(R (R Z5048 u78 78) u120 120),Z1657,Z1657⟩,⟨Z2435,Z5794,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z305 7),Z3613,(R Z7768 u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R Z4611 u120 120),Z1105,Z1105⟩,⟨(R u100 Z1851 100),Z5321,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2623,Z6110,Z2623,Z2623⟩⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4800 u12 12) u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2012 71),(R Z5440 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2848 u53 53),Z6666,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4042 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2225 108),Z5608,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨Z969,(R Z4357 u120 120),Z969,Z969⟩,⟨(R u65 Z1704 65),Z5217,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z5825 u120 120),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z3651,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z4686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,Z5344,Z1893,Z1893⟩,⟨Z2657,Z6294,Z2657,Z2657⟩⟩,⟨⟨(R Z514 u12 12),Z3880,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R (R Z4828 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u100 Z2057 100),Z5480,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2885,Z6780,Z2885,Z2885⟩⟩,⟨⟨Z778,(R Z4087 u78 78),Z778,Z778⟩,⟨Z1564,(R Z4946 u78 78),Z1564,Z1564⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5633,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3231,(R Z7072 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3501,Z7576,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1012 84),Z4419,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1751 100),Z5262,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u108 Z2499 108),Z5856,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u7 Z342 7),Z3716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R (R (R Z4742 u12 12) u76 76) u78 78),Z1184,Z1184⟩,⟨Z1928,Z5381,Z1928,Z1928⟩,⟨Z2694,(R Z6410 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z621,(R (R Z3983 u12 12) u76 76),Z621,Z621⟩,⟨Z1386,(R (R Z4860 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u121 Z2112 121),Z5516,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6866,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z821 1),Z4191,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1592,(R Z4973 u78 78),Z1592,Z1592⟩,⟨Z2339,Z5719,Z2339,Z2339⟩,⟨(R Z3263 u125 125),Z7147,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7300,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z4259,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,(R Z5029 u78 78),Z1637,Z1637⟩,⟨Z2411,Z5773,Z2411,Z2411⟩⟩,⟨⟨Z270,Z3574,(R Z7739 u28 28),Z270⟩,⟨(R u117 Z1067 117),Z4551,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1796 100),Z5301,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u54 Z2579 54),Z6010,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u65 Z415 65),Z3784,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R (R Z4784 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z5417,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6550 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4023 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4883 u12 12) u76 76),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,(R Z5574 u120 120),Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R Z7360 u28 28),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z4319,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),Z5197,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z5802,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z310 7),Z3618,Z7794,(R u7 Z310 7)⟩,⟨Z1119,Z4627,Z1119,Z1119⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5327,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2635,Z6126,Z2635,Z2635⟩⟩,⟨⟨(R Z462 u12 12),Z3841,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1317,(R (R Z4807 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u71 Z2019 71),(R Z5461 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2862 117),Z6710,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4048 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R Z4924 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2233,(R Z5614 u120 120),Z2233,Z2233⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6990,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7454,(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z4367,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1734 u36 36),Z5222,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5835 u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3670,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z4698 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1899,Z5350,Z1899,Z1899⟩,⟨Z2661,Z6330,Z2661,Z2661⟩⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,⟨Z1368,(R (R (R Z4835 u12 12) u76 76) u120 120),Z1368,Z1368⟩,⟨(R u100 Z2069 100),Z5494,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u54 Z2894 54),Z6790,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4093 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1578,(R Z4951 u78 78),Z1578,Z1578⟩,⟨Z2308,Z5641,Z2308,Z2308⟩,⟨Z3242,(R Z7108 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3517,(R Z7590 u28 28),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1016 84),Z4439,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z5866 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3735,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z4746 u12 12) u76 76) u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,(R Z5387 u120 120),Z1937,Z1937⟩,⟨(R u84 Z2701 84),Z6430,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z641,(R (R Z3992 u12 12) u76 76),Z641,Z641⟩,⟨Z1391,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1391,Z1391⟩,⟨(R u121 Z2121 121),Z5535,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4203,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R Z4981 u78 78),Z1598,Z1598⟩,⟨(R Z2346 u125 125),Z5738,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7178 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7200,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4223,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1604,(R (R Z4988 u78 78) u120 120),Z1604,Z1604⟩,⟨(R u126 Z2386 126),Z5745,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3546,(R Z7596 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1021 84),(R Z4459 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z5279,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z5958,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3753,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1213 84),(R (R Z4769 u12 12) u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1954,(R Z5400 u120 120),Z1954,Z1954⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6454 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z3999 u12 12) u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1425 84),(R (R Z4870 u12 12) u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2131,Z5545,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,Z7327,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z4275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1646,(R (R Z5039 u78 78) u120 120),Z1646,Z1646⟩,⟨Z2425,(R Z5780 u120 120),Z2425,Z2425⟩⟩,⟨⟨Z292,Z3593,(R Z7753 u28 28),Z292⟩,⟨Z1082,(R Z4579 u120 120),Z1082,Z1082⟩,⟨Z1817,(R Z5311 u120 120),Z1817,Z1817⟩,⟨(R Z2608 u118 118),Z6046,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z3800,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z4792 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),(R Z5428 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6622,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4030 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1479,(R (R Z4889 u12 12) u76 76),Z1479,Z1479⟩,⟨(R u108 Z2217 108),(R Z5584 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3055 121),Z6926,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7396,(R u1 Z42 1)⟩,⟨(R u84 Z944 84),Z4334,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1692 65),(R Z5205 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2448,(R Z5815 u120 120),Z2448,Z2448⟩⟩,⟨⟨(R u71 Z318 71),Z3635,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R Z4663 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u100 Z1860 100),Z5334,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2646,Z6158,Z2646,Z2646⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z3861,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1328,(R (R Z4816 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2030,(R Z5470 u120 120),Z2030,Z2030⟩,⟨Z2868,Z6757,Z2868,Z2868⟩⟩,⟨⟨Z758,(R Z4063 u78 78),Z758,Z758⟩,⟨(R Z1547 u78 78),(R Z4937 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5622 u120 120),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u126 Z3202 126),(R Z6999 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,Z7506,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),Z4391,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1740 100),Z5233,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2487 108),Z5842,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3694,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1909 117),Z5367,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,(R Z6362 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R Z543 u76 76),Z3935,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1375,(R (R Z4851 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u57 Z2086 57),Z5502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z6839 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4110 u78 78) u120 120),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1583,(R Z4961 u78 78),Z1583,Z1583⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5651 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3255,(R Z7130 u28 28),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3326,(R Z7248 u28 28),(R u1 Z13 1)⟩,⟨Z859,(R Z4242 u120 120),Z859,Z859⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5010 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3551,(R Z7650 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),Z4523,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1788 u36 36),(R Z5289 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5982,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,⟨(R u84 Z1225 84),(R (R Z4775 u12 12) u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1968,(R Z5405 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2764 117),Z6514,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z657,(R (R Z4011 u12 12) u76 76),Z657,Z657⟩,⟨Z1433,(R (R Z4875 u12 12) u76 76),Z1433,Z1433⟩,⟨(R (R Z2161 u46 46) u58 58),Z5558,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7337,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4301 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,(R (R Z5044 u78 78) u120 120),Z1654,Z1654⟩,⟨Z2430,Z5790,Z2430,Z2430⟩⟩,⟨⟨(R Z297 u78 78),Z3609,(R Z7762 u28 28),(R Z297 u78 78)⟩,⟨(R u54 Z1095 54),Z4598,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u100 Z1848 100),Z5317,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2613,Z6082,Z2613,Z2613⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨Z1282,(R (R Z4797 u12 12) u76 76),Z1282,Z1282⟩,⟨(R u7 Z1997 7),Z5436,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2834,Z6650,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1490,Z1490⟩,⟨(R u108 Z2222 108),Z5601,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3059 121),Z6937,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,Z7418,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z4346,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1700 65),Z5211,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2452,(R Z5820 u120 120),Z2452,Z2452⟩⟩,⟨⟨(R u71 Z322 71),Z3645,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4682 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5339,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2652,Z6214,Z2652,Z2652⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨Z1339,(R (R Z4824 u12 12) u76 76),Z1339,Z1339⟩,⟨(R Z2053 u36 36),Z5476,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u54 Z2881 54),Z6772,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z772,(R Z4079 u78 78),Z772,Z772⟩,⟨Z1557,(R Z4942 u78 78),Z1557,Z1557⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5629 u120 120),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 Z3209 126),(R Z7043 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,Z7537,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4410 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1746,(R Z5244 u120 120),Z1746,Z1746⟩,⟨Z2495,Z5852,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z339 7),Z3710,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4738 u12 12) u76 76) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1924,Z5376,Z1924,Z1924⟩,⟨Z2677,Z6394,Z2677,Z2677⟩⟩,⟨⟨Z602,(R (R (R Z3975 u12 12) u76 76) u78 78),Z602,Z602⟩,⟨Z1379,(R (R Z4857 u12 12) u76 76),Z1379,Z1379⟩,⟨(R u57 Z2095 57),Z5511,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z6846 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z811,(R Z4116 u78 78),Z811,Z811⟩,⟨Z1588,(R Z4968 u78 78),Z1588,Z1588⟩,⟨Z2332,Z5715,Z2332,Z2332⟩,⟨(R Z3259 u125 125),(R Z7135 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z7295,(R u1 Z17 1)⟩,⟨Z884,Z4251,Z884,Z884⟩,⟨Z1633,(R Z5015 u78 78),Z1633,Z1633⟩,⟨Z2407,Z5767,Z2407,Z2407⟩⟩,⟨⟨Z267,Z3569,Z7724,Z267⟩,⟨(R u117 Z1056 117),(R Z4543 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1792 100),Z5297,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u54 Z2572 54),Z5998,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1975 u118 118),Z5410,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6538 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4019 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1447,Z1447⟩,⟨(R u108 Z2175 108),Z5566,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,Z7347,(R u65 Z34 65)⟩,⟨Z915,Z4311,Z915,Z915⟩,⟨Z1658,(R Z5050 u78 78),Z1658,Z1658⟩,⟨Z2437,Z5796,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z306 7),Z3614,Z7774,(R u7 Z306 7)⟩,⟨Z1107,Z4615,Z1107,Z1107⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5322,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2626,Z6114,Z2626,Z2626⟩⟩,⟨⟨Z458,Z3833,Z458,Z458⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4802 u12 12) u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2013 71),Z5441,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u53 53),Z6682,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4043 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1498 u125 125),(R (R (R Z4902 u12 12) u76 76) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2226,Z5609,Z2226,Z2226⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6968,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R Z7448 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z4358 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1706,(R Z5219 u120 120),Z1706,Z1706⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5826,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3661,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z4687,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1894 u53 53),Z5346,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2658,Z6298,Z2658,Z2658⟩⟩,⟨⟨(R Z515 u12 12),Z3881,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z4829 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2058,Z5481,Z2058,Z2058⟩,⟨Z2888,(R Z6783 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z779 u12 12),(R Z4089 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1566,(R Z4947 u78 78),Z1566,Z1566⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5635 u120 120),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7073,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3503,(R Z7578 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1013 84),Z4427,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1752 100),Z5263,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2500,(R Z5860 u120 120),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z343 7),Z3719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,(R (R (R Z4743 u12 12) u76 76) u78 78),Z1191,Z1191⟩,⟨Z1931,Z5382,Z1931,Z1931⟩,⟨(R u100 Z2695 100),Z6414,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z625,(R (R Z3984 u12 12) u76 76),Z625,Z625⟩,⟨Z1388,(R (R Z4861 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u121 Z2115 121),(R Z5518 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6882,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4194,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1594,(R (R Z4976 u78 78) u120 120),Z1594,Z1594⟩,⟨(R Z2342 u125 125),(R Z5722 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3291 126),Z7158,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R Z7310 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4260,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,(R Z5030 u78 78),Z1638,Z1638⟩,⟨Z2412,Z5774,Z2412,Z2412⟩⟩,⟨⟨Z271,Z3575,(R Z7745 u28 28),Z271⟩,⟨Z1070,Z4555,Z1070,Z1070⟩,⟨(R u100 Z1797 100),Z5302,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2584 u58 58),Z6018,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z4785 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z5421,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6562 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4024 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4884 u12 12) u76 76),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2207,Z5575,Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z6921,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7367,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4326,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1669 1),Z5198,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2441,(R Z5804 u120 120),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z314 7),Z3619,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),(R Z4639 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u100 Z1856 100),Z5329,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2637,(R Z6130 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,⟨Z1319,(R (R (R Z4810 u12 12) u76 76) u120 120),Z1319,Z1319⟩,⟨(R u71 Z2021 71),Z5462,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2863 117),Z6713,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4054 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),(R Z4930 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2234,Z5615,Z2234,Z2234⟩,⟨(R u108 Z3107 108),(R Z6992 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z7456,Z87⟩,⟨(R u84 Z1001 84),Z4371,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1735 u36 36),Z5224,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5836 u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3689,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z4721 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1900 117),Z5351,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2662,Z6342,Z2662,Z2662⟩⟩,⟨⟨Z535,Z3886,Z535,Z535⟩,⟨Z1369,(R (R Z4836 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2071,(R Z5496 u120 120),Z2071,Z2071⟩,⟨Z2897,Z6791,Z2897,Z2897⟩⟩,⟨⟨Z794,(R Z4095 u78 78),Z794,Z794⟩,⟨Z1579,(R Z4952 u78 78),Z1579,Z1579⟩,⟨Z2310,Z5642,Z2310,Z2310⟩,⟨Z3243,Z7112,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3519,(R Z7591 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1017 84),Z4441,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,Z5271,Z1756,Z1756⟩,⟨(R u57 Z2522 57),(R Z5867 u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3737,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R (R (R (R Z4748 u12 12) u76 76) u78 78) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u54 Z1940 54),Z5391,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6438,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z644,(R (R Z3994 u12 12) u76 76),Z644,Z644⟩,⟨Z1392,(R (R Z4866 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u121 Z2123 121),Z5536,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6887,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z843 65),Z4211,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,(R Z4983 u78 78),Z1600,Z1600⟩,⟨(R Z2347 u125 125),(R Z5740 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3303 126),Z7181,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41164 ok41164)
