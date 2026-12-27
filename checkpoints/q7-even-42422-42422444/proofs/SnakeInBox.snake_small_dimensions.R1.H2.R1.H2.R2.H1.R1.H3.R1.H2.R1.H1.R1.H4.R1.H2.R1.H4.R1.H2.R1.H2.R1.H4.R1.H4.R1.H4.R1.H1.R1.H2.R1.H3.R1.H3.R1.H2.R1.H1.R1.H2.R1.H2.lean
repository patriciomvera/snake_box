import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s21910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963973643681832) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 134700107169812) (lf 2751782921) (lf 2751782921)) (lf 14430134419) (lf 1693419988264484952)) (node (node (lf 614411) (lf 8855355984270085161004) (lf 614411) (lf 614411)) (node (lf 7583703085) (lf 7969759126551875895304) (lf 7583703085) (lf 7583703085)) (lf 120410684874907) (lf 3162395)) (node (node (lf 117110136283283) (lf 7896161326730020814902) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 972859989864153110) (lf 8523341871) (lf 8523341871)) (lf 1859747) (lf 3490139)) (node (node (lf 8117414157133615939732) (lf 8486511197877514797142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564237449) (lf 1071950177185366058) (lf 14564237449) (lf 14564237449)) (lf 132507192058063) (lf 1080990361923141643))) (node (node (node (lf 1204359) (lf 1080976068271767592) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1103489671583268896) (lf 102815948431523) (lf 102815948431523)) (lf 9003002018649834291348) (lf 1720444884563640382)) (node (node (lf 918828891648401540) (lf 7896026217641687826484) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134153036538020) (lf 7969849200743446724620) (lf 134153036538020) (lf 134153036538020)) (lf 8265136760400524181660) (lf 3244331)) (node (node (lf 14429642899) (lf 9150611981338590085174) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 7010555469509138186272) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 3539315)) (node (node (lf 10805813393) (lf 9150666044325327929434) (lf 10805813393) (lf 10805813393)) (node (lf 14698504387) (lf 999895881279586352) (lf 14698504387) (lf 14698504387)) (lf 62129856716849) (lf 9150359765465805717532))) (node (node (node (lf 4630814725) (lf 1144031961552699432) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 1103512761596231716) (lf 103915460059277) (lf 103915460059277)) (lf 9076770979996205891734) (lf 17249067233)) (node (node (lf 5435957257) (lf 8855392017465150701620) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 5903651740395191353366) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 140202699612367) (lf 3440961)) (node (node (lf 118757323341960) (lf 9372062984415078187066) (lf 118757323341960) (lf 118757323341960)) (node (lf 13758931139) (lf 1071944679627030560) (lf 13758931139) (lf 13758931139)) (lf 57731273498665) (lf 136348502523915)) (node (node (lf 15235113123) (lf 9372063008604333998182) (lf 15235113123) (lf 15235113123)) (node (lf 120960037978252) (lf 108858631127110) (lf 120960037978252) (lf 120960037978252)) (lf 2023651) (lf 9372062967922403770396))) (node (node (node (lf 581639) (lf 1117019159478976552) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1103503968992739416) (lf 7449468971) (lf 7449468971)) (lf 15101272277) (lf 3244301)) (node (node (lf 10134659219) (lf 9150593965840568942644) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 8781442895090918227990) (lf 103916399583387) (lf 103916399583387)) (lf 123710025179297) (lf 3244369)) (node (node (lf 1286173) (lf 8265123246295321624660) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 7969849215037097885734) (lf 56630687883331) (lf 56630687883331)) (lf 15168258218) (lf 963870384875814966)) (node (node (lf 1026919682161262724) (lf 1103466580496564236) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 62128917192781) (lf 7986798647) (lf 963869282075574312)))) (node (node (node (node (lf 286727) (lf 1008908577555300392) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 1103472078725873686) (lf 26940786647049) (lf 26940786647049)) (lf 48933972254741) (lf 136905708437720)) (node (node (lf 81000833945388945089052676) (lf 9150539918246993887276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 8191246156226359771144) (lf 132503030833297) (lf 132503030833297)) (lf 990912328639266970) (lf 3391773)) (node (node (lf 14295408773) (lf 9150539923744552026166) (lf 14295408773) (lf 14295408773)) (node (lf 140200551866551) (lf 7010483408616565243930) (lf 140200551866551) (lf 140200551866551)) (lf 57731139018789) (lf 3408225)) (node (node (lf 2214846491) (lf 8855464093750886432854) (lf 2214846491) (lf 2214846491)) (node (lf 118760544960648) (lf 891809488611885104) (lf 118760544960648) (lf 118760544960648)) (lf 16040911055) (lf 1144050653854679160))) (node (node (node (lf 1597587) (lf 1008922871206674472) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1103503965234642976) (lf 12550791339) (lf 12550791339)) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 1433745) (lf 8486322028001467220020) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1071933684510949388) (lf 1499191) (lf 1499191)) (lf 69825498701915) (lf 3309873)) (node (node (lf 10134659209) (lf 9372026953419035902006) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 792721502327144480) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 3424633)) (node (node (lf 123156108116112) (lf 8855464099248444571744) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436448843) (lf 7969903271426765963326) (lf 5436448843) (lf 5436448843)) (lf 141303419363505) (lf 8412535038512355262492))) (node (node (node (lf 13221568645) (lf 1117012562409111592) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123812) (lf 1103500667370799146) (lf 846773498580123812) (lf 846773498580123812)) (lf 53332287348821) (lf 1157564758855909600)) (node (node (lf 9731940489) (lf 8412679166894570913844) (lf 9731940489) (lf 9731940489)) (node (lf 8120623145) (lf 7010483406417541988374) (lf 8120623145) (lf 8120623145)) (lf 1144037465621479630) (lf 3227973)) (node (node (lf 50031738724379) (lf 9150593979034708475980) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1071944679627227168) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642341) (lf 100064618266664)) (node (node (lf 88253503491431971867082756) (lf 1103466580228128776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 999907975907491910) (lf 6376005711) (lf 6376005711)) (lf 2040053) (lf 918828887084204072))) (node (node (node (lf 1630343) (lf 1144050653250650152) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 6124949611188743929864) (lf 11879702695) (lf 11879702695)) (lf 16711885013) (lf 3244303)) (node (node (lf 14161207443) (lf 9150611980239078457396) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844155546) (lf 7969849206241004863510) (lf 855787295844155546) (lf 855787295844155546)) (lf 1153045214564941984) (lf 3375445)) (node (node (lf 18143888187405) (lf 8855446078252865290324) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 972868785957175334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 925741) (lf 1035940071326973963)) (node (node (lf 88859811120682653817520134) (lf 1103489670241091596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12396716473473078755344) (lf 16712130775) (lf 1035926877187244072)))) (node (node (node (node (lf 286739) (lf 1116994970222805032) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 1103472078994309146) (lf 3288670217) (lf 3288670217)) (lf 1531272257522401300) (lf 2105533)) (node (node (lf 112710479126669) (lf 9150593961442522431532) (lf 112710479126669) (lf 112710479126669)) (node (lf 131953275011216) (lf 675616916899020812) (lf 131953275011216) (lf 131953275011216)) (lf 14832853197) (lf 3244321)) (node (node (lf 117110136348821) (lf 9150548930943806783542) (lf 117110136348821) (lf 117110136348821)) (node (lf 139650796044470) (lf 792718203792261146) (lf 139650796044470) (lf 139650796044470)) (lf 134155788370084) (lf 3178857)) (node (node (lf 2080595991) (lf 9371981935014948159574) (lf 2080595991) (lf 2080595991)) (node (lf 12175202411205714526218) (lf 909823887121399856) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140203773452495) (lf 918820090991149084))) (node (node (node (lf 1409359877) (lf 1117009263874179112) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1103486373316771876) (lf 26941055131685) (lf 26941055131685)) (lf 119311441748119) (lf 140203773386943)) (node (node (lf 1695919) (lf 9150422829054728552500) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 792714903646765076) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195735) (lf 3277113)) (node (node (lf 14563860617) (lf 8855401027962940342330) (lf 14563860617) (lf 14563860617)) (node (lf 14161600707) (lf 7969849211738563002400) (lf 14161600707) (lf 14161600707)) (lf 1108016365720846534) (lf 3219847)) (node (node (lf 3422855203) (lf 9372063005305799114848) (lf 3422855203) (lf 3422855203)) (node (lf 5436448837) (lf 1071961172301447230) (lf 5436448837) (lf 5436448837)) (lf 140753663541424) (lf 9150539909450900865052))) (node (node (node (lf 11074183301) (lf 1080987063388209192) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 1103503967650562116) (lf 846773498580074636) (lf 846773498580074636)) (lf 14564384981) (lf 3350935)) (node (node (lf 11879456905) (lf 9371909858729212428340) (lf 11879456905) (lf 11879456905)) (node (lf 991273) (lf 8191102048734865047574) (lf 991273) (lf 991273)) (lf 53332690018385) (lf 3260743)) (node (node (lf 120407060603027) (lf 9150666036628746534988) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758931077) (lf 765702103586127908) (lf 13758931077) (lf 13758931077)) (lf 13282160193960349040680) (lf 126450682626059)) (node (node (lf 125906229436579) (lf 1103486371437723656) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 8191327257303536304202) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 1026915279751708712))) (node (node (node (lf 9740061023700435124228) (lf 7527091331768779194412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226795) (lf 7969714090555602108424) (lf 12819226795) (lf 12819226795)) (lf 2040025) (lf 3195157)) (node (node (lf 46732801187861) (lf 9372062981116543303732) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 891795194960723990) (lf 12685107357) (lf 12685107357)) (lf 15504023779) (lf 3539285)) (node (node (lf 1279039888305586188) (lf 9150611997831264501844) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14430101703) (lf 792726999885283370) (lf 14430101703) (lf 14430101703)) (lf 1957999) (lf 1026937272333533268)) (node (node (lf 127005875364007) (lf 1103503963892465676) (lf 127005875364007) (lf 127005875364007)) (lf 6107619411) (lf 17114783927) (lf 837769590141796392)))) (node (node (node (node (lf 1106053) (lf 981896874993221672) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1103500666297057306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9003002018649834406084) (lf 140753864720572)) (node (node (lf 112711552835717) (lf 9150666019036560490540) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 7969759128750899150860) (lf 1482805) (lf 1482805)) (lf 15101304989) (lf 3309861)) (node (node (lf 10256632915856606773254) (lf 8855446061760190873654) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516129) (lf 8191327230915257237530) (lf 516129) (lf 516129)) (lf 61029942616135) (lf 3309935)) (node (node (lf 1318945) (lf 8855446081551400173658) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 1071953475720052784) (lf 120410282221763) (lf 120410282221763)) (lf 7584211049) (lf 1035913683047612444))) (node (node (node (lf 2483134469) (lf 1026938369496236072) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 134701180911652) (lf 97318390292645) (lf 97318390292645)) (lf 122609976533143) (lf 1153061708313116862)) (node (node (lf 2214731789) (lf 9150503893848021368884) (lf 2214731789) (lf 2214731789)) (node (lf 104465886920854) (lf 81370840432660) (lf 104465886920854) (lf 104465886920854)) (lf 140202833862871) (lf 3506491)) (node (node (lf 14563942537) (lf 8855464078357723643962) (lf 14563942537) (lf 14563942537)) (node (lf 8338874188302428700867) (lf 7969885240535582031904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720617126) (lf 3408255)) (node (node (lf 11476967587) (lf 9150666049822886068324) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027460) (lf 1071961172301643838) (lf 120960038027460) (lf 120960038027460)) (lf 1666396739890462770) (lf 8855464061865049227292))) (node (node (node (lf 1105927) (lf 1080989262411497512) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 134704670638160) (lf 4228259887) (lf 4228259887)) (lf 15101272279) (lf 3260681)) (node (node (lf 1543675923) (lf 9150566944242804670516) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 7010555464011580047382) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1585320401457315920) (lf 3244363)) (node (node (lf 119857237680274) (lf 8412679184486756958292) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747289221) (lf 972867686445547556) (lf 117111747289221) (lf 117111747289221)) (lf 15235375275) (lf 963869285364187188)) (node (node (lf 125906229436549) (lf 1103503963624030216) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714443) (lf 130849266532432) (lf 16040714443) (lf 16040714443)) (lf 8523800679) (lf 819754091852234792))) (node (node (node (lf 1187977) (lf 9371765739143089799212) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 6272640657369000624136) (lf 16040583343) (lf 16040583343)) (lf 1558297154224275482) (lf 3227927)) (node (node (lf 10537312403) (lf 8412634131997808754742) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 909809595080851478) (lf 1564735) (lf 1564735)) (lf 1892579) (lf 3490135)) (node (node (lf 88521223348365) (lf 8855419057754612645974) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 891806191687614506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114734831) (lf 1117010364392734806)) (node (node (lf 1035927981531652230) (lf 1103473178103300116) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14295916739) (lf 9372063017957162926262) (lf 981884780365135912))))) (node (node (node (node (node (lf 155653) (lf 1116992771199516712) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 1103500665894404116) (lf 7046766631) (lf 7046766631)) (lf 14698569923) (lf 1153058410315284696)) (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 7969786148149640167432) (lf 7583703081) (lf 7583703081)) (lf 999920078253867210) (lf 3195163)) (node (node (lf 12147990677) (lf 8265096208204882935862) (lf 12147990677) (lf 12147990677)) (node (lf 8523341855) (lf 8781623039076013375510) (lf 8523341855) (lf 8523341855)) (lf 1876069) (lf 3539291)) (node (node (lf 8117414157133615939724) (lf 8855446079352376918102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14497136836) (lf 855780691592855600) (lf 14497136836) (lf 14497136836)) (lf 132507192058031) (lf 1117019160485757030))) (node (node (node (lf 1335431) (lf 1117004865827602472) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 1103490771094913056) (lf 11611234467) (lf 11611234467)) (lf 1761367) (lf 1720444884563509310)) (node (node (lf 918828892453707908) (lf 8043600170231632674868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134153036538004) (lf 891789699013197836) (lf 134153036538004) (lf 134153036538004)) (lf 1826911) (lf 3309867)) (node (node (lf 14429905047) (lf 9371972910223507357750) (lf 14429905047) (lf 14429905047)) (node (lf 5033730115) (lf 7305703374689027883040) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 3252619)) (node (node (lf 15100813469) (lf 9372026973210245202010) (lf 15100813469) (lf 15100813469)) (node (lf 981897982156300482) (lf 1071953475720249392) (lf 981897982156300482) (lf 981897982156300482)) (lf 7584161873) (lf 6715425576528734748700))) (node (node (node (lf 9463472261) (lf 1026940568519524392) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 134701315129382) (lf 103915728511141) (lf 103915728511141)) (lf 9076798002144061472918) (lf 17249018097)) (node (node (lf 3288604689) (lf 9150539922645040398388) (lf 3288604689) (lf 3288604689)) (node (lf 450613) (lf 7010456384819777716246) (lf 450613) (lf 450613)) (lf 140202699579599) (lf 3522881)) (node (node (lf 118757994446984) (lf 9150539935839179931724) (lf 118757994446984) (lf 118757994446984)) (node (lf 14295802051) (lf 8191327234213792120864) (lf 14295802051) (lf 14295802051)) (lf 66528037642343) (lf 963856091224653852)) (node (node (lf 1017906985415508131) (lf 9372063014101892137072) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1695823) (lf 8191327255104513048646) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 810742494416699432))) (node (node (node (lf 1122439) (lf 1144040757645852712) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 134704670769240) (lf 7449468967) (lf 7449468967)) (lf 15101272277) (lf 3293453)) (node (node (lf 10403094675) (lf 9371954894725486215220) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 7305766419586253045782) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214564942040) (lf 3260753)) (node (node (lf 18143888236565) (lf 9150566961834990714964) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 8191210143922015158310) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130857051963562) (lf 1008906381149601846)) (node (node (lf 1026919682631049348) (lf 1103469879031496716) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12396644407632502292496) (lf 7986667575) (lf 981883680853491752)))) (node (node (node (node (lf 155659) (lf 1026922976333217832) (lf 155659) (lf 155659)) (node (lf 2751766537) (lf 1103475377260806166) (lf 2751766537) (lf 2751766537)) (lf 1531272257522516036) (lf 140754200461528)) (node (node (lf 81000834017446539126980612) (lf 9150548925446248644652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 972852292208951304) (lf 97318457409680) (lf 97318457409680)) (lf 999919527894007962) (lf 3440925)) (node (node (lf 14295670933) (lf 8265105215404137693238) (lf 14295670933) (lf 14295670933)) (node (lf 140200551866543) (lf 7969714100451206758426) (lf 140200551866543) (lf 140200551866543)) (lf 6778560549) (lf 3440993)) (node (node (lf 2214846487) (lf 9150611998930776129622) (lf 2214846487) (lf 2214846487)) (node (lf 14497136776) (lf 7969885249331675054128) (lf 14497136776) (lf 14497136776)) (lf 16040911023) (lf 774704900767809564))) (node (node (node (lf 1597603) (lf 1026937269984591912) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 134700912672800) (lf 12550758563) (lf 12550758563)) (lf 103367511432038939215151174) (lf 141304358756543)) (node (node (lf 1695889) (lf 8855256909476329340980) (lf 1695889) (lf 1695889)) (node (lf 4228309031) (lf 675621314945531924) (lf 4228309031) (lf 4228309031)) (lf 69825498701911) (lf 3424565)) (node (node (lf 14563860629) (lf 9372062982216054931510) (lf 14563860629) (lf 14563860629)) (node (lf 14161584323) (lf 8781442900588476366880) (lf 14161584323) (lf 14161584323)) (lf 135805726941351) (lf 3449251)) (node (node (lf 1335331) (lf 9150612004428334268512) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 972881979022901310) (lf 44535388921869) (lf 44535388921869)) (lf 17181843694) (lf 9150404801462079504412))) (node (node (node (lf 10000375941) (lf 1144034160575987752) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1103500667773452336) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 3187075)) (node (node (lf 10805715085) (lf 8486466143189543338036) (lf 10805715085) (lf 10805715085)) (node (lf 434217) (lf 7969714098252183502870) (lf 434217) (lf 434217)) (lf 1144037465621446862) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 9371954907919625748556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 6494001601647080685604) (lf 125908377182403) (lf 125908377182403)) (lf 62129454227497) (lf 116557292929064)) (node (node (lf 88255274378863047984037892) (lf 1103469878763061256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 1071965570348154950) (lf 7449747535) (lf 7449747535)) (lf 2007269) (lf 963864884028997672))) (node (node (node (lf 1122313) (lf 6715425585324827770924) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 7969624018563054534664) (lf 12819243183) (lf 12819243183)) (lf 16711950553) (lf 3260687)) (node (node (lf 14161240211) (lf 8855473082258443518004) (lf 14161240211) (lf 14161240211)) (node (lf 103366643761306) (lf 8191210135125922136086) (lf 103366643761306) (lf 103366643761306)) (lf 1153045214564909216) (lf 3391829)) (node (node (lf 1279039888305635348) (lf 9150593983432754987092) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13893165251) (lf 8781623047872106397734) (lf 13893165251) (lf 13893165251)) (lf 827469) (lf 1117004866834595916)) (node (node (lf 88859811120685952352403462) (lf 1103492968776024076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 16712130743) (lf 1080962874132037672)))) (node (node (node (node (lf 548883) (lf 1144016568389681192) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 1103475377529241626) (lf 7046832169) (lf 7046832169)) (lf 119311307530389) (lf 2007261)) (node (node (lf 112711552868493) (lf 9371954890327439704108) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 7969714092754625363980) (lf 3959857203) (lf 3959857203)) (lf 14832853149) (lf 3277089)) (node (node (lf 117110136283269) (lf 9150566945342316298294) (lf 117110136283269) (lf 117110136283269)) (node (lf 139650796044462) (lf 7969849208440028119066) (lf 139650796044462) (lf 139650796044462)) (lf 1099004218327990436) (lf 3228009)) (node (node (lf 4228112411) (lf 9150666042126304673878) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500754599946) (lf 972874282441506864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140203773452463) (lf 954848888546983964))) (node (node (node (lf 2483101701) (lf 1144030862041055272) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1103489671851704356) (lf 26941055131661) (lf 26941055131661)) (lf 135804250415255) (lf 1153061708850118878)) (node (node (lf 113261375783046) (lf 8265060178308352278580) (lf 113261375783046) (lf 113261375783046)) (node (lf 105015642742935) (lf 792714905257377812) (lf 105015642742935) (lf 105015642742935)) (lf 123710025195727) (lf 3359035)) (node (node (lf 10805747849) (lf 9150548933142830039098) (lf 10805747849) (lf 10805747849)) (node (lf 15235342531) (lf 8191210140623480274976) (lf 15235342531) (lf 15235342531)) (lf 1108016365720846502) (lf 3416479)) (node (node (lf 6644080675) (lf 8855473108646722584676) (lf 6644080675) (lf 6644080675)) (node (lf 44535388872717) (lf 8191327250706466537534) (lf 44535388872717) (lf 44535388872717)) (lf 17181843632) (lf 9150548916650155622428))) (node (node (node (lf 13221666949) (lf 1117015860944044072) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 134703462613062) (lf 1433647) (lf 1433647)) (lf 136903762043093) (lf 3178761)) (node (node (lf 11879587985) (lf 8265123228703135580212) (lf 11879587985) (lf 11879587985)) (node (lf 1405189058061565992) (lf 8781397859094644441110) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 53332690018337) (lf 3293511)) (node (node (lf 120409073885339) (lf 9372062994310682837068) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674949) (lf 7969786163542802956324) (lf 15369674949) (lf 15369674949)) (lf 16040878283) (lf 136348502523944)) (node (node (lf 99517413499013) (lf 1103490769484300296) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 972888577166475338) (lf 7449862223) (lf 7449862223)) (lf 8523817079) (lf 1080958476085461032))) (node (node (node (lf 1188972292462395396) (lf 8412535047308448284716) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16040452267) (lf 6125057697579801018376) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3277077)) (node (node (lf 46732801122309) (lf 8264979114614571089974) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 7969885235038023893014) (lf 12685058221) (lf 12685058221)) (lf 1876195) (lf 3359063)) (node (node (lf 88521223397525) (lf 9150621005030519259220) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503843527) (lf 855777393057972266) (lf 15503843527) (lf 15503843527)) (lf 69826572574823) (lf 1117009264881107028)) (node (node (lf 819750800901554310) (lf 134699570495500) (lf 819750800901554310) (lf 819750800901554310)) (lf 5839151123) (lf 16577781975) (lf 918834384642424872)))) (node (node (node (node (lf 1204357) (lf 1008918473160097832) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 134700510019610) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 9003002018649834406036) (lf 2089087)) (node (node (lf 112711552966797) (lf 9372062976718496792620) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557072917) (lf 765688909446594572) (lf 3557072917) (lf 3557072917)) (lf 14832804045) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 9150593966940080570422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228259873) (lf 972862188887408666) (lf 4228259873) (lf 4228259873)) (lf 61029942616103) (lf 3391859)) (node (node (lf 6509830173) (lf 9150593986731289870426) (lf 6509830173) (lf 6509830173)) (node (lf 13758980291) (lf 8191327243009885143088) (lf 13758980291) (lf 13758980291)) (lf 7584211025) (lf 1080949679992406044))) (node (node (node (lf 4630618117) (lf 1035945568885194792) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1103500666968145956) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (node (lf 5435957261) (lf 7896161325630509187124) (lf 5435957261) (lf 5435957261)) (node (lf 135252682399910) (lf 1071938082557263892) (lf 135252682399910) (lf 135252682399910)) (lf 140202833862863) (lf 3522875)) (node (node (lf 87970997764232) (lf 9150611983537613340730) (lf 87970997764232) (lf 87970997764232)) (node (lf 1613893) (lf 891800694129475616) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 3441023)) (node (node (lf 15235063971) (lf 9372026978707803340900) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 1071964470836527172) (lf 112713499443340) (lf 112713499443340)) (lf 2023669) (lf 9150611967044938924060))) (node (node (node (lf 73735) (lf 1117018059967332392) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 134705073340496) (lf 7449485359) (lf 7449485359)) (lf 16711885015) (lf 3293449)) (node (node (lf 1812111379) (lf 9371927873127721943092) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 7305703369191469744150) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1585320401457315872) (lf 3342667)) (node (node (lf 119859250954395) (lf 8486466160781729382484) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907840311429) (lf 7010555472807673069606) (lf 125907840311429) (lf 125907840311429)) (lf 15973761226) (lf 1116991672695062580)) (node (node (lf 810742502000967812) (lf 1103512759717183496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966972615) (lf 999917871512141912) (lf 14966972615) (lf 14966972615)) (lf 8523800663) (lf 837768490630152232))) (node (node (node (lf 106507) (lf 9150422824656682041388) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 6494001586253917896712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1558295504352788506) (lf 3277079)) (node (node (lf 12147925139) (lf 8855355989767643299894) (lf 12147925139) (lf 12147925139)) (node (lf 4228341815) (lf 82470352060438) (lf 4228341815) (lf 4228341815)) (lf 15504007363) (lf 3359067)) (node (node (lf 103914654638221) (lf 9150566962934502342742) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564253893) (lf 7969903260431649685546) (lf 14564253893) (lf 14564253893)) (lf 16175194319) (lf 1117015861950873696)) (node (node (lf 2751782949) (lf 1103475377126588436) (lf 2751782949) (lf 2751782949)) (lf 14295916691) (lf 2039929) (lf 1008906378532012072))))) (node (node (node (node (node (lf 286725) (lf 1144014369366392872) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1103503964429336596) (lf 57727112241161) (lf 57727112241161)) (lf 14698569875) (lf 140754200477940)) (node (node (lf 42334217805837) (lf 8412670155297269645356) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 792708308187611144) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 999920078253867162) (lf 3326235)) (node (node (lf 14295474325) (lf 8412670160794827784246) (lf 14295474325) (lf 14295474325)) (node (lf 69823216705591) (lf 999881587628425238) (lf 69823216705591) (lf 69823216705591)) (lf 6778806341) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 9150593984532266614870) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118760544960648) (lf 7969849220534656024624) (lf 118760544960648) (lf 118760544960648)) (lf 140203907735759) (lf 1117019159478976523))) (node (node (node (lf 1597575) (lf 1144026463994478632) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 134700912476192) (lf 12550774955) (lf 12550774955)) (lf 52232775720983) (lf 1720444884026638398)) (node (node (lf 81605370723245044590002182) (lf 8264961099116549947444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566636692) (lf 8191327223218675843084) (lf 134152566636692) (lf 134152566636692)) (lf 53332690034775) (lf 3326251)) (node (node (lf 963870385950048390) (lf 9150620988537844842550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033746499) (lf 792721500716531744) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 3375481)) (node (node (lf 123705863938193) (lf 9372063002007264231514) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679437) (lf 891817185193279550) (lf 1679437) (lf 1679437)) (lf 7583965233) (lf 8855247889082935050268))) (node (node (node (lf 10000343173) (lf 1035947767908483112) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1103500667102363686) (lf 97318390243469) (lf 97318390243469)) (lf 9076798001593970114710) (lf 17249018081)) (node (node (lf 5436088337) (lf 8043744285419708792884) (lf 5436088337) (lf 5436088337)) (node (lf 450601) (lf 693636812966674454) (lf 450601) (lf 450601)) (lf 1008928926708973774) (lf 3547567)) (node (node (lf 118757994430600) (lf 9150548943038434689100) (lf 118757994430600) (lf 118757994430600)) (node (lf 15369543875) (lf 972865487422292000) (lf 15369543875) (lf 15369543875)) (lf 62129454243881) (lf 1116978478555529244)) (node (node (lf 1351717) (lf 1103463281693196296) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 972886378143219782) (lf 5436465227) (lf 5436465227)) (lf 1859795) (lf 819749693805658152))) (node (node (node (lf 1237127) (lf 1117024657037197352) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1103512765085892696) (lf 7449600047) (lf 7449600047)) (lf 16711885013) (lf 3162383)) (node (node (lf 14161191059) (lf 8486529193584326639668) (lf 14161191059) (lf 14161191059)) (node (lf 104466222637226) (lf 7453340372176197894166) (lf 104466222637226) (lf 104466222637226)) (lf 1013431976714764448) (lf 3293521)) (node (node (lf 18143888236557) (lf 8412724220483030745172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 8781505954281794551846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 925797) (lf 1116992772206690358)) (node (node (lf 88858040197222780681601030) (lf 1103472078054785036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12396716465226540220432) (lf 17114800375) (lf 1008905279020367912)))) (node (node (node (node (lf 286731) (lf 1035930175722176552) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 134700241387542) (lf 7046766629) (lf 7046766629)) (lf 1531272257522515988) (lf 2105589)) (node (node (lf 112709673787525) (lf 8412724198492798189612) (lf 112709673787525) (lf 112709673787525)) (node (lf 131953275027628) (lf 8191327221019652587528) (lf 131953275027628) (lf 131953275027628)) (lf 15101305051) (lf 3490077)) (node (node (lf 99516339626117) (lf 8412679167994082541622) (lf 99516339626117) (lf 99516339626117)) (node (lf 140200551833775) (lf 765696606027989018) (lf 140200551833775) (lf 140200551833775)) (lf 125909316706469) (lf 3490145)) (node (node (lf 4228128799) (lf 9371972927815693402198) (lf 4228128799) (lf 4228128799)) (node (lf 14497120392) (lf 891809490222497840) (lf 14497120392) (lf 14497120392)) (lf 17114718415) (lf 810733698323644444))) (node (node (node (lf 873787397950718084) (lf 1035944469373550632) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 837765199746654370) (lf 1103473179177041956) (lf 837765199746654370) (lf 837765199746654370)) (lf 103367511432038939215151126) (lf 140204310388927)) (node (node (lf 1433735) (lf 9150404814656219037748) (lf 1433735) (lf 1433735)) (node (lf 4228309015) (lf 693635713455046676) (lf 4228309015) (lf 4228309015)) (lf 69825364451415) (lf 3522869)) (node (node (lf 10805764233) (lf 9150503897146556252218) (lf 10805764233) (lf 10805764233)) (node (lf 15235326147) (lf 7305766425083811184672) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 3506553)) (node (node (lf 2617548835) (lf 9150621011627589025888) (lf 2617548835) (lf 2617548835)) (node (lf 5167996997) (lf 999903577189777470) (lf 5167996997) (lf 5167996997)) (lf 140753663541424) (lf 9150422815860589019164))) (node (node (node (lf 11074117765) (lf 1026943867054456872) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 134702925742142) (lf 846773498580123788) (lf 846773498580123788)) (lf 66526963769431) (lf 3260675)) (node (node (lf 11879456909) (lf 8855401024664405458996) (lf 11879456909) (lf 11879456909)) (node (lf 991285) (lf 720658410730946582) (lf 991285) (lf 991285)) (lf 1144036915530088654) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 8855464088253328293964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295867589) (lf 747687705076613156) (lf 14295867589) (lf 14295867589)) (lf 66527500738601) (lf 117656804573224)) (node (node (lf 99517413499043) (lf 1103472077786349576) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214727) (lf 972888576092667978) (lf 5302214727) (lf 5302214727)) (lf 2007253) (lf 981879282806915112))) (node (node (node (lf 9740061023700435124228) (lf 9150395803058917769260) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040468655) (lf 8191029983444245594120) (lf 16040468655) (lf 16040468655)) (lf 1843417) (lf 3293455)) (node (node (lf 945840594210685075) (lf 9150620987438333214772) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12685107381) (lf 855766399552307222) (lf 12685107381) (lf 12685107381)) (lf 1153045214430691488) (lf 3424597)) (node (node (lf 1279039888305635340) (lf 8486529211176512684116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14430036163) (lf 999890383721447462) (lf 14430036163) (lf 14430036163)) (lf 827437) (lf 963886877550231636)) (node (node (lf 100617059360931) (lf 134699570298892) (lf 100617059360931) (lf 100617059360931)) (lf 5839167571) (lf 17114783975) (lf 1116991671687872552)))) (node (node (node (node (lf 548899) (lf 954875276826345512) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 1103489671180615706) (lf 7046766601) (lf 7046766601)) (lf 117112149942421) (lf 2007229)) (node (node (lf 95118293049477) (lf 8855464070661142249516) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187619) (lf 7969732107153134878732) (lf 3557187619) (lf 3557187619)) (lf 15101305045) (lf 3195173)) (node (node (lf 7822230220957683957892) (lf 9371927874227233570870) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139650796011694) (lf 891797395594592282) (lf 139650796011694) (lf 139650796011694)) (lf 134155788124324) (lf 3342697)) (node (node (lf 6375596059) (lf 9372026971011221946454) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 999895880608383024) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762097385646) (lf 963856087935942684))) (node (node (node (lf 4630585349) (lf 981902372551442472) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 1103490771363348516) (lf 24741897609229) (lf 24741897609229)) (lf 122609976631495) (lf 1153061708850118846)) (node (node (lf 1187857) (lf 8412634130898297126964) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 855765300040679444) (lf 135802505322663) (lf 135802505322663)) (lf 140202833862875) (lf 3391803)) (node (node (lf 14563942549) (lf 9150566947541339553850) (lf 14563942549) (lf 14563942549)) (node (lf 14161633475) (lf 855771897110446112) (lf 14161633475) (lf 14161633475)) (lf 1071983720075411622) (lf 3359103)) (node (node (lf 2886000675) (lf 9150621013826612281444) (lf 2886000675) (lf 2886000675)) (node (lf 5436448781) (lf 972881980096708670) (lf 5436448781) (lf 5436448781)) (lf 974899) (lf 9150593952646429409308))) (node (node (node (lf 13221798021) (lf 1144037459110920232) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1103500669249847366) (lf 3288719403) (lf 3288719403)) (lf 14564384981) (lf 3211529)) (node (node (lf 792721505079361672) (lf 8412697181293080428596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1531963) (lf 765694405394120726) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3342663)) (node (node (lf 120409073868947) (lf 8043744303011894837332) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295801989) (lf 792723701350400036) (lf 14295801989) (lf 14295801989)) (lf 16040878251) (lf 139647037456424)) (node (node (lf 125906229502117) (lf 134699301863432) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198023) (lf 8781623067663315697738) (lf 13893198023) (lf 13893198023)) (lf 8121147495) (lf 1116987273641295912))) (node (node (node (lf 1188972292932182022) (lf 8855256905078282829868) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12819226791) (lf 7969732104954111623176) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3162391)) (node (node (lf 10182836931262867980292) (lf 8412553067204515938358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058205) (lf 891795196571336726) (lf 12685058205) (lf 12685058205)) (lf 15369789635) (lf 3408215)) (node (node (lf 88521223397517) (lf 9150666041026793046100) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503909063) (lf 7969849217236121141290) (lf 15503909063) (lf 15503909063)) (lf 13503521126143398363182) (lf 1008923973335646294)) (node (node (lf 1035923583015338118) (lf 1103469879568367636) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14430150867) (lf 16577781943) (lf 954863182198259752)))) (node (node (node (node (lf 1335429) (lf 1026932871938015272) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 1103472079396962336) (lf 102816082665643) (lf 102816082665643)) (lf 9002984002601856041108) (lf 69826438225983)) (node (node (lf 774704907479523460) (lf 7527091336166825705524) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1387137825643986964) (lf 7969786150348663422988) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832803997) (lf 3260711)) (node (node (lf 10256777044238822162438) (lf 8486529194683838267446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 401441) (lf 7010510433512864399392) (lf 401441) (lf 401441)) (lf 57731273252903) (lf 3424627)) (node (node (lf 6509830161) (lf 9150612001129799385178) (lf 6509830161) (lf 6509830161)) (node (lf 14698520779) (lf 972874283515314224) (lf 14698520779) (lf 14698520779)) (lf 62129856913489) (lf 1116978477548240924))) (node (node (node (lf 2483200005) (lf 1080981565829988392) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 1103503965503078436) (lf 103915460059301) (lf 103915460059301)) (lf 8191327264458147414166) (lf 17249067257)) (node (node (lf 2214731785) (lf 8043735278220454035508) (lf 2214731785) (lf 2214731785)) (node (lf 135252682399894) (lf 972858890352525332) (lf 135252682399894) (lf 135252682399894)) (lf 122610245099727) (lf 3350935)) (node (node (lf 972865490509791368) (lf 9371972912422530613306) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 55531042086981) (lf 7969903254934091546656) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243941) (lf 3506559)) (node (node (lf 11476983971) (lf 9372063007504822370404) (lf 11476983971) (lf 11476983971)) (node (lf 120960038027404) (lf 909835983359918150) (lf 120960038027404) (lf 120960038027404)) (lf 2007267) (lf 9150620974244193681436))) (node (node (node (lf 188423) (lf 1144039658134208552) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 16442523728) (lf 3154468903) (lf 3154468903)) (lf 1777879) (lf 3326217)) (node (node (lf 1812127763) (lf 8412724202890844700724) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814563866) (lf 792716003158392854) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1585320401457250336) (lf 3178833)) (node (node (lf 981886983818403986) (lf 8855401042256591503444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8412670172895966150788) (lf 7969786164642314584102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15973761194) (lf 1144013270459334708)) (node (node (lf 1026919682631049378) (lf 1103463281961631756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16040714439) (lf 1071975465952804952) (lf 16040714439) (lf 16040714439)) (lf 8523800631) (lf 918833285130780712))) (node (node (node (lf 221195) (lf 9371783753541599313964) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 7969741112153366380552) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 3293463)) (node (node (lf 14295408787) (lf 9150503894947532996662) (lf 14295408787) (lf 14295408787)) (node (lf 8523341883) (lf 1071939182068891670) (lf 8523341883) (lf 8523341883)) (lf 15504007331) (lf 3391835)) (node (node (lf 6936696433977169445004) (lf 9371927891819419615318) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277897) (lf 972870984980430890) (lf 13356277897) (lf 13356277897)) (lf 16175194287) (lf 1035953265466703883)) (node (node (lf 22542605918217) (lf 1103486372243030036) (lf 22542605918217) (lf 22542605918217)) (lf 14698602707) (lf 8121147497) (lf 1026920777309929512))))) (node (node (node (node (node (lf 548869) (lf 954865381221548072) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 1103469879702585366) (lf 3288670245) (lf 3288670245)) (lf 8043744303020015894674) (lf 1153058410315284696)) (node (node (lf 80999653353768227677749252) (lf 8855392013067104190508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 7969849198544423469064) (lf 132503030849709) (lf 132503030849709)) (lf 999920078253801626) (lf 3375389)) (node (node (lf 12147925125) (lf 8855392018564662329398) (lf 12147925125) (lf 12147925125)) (node (lf 105015911309487) (lf 1071939182069088278) (lf 105015911309487) (lf 105015911309487)) (lf 7047258181) (lf 3342687)) (node (node (lf 8117414157133615890572) (lf 8486529212276024311894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13289160840) (lf 855780693203468336) (lf 13289160840) (lf 13289160840)) (lf 17114718439) (lf 1117024658043895920))) (node (node (node (lf 1335443) (lf 963886874261880872) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1103500666699710496) (lf 11745452195) (lf 11745452195)) (lf 48934106488855) (lf 141304358887647)) (node (node (lf 1187975) (lf 8412535051706494795828) (lf 1187975) (lf 1187975)) (node (lf 1098981675319459988) (lf 972854492306014220) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 53332690034767) (lf 3244337)) (node (node (lf 10805764245) (lf 9150666024534118629430) (lf 10805764245) (lf 10805764245)) (node (lf 13356277955) (lf 7969786161343779700768) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 3408249)) (node (node (lf 15100813457) (lf 8486529217773582450784) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 891817186803892286) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665) (lf 9150395794262824747036))) (node (node (node (lf 11074084997) (lf 1080983764853276712) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 134701583564842) (lf 103915728511117) (lf 103915728511117)) (lf 1777753) (lf 17248952545)) (node (node (lf 5436219409) (lf 8265105214304626065460) (lf 5436219409) (lf 5436219409)) (node (lf 991287) (lf 6493974572352735019030) (lf 991287) (lf 991287)) (lf 1144037465621479638) (lf 3195205)) (node (node (lf 1269787) (lf 9150566957436944203852) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 8781623044573571514400) (lf 117111747289283) (lf 117111747289283)) (lf 66527500754985) (lf 98965106622504)) (node (node (lf 55528894308389) (lf 1103464381204840456) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 8781623065464292442182) (lf 5436465223) (lf 5436465223)) (lf 135256306630866) (lf 837764092583575592))) (node (node (node (lf 1368199) (lf 1144046255204073512) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 134705073422430) (lf 11879702699) (lf 11879702699)) (lf 1777877) (lf 3211535)) (node (node (lf 10403111059) (lf 8855464075059188760628) (lf 10403111059) (lf 10403111059)) (node (lf 104466222637210) (lf 855766397941694486) (lf 104466222637210) (lf 104466222637210)) (lf 9445746397716005191840) (lf 3342673)) (node (node (lf 15944730714125) (lf 8486511196778003169364) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511622) (lf 8191327237512327004198) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 925773) (lf 1144014369970962486)) (node (node (lf 88859811084653856798556166) (lf 1103473177566429196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12396716473473078771728) (lf 16712130791) (lf 1026919677798285352)))) (node (node (node (node (lf 548875) (lf 1080966172666970152) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 1103469879971020826) (lf 57727112224777) (lf 57727112224777)) (lf 1531270608053633044) (lf 2105565)) (node (node (lf 95118293082253) (lf 8855446056262632734764) (lf 95118293082253) (lf 95118293082253)) (node (lf 131953275027600) (lf 972852293282758664) (lf 131953275027600) (lf 131953275027600)) (lf 14832853205) (lf 3522845)) (node (node (lf 117108525670533) (lf 8855401025763917086774) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015844192430) (lf 792718202181648410) (lf 105015844192430) (lf 105015844192430)) (lf 134155788370116) (lf 3514795)) (node (node (lf 6375612447) (lf 9150621006130030886998) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 8781541988576371720240) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 819740897712603164))) (node (node (node (lf 872488965) (lf 1080980466318344232) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1103475378200330276) (lf 1417261) (lf 1417261)) (lf 103367511405016791359471638) (lf 140204310257855)) (node (node (lf 1695879) (lf 9371765743541136310324) (lf 1695879) (lf 1695879)) (node (lf 3691307031) (lf 765693307493105684) (lf 3691307031) (lf 3691307031)) (lf 105784551419033653416149022) (lf 3178809)) (node (node (lf 14563942551) (lf 9150539925943575281722) (lf 14563942551) (lf 14563942551)) (node (lf 13624729795) (lf 855771895499833376) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 3187075)) (node (node (lf 2885984291) (lf 9150666047623862812768) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 104460584615998) (lf 42336231399437) (lf 42336231399437)) (lf 16175186096) (lf 9150503880653881835548))) (node (node (node (lf 13221601413) (lf 1035951066443415592) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 134703328395332) (lf 846771849111306380) (lf 846771849111306380)) (lf 66526963769429) (lf 3318163)) (node (node (lf 10805715081) (lf 9150548929844295155764) (lf 10805715081) (lf 10805715081)) (node (lf 8120606761) (lf 7969741119849947774998) (lf 8120606761) (lf 8120606761)) (lf 1843297) (lf 3227975)) (node (node (lf 102814874558611) (lf 9150611993433217990732) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369609413) (lf 7969759141945038684196) (lf 15369609413) (lf 15369609413)) (lf 66528037642281) (lf 123154362794024)) (node (node (lf 125905692565667) (lf 1103475376321282056) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 111057654382666) (lf 6375989319) (lf 6375989319)) (lf 2007221) (lf 1008900880973791272))) (node (node (node (lf 1188959098322862084) (lf 6863008545114027376684) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 7969687068957837836296) (lf 11745452199) (lf 11745452199)) (lf 16711950553) (lf 3326223)) (node (node (lf 1220629) (lf 9150666023434607001652) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 8781505945485701529622) (lf 12685107373) (lf 12685107373)) (lf 6913040483) (lf 3490133)) (node (node (lf 1279038238836817932) (lf 8855464092651374805076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503777987) (lf 7969786166841337839658) (lf 15503777987) (lf 15503777987)) (lf 630829) (lf 1008922873824018516)) (node (node (lf 127005875298467) (lf 1103500665357533196) (lf 127005875298467) (lf 127005875298467)) (lf 6107603027) (lf 17114783959) (lf 1144013269854748712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882476215304232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 134700509823002) (lf 1400875) (lf 1400875)) (lf 121510330671253) (lf 1810621)) (node (node (lf 112710479093893) (lf 9150611975841031946284) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 738667311682322444) (lf 3959873587) (lf 3959873587)) (lf 15101305037) (lf 3260709)) (node (node (lf 1237015) (lf 8412724203990356328502) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 972862187813601306) (lf 516145) (lf 516145)) (lf 1892455) (lf 3285391)) (node (node (lf 4228112407) (lf 9372062999808240975958) (lf 4228112407) (lf 4228112407)) (node (lf 13893214411) (lf 96764003221552) (lf 13893214411) (lf 13893214411)) (lf 1974385) (lf 1026906483658653724))) (node (node (node (lf 1409392645) (lf 1008923970718318632) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1103492970386636836) (lf 26941055082509) (lf 26941055082509)) (lf 135804653068487) (lf 1153061708849987774)) (node (node (lf 1140957193) (lf 8855355988668131672116) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 891794097059708948) (lf 135801968320663) (lf 135801968320663)) (lf 123710025162959) (lf 3440955)) (node (node (lf 14563844233) (lf 9150593969139103825978) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 8781505950983259668512) (lf 15235375299) (lf 15235375299)) (lf 1108012517094375590) (lf 3383707)) (node (node (lf 11208532131) (lf 9371981942711529554020) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 8781623061066245931070) (lf 112713566560397) (lf 112713566560397)) (lf 679987) (lf 9371954881531346681884))) (node (node (node (lf 7231862348606289805445) (lf 1035953265466703912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 134703731048522) (lf 3288719399) (lf 3288719399)) (lf 136904298930391) (lf 3227913)) (node (node (lf 1204243) (lf 8855419039062914973748) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 765694407004733462) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3195211)) (node (node (lf 102265051635858) (lf 8265105231896812109908) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369543813) (lf 7969849213937586257956) (lf 15369543813) (lf 15369543813)) (lf 16040681643) (lf 819754097288069172)) (node (node (lf 125905692565637) (lf 1103500665089097736) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 118754235842640) (lf 14966972619) (lf 14966972619)) (lf 8121147479) (lf 1144008871808172072))) (node (node (node (lf 1122437) (lf 9150404810258172526636) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 738665112659066888) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275530) (lf 3211543)) (node (node (lf 10182981059645083369476) (lf 9150422830154240180278) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 7969903249436533407766) (lf 12684992669) (lf 12684992669)) (lf 15369789603) (lf 3424599)) (node (node (lf 86322065875085) (lf 9372062998708729348180) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044291) (lf 7969885246033140170794) (lf 127008023044291) (lf 127008023044291)) (lf 16175194343) (lf 1026938371845161046)) (node (node (lf 1035927981061849222) (lf 1103472078591655956) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698586323) (lf 16577650871) (lf 963870381587218472)))) (node (node (node (node (lf 1597573) (lf 1035940071326973992) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 1103475377931894816) (lf 11745468587) (lf 11745468587)) (lf 9003002017000365523092) (lf 1720444884563640414)) (node (node (lf 918820095555379332) (lf 7822239241346715402292) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915996881045) (lf 792710507210866700) (lf 103915996881045) (lf 103915996881045)) (lf 14832738461) (lf 3309863)) (node (node (lf 12282159251) (lf 8855464076158700388406) (lf 12282159251) (lf 12282159251)) (node (lf 175926021586976) (lf 7969741125347505913888) (lf 175926021586976) (lf 175926021586976)) (lf 56631493189671) (lf 3506547)) (node (node (lf 10625756950164884652048) (lf 9150621008329054142554) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698537163) (lf 8781623053369664536624) (lf 14698537163) (lf 14698537163)) (lf 62129856913457) (lf 1144000075715117084))) (node (node (node (lf 4630683653) (lf 1117010363385823272) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 134701181108260) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571222) (lf 17249067249)) (node (node (lf 3288473609) (lf 8265096207105371308084) (lf 3288473609) (lf 3288473609)) (node (lf 135252212498582) (lf 1071938082557460500) (lf 135252212498582) (lf 135252212498582)) (lf 140202699612375) (lf 3408193)) (node (node (lf 118757994446996) (lf 9150666026733141884986) (lf 118757994446996) (lf 118757994446996)) (node (lf 11953940561512599404548) (lf 87967910199328) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66527500755045) (lf 3539327)) (node (node (lf 15235080355) (lf 9150666050922397696102) (lf 15235080355) (lf 15235080355)) (node (lf 990904631520952460) (lf 8781560015069509140550) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007251) (lf 9150666010240467468316))) (node (node (node (lf 319495) (lf 1080990361923141672) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 134706147213392) (lf 4228243499) (lf 4228243499)) (lf 16711885015) (lf 3195149)) (node (node (lf 5570224147) (lf 8855446060660679245876) (lf 5570224147) (lf 5570224147)) (node (lf 105016045559979) (lf 792716004769005590) (lf 105016045559979) (lf 105016045559979)) (lf 1585320401054597152) (lf 3211601)) (node (node (lf 119859250946194) (lf 9150548947436481200212) (lf 119859250946194) (lf 119859250946194)) (node (lf 1630279) (lf 792724800862027814) (lf 1630279) (lf 1630279)) (lf 15973564586) (lf 954863185621057590)) (node (node (lf 1026915284114751620) (lf 1103464381473275916) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040845519) (lf 7986798679) (lf 954862082686615592))) (node (node (node (lf 352267) (lf 8412634126500250615852) (lf 352267) (lf 352267)) (node (lf 3288703017) (lf 747672311913824264) (lf 3288703017) (lf 3288703017)) (lf 122610245001371) (lf 3326231)) (node (node (lf 99516339626131) (lf 9371864823832450269238) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 8191327228716233981974) (lf 8523341879) (lf 8523341879)) (lf 1859779) (lf 3440987)) (node (node (lf 8117288054694580748428) (lf 8412724221582542372950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564253833) (lf 8781623050071129653290) (lf 14564253833) (lf 14564253833)) (lf 140203907735783) (lf 1117018060974129252)) (node (node (lf 3288670247) (lf 1103489670777962516) (lf 3288670247) (lf 3288670247)) (lf 14430134467) (lf 8121032793) (lf 1035927976698888232))))))
set_option maxRecDepth 524288 in
private def p21910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ca395c2790c520c5231ec63d17f11c8e3208be68e43190c5fd471f8cae01b2003c061000d1c760838bf4843301fc10c469f87921a7a36bc0810dad07ae03081ea8e3301ec646471781a606a238ac18b197d079603d8ca280db016c036407380b601ca02fc05f03c9022e03d808a843701fc10d414d80fa05321b2c06106c9021e03d8086872302041c8436380c20d8a1b4c06106d10d9e030836683d3017c0f441e780be079a08dc05d0235047602e811c8233017408c408980f602221c9c0810725116e2e4845a8e271cac38e46f78e561bda344c7330d111c3e39187128d8b1cbc64c46c38d8a1b0a35dc6c50d751ab636286ac8d1f1b14347470d8e1e1c32380c70f0e011be638786f88ddf1c3c377468d8e1e1a3235ec6bd0e291c1e35e87068dcf1af437347058e0a1c6234cc7050d311ac638b86b08d271c5c34946c78e621b1a34ac7310d2916e639085b88c9b1c7c2dc40178c9a005a332c05f0cc931ce06e805d18e5052e0c4814a990b019c64246078bd2181a618c2ed1861306e2e48c1a8c1717243054c018b923002288c5cb0a210a962e782a483e7019c0f941f780ce07da0fac06703e907e603381f88837173420d412580ca049228ac5cb0a29144e2e5851288431734210441d8b9a107220cc5cd0831107e2e6841e854f173c15342a18b9e0a82302c5c90c0933362f38c3e9827173c6094ccb8c821862664c34f0771052e03e80db02c6052a663c4ff005905fe279856082fb05fc30b817c8c070bcc124445b88b617a4301437980d20de2662c4c90996330e1fe8488998315e431f86388cfb0644157867c8db71af436d46818e5e1a0265fc0d9023132f6015835c997706dc0ef4cb980ce02ca65bc375088131f61928c7c996b11b42764cb381a202ca339c7170ce5318636586528daf0c941c9466584ba31820f1c6cd014b1cc436b407180b60294332872f0ca601c400281e299630a240594caf809e027a63bc0a518ee046a656c0cd1957019c13480b2995301340514ca781a602ca652c0ab051d328e017808a8d43195c3504c7b878a016c63d46dd814a199439786dd07c9328606685b28cdf19bc0524c9f809e027264ec4d517ed326e32b86e099331994052407580b601d20f1c1e303cd1c6e399871b0b711fc617e87f098f3016c0fe803300d901be02d806e98df016c01a806e8d3f13541f3467d80b619f4382869f03ca00440028c6e8cfb016c32d867d18f11b2639186c8992f06e412646d58d7a1b5264ac1b903b5199e16b80a50cce052a5fbc0a507ce2fdc3324c9384da16aa648c0cd0515323e0db81da991b016c05b808700de322e32b866084330b5c10c4c8987e2129423c4c5b80ce316a35ac26905151a8e39986b48cc71a8c3828662990f0334122828a8d370334122869a990b09a40f94c5b84d2316a641c7390dfb1ccc37e466d8cda0292640c6f90e1e1cf2375c7330dd531fe14982da98bf176c25586228e6f032c62f47358e6e1cd462246d387be1322327c0c90c9d07ae0da852103d5195e39186568d671cdc359465f8e62197a34dc04d0139194602780a08c9f010c04e464b8daa0294328866e800f1a6c34f864b0c9e194c36980068cd319a40524007800e01c263ec0a506ca19a4367c7230d9d31ee192836498f301b400181188cd719ac05246798e4619e263bc6790e4619a2335c66b182a0462354c64f0d51001e003836498bf05e462f46758e5e19d263ac271062531ae635869a98e7064408c4c718e5e1a6a341c7310d051b2e39786ca8ccf1a0c39886668d3b09ac189467b8cf61c5c34e4c6f823201b4636c67518d71cbc32946718e6219c2634c1af18cf0a6c01e81c898cb0c4c631c275057d078e34f80a50c9e19b20eec1dd003a078a630c1b503c9317e025809c98bb019c13a8c5b836e07ca62cc06704ea06dc0fa4c5781520c4a62ac5d30c422f965f2860098a709e41894c518c7e15fc31a4c4f8b9a0d3424d84188c0f17342298606989b06fc2e34c4b85b616dc23c4c4982460afa048c0910781311e0a4816a988b174c3114c4385ea040c151c5cf0545310605884ca8c13172422d8608987f17243218602987b17243044c3b981a00b261cc4db07da1c2c376840c986f17743114c3585e2040c2e482a2986717341fa8455093a041420d4c318b9a042c1514c2f87de103238ec71d0b711bb639586ec8df71bec39b8686985b1c0438786b898571cdc37d4c2981a60a2a613c5c90c0530962158c238dd21bce39b86f28d571cac3554c2184e208b260fc491073a0ee260ec4d90e531ca4395870a8a1f172c2874c1b8c7a181260cc1b905d508f60dc823d0459110e19784428c1719143054c1785de0baa60ac7170cf5304e17682a0982313142f784c8981f02bc0164c0d8376171a605c5ab0b6609b4604c3df0165301e0728406980b125c1de4c038b82171421f4c018bce1822196c32b065a171a5ffc49707812ff605381a897f717243054bf98b9217943034bf78e5e1b725fac0fb039a00b25f9c26d0b29110e1ea83a2887b110c2e1843c97e307640e8802c97df127c5f6c2f70c312fae24f861897d306f41164be7892e18625f2c72513071cdc39a49698b8a170c29b853104ee07ca4aec95d12d2112c4c1495d889a113c4ae4be387f20fec0164be1858e0b443fd844d0fed2f7e16382d11001) (q (ReplayFast.packedGroup 6 0x7da647c047191d388617682e6800f03d40a24005800a001a70fc3df0c62132270ec4bf0ef9386e02881148de30fb470d844b0de1386e22583ed085d386624a841a9c2f177c2eb85db1381139606984e49c2b17d427885309c2703441474e1181e21e1221cc5f708720afa6c8c02f1b21383e26b83e699ff032467f4e0d8372077a705c3f7090938262e3832d1c0f13f40164be58ba62f9430f4d91816e36440364e05817a01b2678c31319e20c3a6ebc2f31bad380e27f839b0ab5380624c82f71a9d1dd611282488edf1dd43b7844d0ed91dd6227844b0ee937fe0ba809e9bfb0fbc2054dfb88fe05626fcc4070b8d37de31f86189beb12441de4df3848e0a2a682c0690032008c6828a348e0f17dc16044af80d2019c2f9853683fb12bc383867e80bf07f402f400b8da21b3c60a86690016046a6f8c4f10a2114e62e285c1088114d629c85c10a6937be2e9861e98c30e742ad401585e20c4a002c015000a31826f6c4711bc537ae0778de9833204ea6f3c3a506b937961f6840a9bc701a4031838a951b02bc03480650996378c2644a8980d201941fa844094db01a40328063151a29b42138a8896c70bfc5b14de387fa11026f0c73d0e1a13626efc06700ca17ac15f4ddd8d861cfa6bfc2f71afd376e11c828a9bb3124c30c4c1b8bca306a6ebc1d5054137560338065057d1c7e27885368db31854682824e83cf155c2ac8530800f001c0f343e387c61c7c37046c98d921b622c2c63f0b09374e2c48dd189f214c26e7c3290745373606981a909c205026e5c5f10c692fae1788bea9b93032c0ba809c99ef065c06c8cf69b8f0ffc19bc3370b8d371623f844299fb12441ca8cfc8df7154c2e3416d88f21bec0b64dc38afe37062f686329b7f17dc2e34dbd88ca313a6ddc5d30c01358e279817f1ac6156a6dcc4f10a1d36de279821f0ab936d63078397077911de25484769b670bdc04d824c9b630d141ab802c9b5f118c6ae40a3809e028a635cc6b00d936b6379842c95a72bbc1558ad298a317b46284dab95d60abc5b1446b88d6309a22bc4571abd005e00b87148c9b1934377840a9b53127c1de4c238ae21882336c7050cd91bc6611840c8d5b1ab43784da7805e01b26d2c4a908f1322e5898b3102ca2a820f2c02f00de322c0f247138e261cea6d1c26f037a07d26d0c0d30d69367e1348d9d836e07d21c9c1c10b8d0da603f82550cd9078e1e6832506d2078c1c941ad83fa06b40e44d9b85c6055a6ccc5d90c41365e13382391b2b06e41164a859b2a2a141008b5e9b2b084c0ff821114fd1cd639a8724875701941d54d93990611e21d5c069087902261d580889b23322c0434d8f84e202ca63bc05d18ed363602a802c9b1713ec6c4c5f50b8d361e1e8851906c9361617a82a29b070b8c138830e9b030b8c6104291819a0282146c29101520a326bfc49f0136061a6bec46d09cd35ee6bd8d7d0fda152c4744d7d8a9e15243f34d7b91de1fac2a688e69af3260c30f446f88de182a567c2ad159d35de1f6844908191e161f687849aeb12ac6b9cc5f1ae3136c6b5c70d0e791e162248c5f081a1bb439d47818bd6190c302477d87fa12123b4c0e302ad1d463a887851ad635c432187810aca159c3be8d490ed135c63a88bfb0f0935be20c8d6d8b8a143a6b5c75108e21e126b4c3f7189d359e13883149acb0fdc20c4d6384e608f26b0c5c10a21357e2f48c269abb123c1fb841a9ab7054c1754d598676307a6abc3f7083d355604d83c09aa717dc15e4d5186a6108263cc0d318f1353e32386189a9b191c2764d4b87ea106a6a4c34f19c51d46168875088c3118420c4d478bee048c15e4d4583aa304a6a1c225182d3506279855a9a7f0bc40a982e69a7b12441ce84829a6f124c69b4d3b8bee048c22e843e9a73115421f4d3782a6121269ac4f31a670d4c2874d318c2216aa697c0e302b134b61a783c0821f043c20f4d2b89ee13d40164d29869e307a693c4f30b8d3496227840b06760f02691c3f7090532c61438cb09a43069c05941a5834a02ca68fc105083505be078816e9a3b11842714d1b8af218d268cc6b30d0d345e2de855c9a2b08942ae4d1389e61442688c22505c918be31782e69a1f066c0b64d0d87de11ea685c0cb0165342600d81da9a0f12442444c6186ca31840364d058b9e172c0f04d0389f2156a680c499030d33fe021809e99fb12f41fe848299f7039c0ab4cf98b3a14642ba4cf7855a0462275c46d09cb13ac30784e499eb182c0d4408b81c605cc0ab403b817600ec1d9808a998f055c0ad80eb090514a62808cc68a47148c29485c699e7127430c4cf18be218ca199c3330662171a333c07f04be199a677c2f5054131ae63581e699db18fc2d544b98972138a675c64718f3302c27145858b0a18ca02fc1ad18f231ac02f4ce981b600f2673c20100e933962d4861899c713cc2874ce18af2157a66fc31305e20baa66ec0650165336e017806e99b3133c0d44cd788a20fd46274cd58af602ca07ac0e1024900f601e829b01e933461ef8cd0981309e46044cd389f214da668c6311945333e26b819e802f305400b4cbf981a077a651c2790b293236646830e99330c9c1bc4c8d84f218ca636c5ef0c652fe61a7850e82f705ec04e4bf58c6209e418a47338546077233dc2af0cca19ec639473184f202ca397c06d18da) (ReplayFast.packedGroup 6 0x5d40bb814492f70b347714957895625ea4aac95512ad1f6e16682d10fb53a3e76782cd1d1d398e2fb8e629eef1fe425487fa9eeb12646a7499f82be0612312c6251b32267c25489ac9b53026c6d44961862e0c6459342d985fa0b624abc957095a258202fc25700bd3dce41882cb11853dc617f82fd11ed2a1654282150426080c53d4f6f81ca171a7a8c5d31ea13db60d080b29d9f3b3c4784e67951e1c6455347ef9cce1fba7b5c0651dfb0c4c15c4e9f811e060a4c8c5d5132139ee3ec8e9e839f0bdc1128d5b09e608942ae856107b2073c73d83a29def0b144554e9f9dfa3a7a727c8ef05061fb20e7c4f3044a15842ae82f70136127c77b8e4f1b660e6c127826d0b52073c14780a701a600b40a781828fb30b343ec4f6987b60e2a7b3c15309113d962ec898e9ec702a418a4f61834613b2611c5d30e72308a7afc26b06293d7616388709eb717d42994f5988da353225cc64109713d5e72c875a9eab11b41c64f538bb6320430f4f518bb617744884d938bb612b41f88d930c3d3d3e05584cc9e9b17ac7a5c64508d53d262b6886c9e8f0fbc1f8895e9e8b11344ac4e0789f6381a7a1cee900593206640842c9b5b36b43924d4b88a2352a7a0c2c70ff13cfe16387f49e7b17dc6244f3b87fe362a641c4a91b4a320c61b4f39858e21ca741c2cd1d053cce31f8f329d433a8446c4f37858e21d279ac53f0a9a213a799c57f0b553cc62ed83f1095a364c3114d719ae2188a760c6431d813cbe2f58471187937766ee831e92f312a425589789e5b124c0a98d371e0b3c142444f2b8b8630f2794c4c1072a121a793c4c306e210f2792c02b080d3c8e19983789e4310fc22083db09913c7e05584ca9e3b0ffc5f84f1b85a21fca78cc3ff06da0ce278bc3ff0b8d37f63768dfd08193c5661584789bfb03bc15146ff8dfe1bb46fe4f1385d6359c1734f1186ae144a304c5e90c113c3e321845a9e1b13c42894f0b87de11e20c0c181030a032c050470782461c1a784c5cb09e236226d2c3ef1b491f6616382d10fb13c1e4cd83ef12d53c161eb84ca9e07018c032814291b72f5c5a284d517b5234678188db094a2342781c4ab09522312475c54f0a8e23aa5d6c3f51d292cce7818bad09ae2cca781c4d309a22cba780cb31175613545d94eff859a3bf616182cb100538b61fa8e2c9bc312ac2268de11bdd3bee23384209d4b0b347524ef986a636e277bc5cb17d5117e22f8c009deb0c241734ef386120b92778c47118013bbe2f48c3c9ddb17142994c39889230e2704c5ed1c1135e62ec8573095635e2775c2690b593ba62fa84fd0b8d3b9e02580cd01393b9625684a913093b8e16887e09dc33a6c07182ea9dbf02c418a4edd89ee073c2884edb8be6171a76cc5f51c113b5e24783f700aa014420f4c1d983a36ea76ac31505c93b4e1f6897a8123127c0484ed185962122767c2d10fdd371e2fb8dc69d9b125c2714ecb8956187a764c2cd0f55324e64985b29d8f17d415f4c3f8bd230fa240c4810b8d3b162fb8123087d3b0e2f9837508753b062fa86049d7f0bc46ad4337866a0cda75ecdf10a6a16bc70a8c5a9d7717ac3024eb98896113c4bf4c23984616aa75bc5bf0c313ad61ec80b29d67013404f4eb1996216ca753c50f03c13a167428ea711853a161668e849d4b0b0c48d4e5f9cbe0b34752468f8d1e1b0c0cd82ef182e0b940a382f91a1e0c7c041827d04993abe16588229d5b0b443ee4eab87b216c2754cdb10a1d30e62558c3880930e0c024838a9d4f0b0c4844ea58596214a751c2c30f553a8616189129d3f1fb416288ac9d3b0bbc1724e9b82b20baa74cc2cb0f393a5e13c85b09d2b17bc2e3472989b61ca4300410f89360d6408744e78116139a749c2cb10c93a4616887de9d1f0b2c4344e8d858e247a745c5c90c8a1862744c3ff00593a1e0918e2a9d0b0b1c44f4e83858e228a73ec3091cf9349624f8d249d030d3c6aa4d258e4e1bac6924e7f996216c273ec5f10c7539ee194850e9cf310040164e778be614c273ac34f1b7139ce1a785149ce30af4737c0e702b139b62ec85730c3d39ae2f385309cd30b2c16188009ccf0b2c16188049ccb11c41c14955895212ac4aa447787de11da731c4010b8d398632385aa9cbf1f9416888e09cbb0b443f34e5b85a21e32274c64709d1001e00381429cb30b0c3b2493185fa24c272bc2fd127535ce255844905fa066c6b946ef8dde1cb46dd4e55822e10b2729c0550781394616682c31241393e1ad81d70a2539361a783869c970b344a04e49859a1e22723c2d10fd539162b98d989c8704fc1c0813a9c8322ac16388ee9c7f264c2b2898a9c7b066c0b54a6786a20f02530ca2b14ce135452e4a2994c2134426b8a289c77113c22488ce94c3289c26a8a6087c703041f146678326199a33ec2010cf9102601f84088de3175c3784e0f8182383a71cc3fd1a7533e61e88cf8835b00cc0d64e3784d6329a71ac6470b65086612f82188d3f031434f46d7879a1b5a0f5c26103d51c66017871888c312542304e33892638ca6aac49f1aa91c5602e871488af191422b4dc38c7e370a5f4c26f17d1001629080049c67054c2434e3184e602ca717c47117f538b622884189c57117421e4e2985da0b92713c26903f1102620480f69c4b009c00d81e09be709a40668df282f7032c0bd4e23836e))) (q (ReplayFast.packedGroup 6 0xacc13a81f2800b0f440024cd3884e3f125afc0b700d92d2e0c680c50cdd26ce4d98213041a080c5a549b3936607ec1038b5e93672d540ff8b4c932b126c2104931926226522a2ccd30b2914f642f854510b6219429e886090bf26cc42f88590a86215a42fc53f0a92217a4d9c5470a9a153c4d945459a1e26e42a289b49a1f15042a589be841300cc1044ccf872608b2652c2e3198d30b6239815897870e4c6104ac3831a2b0a104c20900d92d9e14b82da96c7011c7534b33818a333a137cb331e0106f60de826f03e52c664d3896d089e26d257fc3d5065e0de2136c26d194a2fca552c3d307961362536c39d1a0d1fbe13b81f88f1312cc271476f891e38723b3c12302851d8625284da8ebf15fc298475d878a0f923abc02d01f60a8a3a3c2ed054d1d161f6844b0dde10323a0cfa31f211c4e0858467083904460888d848df31c4c31146f587ae0e8a36ec5cf1b151b6e27c85328d4b3aac2bd855a8d07185c20d462f8742120a30fc4010881179614b8d0f05f61a1c35982da8ba301547ca459b985a11e21d4c7ef05960b144574009818e09841e2807d00121b6c1d4839080131a943378009043514860bb81588a3f076c7e38c20881706dc0f941638062036c0b180bd079b0534341806e87630f341928362838308b40e0855a860713cc2ae43018af21572158c48f1c1502be05782b1002e019c03282cd05860afc3b240af983602ba158c2b10eae02bc1638c1b0eb50ac600b8dd4815f02bc00b806700ca0b3416382bf0ead0a5627c8d1481e70f1c33540af802e02bc0338065057e3d5a057c47100ca018c0a080af0eba37b472440af815e132c3b18021003203cc08a8295095629b46f68fd100ca2bfc0338b6700c6050c10082af02e605e458c8aa5016e00bc3974295802e1d640338065057e0b0c3b040f3814e019403181050352050a06fc68d1c79005e6f680df17fa005c2238f0281bf005c06f85c301e606762238d1f0edd03ce3b1801701be113c2fb82c718661d7a06fc017088e019403180df17fa050a06fc0170b863f6c2238d1f1fa101662e181531a6e0bc431740178e8e37b43ad8fe10ece1d1c2f28ded0e821d8c2e880590f12005c205877307da10ac37a86f90dee1bac39e870b1bca188c30f84db09b20ec418083030b360f2c0ce86dc802f1d1c2f287670562119c3b385e51bda1d1c05784230996005c06f806700ca1e243b180630ee603cc17c82b881e735d46f5878481bf1e2405680670eca0c545b140178ece17946f687470f121d6c3b1840b0ee639641f687410ba2016415485f50f060d84290851f0c3e3d4c39c873d0dd61c6c3868d7701be0a5426d80f3002d102e3a385e50ece119c158c0af0846132c6f687890ec6170c034806700ca102c5e18b6715fe1dcc158873d0e1a3eec68f87448ecf1d1c6f68fda8bcb1d1c3b187671fb617942f585e91fb20b0c3ac4fdb8eb61de42fb8e588ecf1d1c3b184230ece1d6c7ed8fe18be239623b3c763095617942f5875d05861d9a3a3c2cd05a21d1a1f9c0d907e610b268fc49d1a3d32260a48c8881bf037c06c840c9fbf119c6ae4fdd87da10aa205c3ed00d2019c032806316ce2bfc5e182b10e721bac205833b07090ac62e886230c3e0ac429087650bea1e0a7edc78909561de27ecc76109561d9a568c2ad05562b423b1c7630e9d3f5e03380651fab170415f4fd38dd637926efc5f5058134461778d108ef70894714476385a20b143bd8ddf0ec53f46211876f0ee611243bd4fcf8c2216a41284fcd8a5a3de27e5c1e103be3f2617982a29ecf124c7b34f2989223ca23bac2ef0ee92dbe2468b6e9f8f0bb41514d65891e3592335c05d0cd5002e02e800a9f8b062c08d4fc3808e30ea7e0c37508ba0e2a2c9c5ed0b2618d2235c64108d53efe08584629c330bcc30c446b8bca11aa231c4631c313ef61368ca69f77066c26d4fb988ba050239ac7351b7530de2548c369f6f047c15f4fb58b8603b27d9c57d0b5d3ec606480a092c325845c2831d16613ebe2fb84409f5b170415e46838d0619527d5c31305753d962e98f649f5314ac2e343fb8bea14da0afc3f707f6057a7d3c3ed1ea5255e772895713353c5e27b85109d5f00b40a782e69c2f17dc78b49919c2e264237fceaf117111de37f84769f4b076c7d1c1b71e793e862be8f9b0b612dbe258877c86970d2c1fc841e969f15dc2ae45b58b6a188a54ec2c510ed2a6617a814f01fe061254aca9516de2a7411a8b52952b2a54118823715312a5654a8233169d21be17f82fd10dd3e7e17e82da9f3b029c056828a9b7f0ff46df4f9781623e5a7cdc26704da15727ccc26704593dae27985111ed601542874f9781560a2a684c0271a113e56194802c8237036408d4f93866a0e8a78ec5cb1b7e172c7318f1c9ecb385c7b24f8585ea3e121d5ca8d07553e460918f3d1aa63d1e13a81f49da7250417d892a97370b44163880496872d0c5d9831b1735258e7a38ed312c53e167c28bf09027201417d88128fe30bfc3f84d419f0235027c7c8cf1f1b0b2c41f4f8b88160fb44bd4e91859a3a427c4cb8516ae08c45ba4f87857e03a42e34f8581fe0a8a7c1c2cd0f853e062b0857d04593dfe07f802c9ed713cc2b08c950a2110ce03380ad1ed510c621984310b8d3df608f813c9ef72f745da861d17b53de613b81f49d9f) (q (ReplayFast.packedGroup 6 0x17242e7811f1cf5404e4c7854d1075404615e8e7aa01f17242e78e5ea01b112c470500b8cae01ba804c1a908da1db26d5cda31b3e093a36cc02b003e1b625a6c2a91cf529fe15f8e7a8db715dc36d401398ee002c009836294e729fc5a6821514e529fe105820d14fd2b465688daaa00f15f42d64d938292364a802cbaf06322cfa6b6c19b188d1d7e2e285c30ebd10361f6844b081911861a98d6d08c1400e1a98e2ca003097c3354fff891a12227fec165033d3fee36783649ff31b545a541e3885211d40f14fa38bda13e47d14ff781fa048422a81409feb00a420181571a0d3fce13580b29fd70d341e04fe985de0b9c11082e485cf00b40aa82e69f1b13cc01482251a2a05fc60b83d902aa0e8a636c22505de1dd4624c24f019a027a525c4bf18d925fe6098fc700a23f42257c44d095d1e1e4bf82cd12fe0a6c0ce85c905961e1c51d845d107d1e1e525878712fe0b2c6248e3f8b9217342e78f72989303bc30985cb0c2a173c0788e3f1892061a71fc5c90f39312612281dc94971e1c0ce85cb0b92292c22e898b189215944c9497f8f0e17242e78e3f12fe233a771c6130c1a11642764a4b94960c74513497f81de17242e7897e9c7f1e1c16880ef0b92173c3f0897f9cf6048c22e813e919308ec3274787919225fc2e5860d0b9216cc71f860d12fe16cc771819d0f0e117452c4787919225fc0ce845d1496169c3c34ee3833a117453148c9859a25fc30685cf05a223242d987ea91930b344bf819d1192117452c8a4b0b4e298a464c5cb0b9e15944644c798962138a624c60d0b6525fe4bf8c488fbb0cf43ee4c498b92173c6248ee3119d31262e48989859a3e324bfc0d301de11743c1c5bb0b92173c73d8c4900ce351c4c48c78833b03bc22384af12fe06743c18c7998f217242e78e7b0352048c067814098f316ec2e485cf0b7e068473d81231a8e3124762844104ea31e23c1c97f0b921d0e2e78fe91fd6397c2278f8c833b25fc22385c90b7e1e0c3a1819d0ef13fae2e485cd0b9e3fac45d4ff181b204724bfc4af034e111c2e485cf12fe39ec4c48d469fdf25c40e3883092ff12bc0d185cf12f625fa7f6c5c90b9e39ea7f5ce3b118d3fa62e485cd0b9e209c4af82cf117512be2578a2b088e184c30685c90b9e13b452e8fe789ae397a7f2c4d714713f862e585cd0b9e259441481c7117d3f6e2b288ee9ec3024c12844d3888e28a451284d309ae296a1dbc3b706b935360cb811a99d7162c299497f8b92173c4bf4c7987b602ca4c4c5bb0b7e1e0c7628c49096e09d4059497f919e17242e6895f01e21eca261c4c30b0925663068c0a91db15ac47e47838b7616fc032806908811dde1b9838a8ee718342d583dd07151db6309876c8e9f3c0c2d544af888e184c2e585c9095e1d3c3b9874d107e20e42278549106e1db441e477381de172c30685c90b9e1dcc467898b0ef203c42a0854b0f66263c4c98c930b5616cc2c08fda8edb1db46754773888e184c2e5860d089e153c2a6897f13121ddc3b8ce3518f235323a7c5c90b9a25644af44af888e1dc425788ed089e1d3c3b885cb0b92173c3b980f11af61f9c3c1853f0fd11dce2e587970a9214fc3cd87830f311d3e309860d1ec2172c3a7884d0ee63cd2476c4af088e1dc407785cb0b92173c3f6875301e21e74476853d1fc216ec30685bf01560dc4605843a9fc317243a9860d19263f827f1c56b10453f863068fdb0b6523b62e484470ee2173c3f680f10f3a1d4c3b9c0ef0c2616f42dd86150b7e0dd4220843b0a623f8c29b44af888e12bc3b947838b7616f41ba85310b7e10ec1ef84410c1a160c7f08cdc895f1dc42a0854d0a9603bc2dd860d0b92173c2df8787192616ac2d984af11da1e0c07887bd1fb60dc41ef843a9fb7184c30a8f6d016603340c344af8c1a16ac2de84af1f82160403c8fda8f0f172c2de85bb0b9216fc3c3853d06ea3f0421d85310a6e01e41ef827701653f6e2de85bb06ea14c42c180b28ee71dcc7ed4fe387be09dc66e8fe31eda061a7f1c0c907153f6e2e485cb0b9e2c6616588e88ee7111c3b8844f0a8e153c3b98fdb00d2111c2a385cb0c1a17242e68375163214f43b68c0a9fb7111c30985cb0c1a17242e6837509c62c623b9c5bf0b76111c21d844100ca184c2e5860d071604b427689a900f2302a3b8c5cb0b7a16ec30685c90b9a16fc7f3877312e21dc42a3854f12da3f6c7f1896e8ee716f42dd860d0b9217342df85410a9a152c4b987731fca25d27f3c5cb0b7a16ec30685c90b9a16fc3a5882b1062152429f882f105a3f961ba8fe38a6210ec1ef858301663f862d980d107153f6e2e585cd06ea25b24acc5cb0b9a25642a688268edb184c3068759834e13b23a1c5cd0b9e1db43a180f10eb13f6627c855c9fa3089411581de9f8b13e42c3855c99e7173417b8cf29f7b3dbc0164fb18442305a7d1c5870a613d5e0ea8df09e070f7c7de4e33873a38ca780c5ed0b0e14ca755c3fd1f252c160c8819516093a9e17882e49cb30fd4724c5f71c17048c2204c818bb6320431146c987da176c62f84ab089232021c8c61704990c8e19183910d920cfa6f5c0431f6130966f283ed1849120624082ea969f13e45a74d1f81c60394242441f893a107a59ac5771a052ca62e182ba862f2ca418b8b34961b0c645d3407d80fe01f45864d0f836e) (ReplayFast.packedGroup 6 0x8bc0b0809b0062004409d8177007a06bc02d8a0f140e4034639405b841600cc2e48e050caa1a540e581c9059a3f8a01eca131416287c05e872e8023082c019812b00e6194c32a8c710ce21a5402d89fb18ce004401e405b8552082c0d7866518ce27e44fa82b3063227f201aca4718d22802018c5cf0b92397c001820b1cf6001411d803300d63b3c0a18065024632c40118a4914b20aa430985bb0c1a16fc0608a2900da0f7c1eb83db0ca6122463884c70c6a0acc5228a6503d62952011c5c9038e1d0a002c0030066184c30685c90b9e0a2400280c100de194c33a80310046082c02d89ef00f600d44f184ed1fcd00d60d1803480f717242e7878d059a1e7201ac5cf0b9239ec15481c70f0e277409381a913be05cc01a405b818200cc037865d0dce195433885cf08ba11b4057805b13c604d409789dd13be036401e405b8c1a165c34f8c0b13e100d663989e0804700c400280c1000600cc037865d0dce195434a86710c2a071412790150c1a08bc2cb820b006a198401189ea809f172c2e78c67053600443f387dd01ed00d60b085c90b9a173c4f4803b13ba319c14d8787002206cc0d880f70fda0fb42eb844b0c9900c600280c1045e0ed40f240238aae16aa002c6150006071412790150b9a173c144822f000a008c018811500a6036c05b81e50e32336c32980351b36016c0b28a2b009e288202dca15009e286a01ac0b700f6016c5268a25006a06340b28a170aae37ec52f8a5b04ca0f4c362404f8b9617242e7804e81b7172c2e485cf13d227cc027c20f0a12216c017c2cd0fcd008e09a8127005e008c018c1610e3227b2011c5cd0b9e045400c8053004500be2dd85c90b9e4042011c6130c1a363c0d489ed09c602dc0f283d7006900165008003051208bc2e485cd0b9e27b438c816102d228940d4829b0f0e082c3f687df08da112c52c4003805e0304002803104721b6400182870b2e013c06d802313d231bc32e86e707ca0f0c1e38d05194d008e30685ab000a00c42e585cf00aa078430985cd04721b641ae83bd00460f6465840db8b9617341d280db00aa0d7206dc06b13d20e9c4f58d1707b20e1c1c6845d169e0de2027c02f000a00c411c86d9000601ac144822f009e1c640b08f550351013e06085cb0b9a01540a5402f800a27b40178030806b295c1d78a4e805f00bc11c822f169e367c5218a5d148e06d412e820504361a845af4031947200144f2802f016e01bc32e86e7045e1c640b081e500060a242cb83b3146600c451a83c719b20f9a018c069000a279401780030c1a165c1bd85ab14763c0c51e83c909a2326a002c00500060a1c034860d0b560f746854005829a00d4122800300d640541448597146a058c0028386804b012c08a4005878e09142e585cd009e001451b82d706ba32bc012816102ea05e47818a1113ee28f406d803108ea06541e642d78b9a173c1d2809b07ca045437089f70cae00c403741638c1a16aa002c04f0b961734002414d848a28e201ac245018228e2001c287000602f405b8a1d190e278a001c0350b961734143822f000628e45278c87047201544f686d90297379c0f24003806a40542e685cf045e000c0a5814d144227a438c816102d2386c4ff414d8b96173c02a81e1036e008c2e682390db20d741d29015045e058c70d81e513ba00c4037865d0dce05320b1c5cb0b9a1b641ae83a5045e058438c89e7029a1b8432b8ce6829b165c1f283c31961052e2e685cf143a28cc4f2871902c205a44fb803b80a60452001c0350b9617341228a33009e000c002c329076d000e01a82451466013c11d8a2f00fe287402d90150c26172c2e685cf0b7e0a1c2cb8a37078a00ec0378003006227dc08a817702c2026c50884890cce32f41ae818914623d6419380050d0a19bc0a6826108ea290470f8a3c800b28d436a86e718f61a7c28b8a3d03ea387c002403b878a194c32e86cb0dce383c1f28a3b074a0dec65e8a3518f628fc28b851d03ea28b201ac287045e165c19d8035201600ec1228a3900de195c32e86e10296198451b414b848a01bc3298681147208ec51790150b9a173c14385970daa1b9c34f8a3d07ae058c3ae83a51aaa02641f483e5022a37ec26783cb13ee2844520814b1c3e0b5c518475d8eba28fa0b1c47308fe058c508475d8746110c0158321146a2d3c0fa83c706ca14745164163831217342e7806f02c6194c32c89f70d021a4c025811502c22ccc0a68a3b01ba04ac504403b845e0a1c80580350676405430986150b9a173c2cb83c1007627b44f282390db201bc32e86e70d3e27c468b83df0cc227ac1d1847308fe27840c1818902c6386c4ee4661874e1d7201dd015045e00d401d8661147100ee01a85cd0b9e01bc38c865502c205a432f8e1b00762802805c035143a289464389e30cc300ec8058660a0330b343f44005947e290451a8a2d04c608140024cbd8b96173400e8cbc80e3098c1028070a01b305432c80729fdf3f342d54fe187ba16aa64dc0c107ce326c03741c78b9217342e781c71fc2112422688c29fc3071c2e485cf201a3f820e3c5cb0b923fbc7f0844b1356071c4294fef8b9617242e68449089a3fba53fc5bb0b92173c53f50158512008430682870b5640542c080b289a7405c2698e5ea02f17242e78a591452397a80ac287004e07d47f685bb057e)))) (q (q (ReplayFast.packedGroup 6 0x61238cc5110a791c160728e888db31b747a1436d86da17dc1fa85cd06aa0df47fb8f3d189a00b2365c76919851b16065809f8096027a350c40508062fc234fc45d196d1a662bc85ef0c7e18d234bcf7112551a164ab89b08d03080c53941fb94e608040fd8a768ce700ac11682731c0519be1ce8ce08ccf14041d94665804e006c0ef4661844a0bbc127465b8c8e2f9a28dc10d0a35195e2bb82948ca715f466a464b9ac230f2312c2f3054d184e2788f108c1b15dc2d5860f0781161608382a486ef048c22c8f3d03de07c42dd858507fe0ddc22045bb9a8e304c18945858a5a15d60288047028114b601680fb1f9514866098c568a3b315c66e451b83a61d1a284c1a709d5135603382771d69134e1eb80b2846f08dc54f8a9704622a6a257c59d0b422e82214c99912f2268a20fc5c305790fa6033823a87c7173c70c43db869a26521e6c5c11a650f261158db119c50f0e2a68836876f006c07f8180876b08942b043b3873a15821d5c02d17c60d1c20f43a78c1e0ee21bfc49d012e0d641df43638b820aea192c0af002e0eaa16fc0e30a41003e061800e846f08dc5b8823516a908de11b823316a10b5e2ca83d90ac10a6e2fa82bc84c732ec7e481e084c3099c6ed425f837a316c127425d8d32196a12dcc4d03e908ee0db814c80270c947fd400f84b619a2005c3c70316109c005800f0025002e0c584270015086e1358c28841f03ac104c5270a5e171a102c5251f5107ae31985c10ab505ce0c781728017002c1b141e5822e04fa000c20504c600020e5c0bf0411071e33f86d506cd06d6214836683670f741bc41b1832e058a0cfc6e70cfd067603385c7065a03a45f18406832b0c941b24173879232720b4c0631965058e03f825f0cd105361968d8c8297065c3254131836e3f2a07bc0c70b4e0f9a038c7050ae9000628d800100e1003627c8d88800300040068c6a81bb03a46c440db85be0bdc61040c185ee023c0c340bd8be218fc1848d1a80f718842e9862480db20cc17e880680b7248c17d893c807b0bfc17e88f4806b21bc43c82fb10f900c67b88ed2804717dc21f4011893e0ee2001c5bb006a3fb400182bf00ca32c401e8772800700f40088003006a272c7f690150c1a0a24143802303de3fbc02d402393ae184c2de86150c1a17342e78dab1b46367c01889cd02821e0c0118cdd09c60f7c2ae405b806a0e2c01ec035000600444e58fed0b76183409a812f138a0afc4e3806719621e1c7f089d3085227641ef8162806b17242e78e7b007a00442e485cf00da01ec096803513ea016c513407b80da00f42dd813f057e0af4031860d0b5632c42df82890b0202f41ec90091ef236a465e406d80da00f403180110b7618341448139026227d45118a07057e0af40608a1d07021e1c2d58a2b0852052a036c0630c1a16ac1ee8cb0807b018c00886130b7617242e785bf026604a409b8f59144e39ec15f80c1143a008c2208371196100462e485cf169a066403d80110276000c008807b138e27547f6806d007a019c80a85bb0c2a18341448287057a036c07b8dab03ea037401583c308ba0de207bc1ef1fdd036e2dd807b000600447f682bd138e275401e8067202a0a244e983c701ba00f430a8dab00ce183406d85aa81bb062c06285cd0b9e08ec0128177139e05844e4807f01ba31cc335867904c21a444ed819f181213544ec401180da04dc2e485cf1cf600f4060806d00f6019c2dd828900220af206dc581196100460cc86130c1a3d641bf83810b560044604814d201e03dc06d414d8b92173c5308e5e8297302406d40f789aa28045068a5308521e1a06dc20d0b96173c5028a51053614243f340118b92173c51c8e5f09aa0042060c04700e501ee036803d000604c47f682b306322742036c60d0332184c276806d007a019c03d80db0b92173c03b80731cf6048c06040db8c1a066430984ed0512256480b407b807a16ec2e485cf051240440cc807a818317242e78e5f00463f9205ec06718120e0c762806e80f7183430984ed00ce17242e785ab1812134a037c3dd00dd01ce2e585cf036e0782037cfcd0a5a00ac1bc405b80b6397a01ec1990006184c1448a7f00ca00f47ac85c90b9e397c4ea84d512b22762036c003033217242e789d7006a3f9c4ea403d94fe06642e485cf025204c401a803d1406397c26b8a00807b066453f8289026200d403281170b7617242e78e7b1cbe0aec65882f90f0e16ec2e485cd0b9e01b401e8e9080db16ec2e485cf1c7e00f6364803d1d1d016e2e485cd0b9e0674257804f88923dca01ac6130c1a13b2008cc091479001603f90008007173c2e69015000a0044018823b000617241448287045e39ec105804f025e3374091803502c205d40d180231492280c50c81af18ce33a43398696806b0f0c10580330c2618340d484cf09c60f6c02d8caf074a01cc1f186550d2a00d202dc06b0709013e2e785c91cf61734018806b0c2616ec30a85bf057a0afc655804f1b9a16141898e9b073e120a027c0670b7605d466f803d92b21612018c1790049004600886131eb10046002823b000600cc03590150b9217342e78289045e165c1058e5f0022009403d813b00ca32c41e180730caa197433886950dce00d406083e5074a32bc0cd89f5009e2882008c5cf0b9239ec15480030416001411d803300d6) (q (ReplayFast.packedGroup 6 0x287c34a86150c2e0bcc17b836d0046288c3f187df07de28640a4843d05e60bdc2738617188e1a2c34386ed185630bc2078d0d08f2113c1d6838f094622cc1df8d3b0802009250fc12308ba287c09f4a2386da048c2fb803b08020f3c12d4a1985e60bdc72d436d93f60db471644e7887a0bdc17982cd143a28642738e5a943317ec72f844f1d21139e21e82f30bf6139c34ac19b1cbd139e01182f3059a286416884e702921f8a273c4e7087a008c17b80ef05de048c0ad8a1f0d29288617e84b0943f06a40678fb88d2b117458541c98d2a0722273c5fb09cd287630b80ef1a95286e2fb863694330bcc17787da942f12a42584a1587b20e8a21fc7030e021aec39e843e94230ae4507c31304d63a5a4ddc37513f51dbe3b7850e9347236462387a692df0bf40a48c470d0e260c359843e9273087c2af48b7824604fc3b3804502291f7630b86110eb11e8e2c58d028edf34ac0eb85148e0f3b74754459b82920fbc2cd8b66896305243ee443d85de185c22c84b9087a12c403380ad06261c1a258c6110c2e116427184ed096e10f42588d208d97107c13a89ec8963048c25846ad84ea3cf22dacec90f4510f622c843c896317dc6318d52816f02dc6d3443f8b6a3e7a192cf711385090617d8b66838b0714592859f168107162d3859d1655008e308845b0045037e2b288b6804710fc30a802302460712011c0230d5a12f425880df05e6184422e83251d61008e120802305e61b2a120c61505de0bdc21f86ad0ede17dc1fe8a6d073a33ec0ab8df5004e008412080930abe30247bc82c091cf0b3472e48b59d2623ba3becb1910b51dbe27c8dbe8df70b3475646ad8d5a185c21f82f705de1df467d8d528d971b2c2b288b7059a2542365c94f059a22d2356c43f05ee0bbc30b877d19f6037c303c5f718c9037e1fe86170c2a184406f443f88ba10f630882f31abe39ea121c3fd097e38742f78cfb087d037e25f8a4b087a037a00bc017151107162fb83fd1b7e13c412d40238c2e008c801861108b6008c2b381c50c0e0bcc30b86110486111c47788c1089e31e446f46078046159c16682431d25154e30885b2848718441218d12887b154c241441198ae06a214ec2cb102107160e282cd0879071617782f7004610f430388310f3a20446898ce301e20a4c0e2833b08221ab414e4607859610f6011856705e618442798607087a23ba303c0230ace184427982f31c8e10f62888243848616ca06fc3fd1d29008e22e802280b7184422d403d807a016a011c61105e615ac2b3802311ce0b3422d89b88047008c25e861705e612c425f83251962037c6618f0f087a17dc73d443d87fa18442d686150df50c9600b8a8c81bf008c25e84bf09620c942b3856b05ee0bcc1778611028e055c0108eb10f7224e447389bb12de26a419480f101be1ae2011c3a507fa185c17b82ef0efa120c67d843d1806008c1ea89a309cf0bcc73d432587fa0bdc1778325097e1dbc2f78cfb1a710c96308861705de11546ae832516de12c4273432985fa31fa192c56b07fa185c17b82f305de185430884191aba1b2c1948d5d064a181c5088a0f1ca1284e28080fc942323a416388a7141f03f42808dbe941b055c2444a0b87e212b421549a59ea2178c495410992ae269207ec0fd021200b2504c11f1db102e60c480b88d3f125468e43cf8be61a7a0dac3cf0369002e062800a940f176c7654a0587323fd23c4c48d0f111076233841c8ee7018c3b9474385661d0a501c63f1a35280613481f493ff011c65d49fd89f23c024fdc4551cb1186e30d8f64932317ec4c845918c8216424fcc48f1a451b160bc86c4898717bc26149f780c63f0a4fac2f11d5d26462e9899083fb125c65a411b83fa046a4f9c55b0ac20f7471849f19d063a82065c0cb1bfd27be0288c3a817302e47fe466b83ee07d415482530cd527b62e182be93d716041b98ebc93d3125c66449e78c8e3b324f2c27503f1278e24e810513c3119c6a849df83ea367c78b49dd9f5a143a4edc38d19320e2a4ecc6431c5d275e1f58e55083d1076084835508392756695850e93a707bc0e149d1868610624e7cdad0c0127362f88ef5061239c24e5c3f71dae32fa0b5c0f102d5272672082c3059a249a220c5f30881271e3ab81070545063e0c7818d0e6913061ce860f0ac2157c2e28627090507ae05984c10b1a271c30781ea938f121c2418cc70b86171473e863b1b06158a4e2c5871a05268e2e485e91d56171a139c5610ab609cc2ca474f8e9e16ca4ccc49b083126566848e1a92f30a4c14e425b857a0afc13a825a92b305245b3493d85961f5247ac1230aea3e9243ec3fd1a7921e615182a1020e32ea437c4491ae9201e1d985c514d91a061b185328bdb0bf462f454583ba325c0f044398a5215820fdc68103f5005613c86310bda00541ef8bf50626054c26685f71baa09e431885ed002a0c4c0a98e1f07be1334178843919a2191c7718618887309e431885ed002a0c4c0a98e1f17ea0f7c26682f1030e0b8c0a784f90aee158440383c100a63e540f785f70c6209e41ef84390a89201e2fb8f931b8a11647054015802a060a2f6c4930932387a2dcc4ef0bbe16e22c8c5ed0976164431947dd988a1e3639c87878d461bf462547838472011c6cb8fc719291dce0678d8e8ebb323431b474384ea0c3a397c051009a) (ReplayFast.packedGroup 6 0x2f6c06784d28237032429282a900120e040238073036e018c6398fcb02363fc421380eb1635046e0758aac81c3032429281f1017200241c0837d008e01cc0db806316762f1455b80cf1f960d141a780e10ac20f6420c83a281d736c40758d8881c317d408b85571b6236245de82bd01d60f146048b15160a2f24212847509a2046a06bc3c704750326004825881730e04004807d83320792004c1b7008e04cc1b6800900fa03947a3900480fb002407180d700520474070818b06da0aa41c0837d036e011c03181190cf21a4403e8bc5162a135c59980b902c22a8c32780c9013e1c741a781e080fb035c0c580c501c6011c0db83c701ca368c03e866a8013018c0db804700e600240a6423b86ce06542138bd280130db40238063036e174408e80e1031604cc1c0837d0bea0ad42738da303ea3de41298db1005a32ec0f08321045e3a740818769200a08ec004831b062d00265e58b79177a002458a423b88122e32070c36d023a0c640238073036e018c0708aed1e8e0ad40a680e581ca03ec78481e081c3011c039806301c20adc11d436d823a0e041be81b7037a316c0f98c5d0252094c13b850b160e2bec57a8aed06da2b7c56b83cb018a1684030818d00fe2fda285c50b171a0c6c5d3450b862e0c6c204cb9700162e7218bcbaf00162ed208ec133023a316c62e8316823b0e040998b4506fa2cec0948acd084e2cfc1e3804700e606dc031811d14023d1c18b411d8552145c2fa83670da2305408e80d7029909662858139836e011c13140f38b4a2ee40798319169103ce647829913fe368409680cf02662e8c5838139157e3f1c12c82ad032e2f7406c8cf717d219dc5c0867100fe10245dd834f06fa19445ec8bcb155202ec07945a593fe06dc62e8f470a173854278837d0a1d139e6cf8129053513761058e04894f13cc3d18272882b1054603447b8c82138a23cc3b507b2345206ac1a701a9117e4ae89af132611244ba41918a02088c2ae4189831206440c581971611062622f818903262b2222fcac3158110f6177822504991066033802d03ea07cc2028f08840b0f647bc8dcf080a08120f3c1bd1b4617d40f3440f880a03b21dfc8e3095a231a1d7c4ff14250eb61d6879d0a7e1e621d6c5410a9a1ef21b6cb0109ae2bea042cf7b154e236c44987b7010a252a194c4d111b5011603180451f7905f607c817c8647225c2b2889885bb3c4c18842db8b8e0a8c072814c853b01fc12a866884831fec401844f0fe905be32384970b660ef4066807a82d71dbc76e8db080f70ef464f83b880b7016c4a7856f112d016e2b6856b1105010617b82f31d321e9a012c6170c2211b43b8402388ce0f6a00cc4671ad1005e02d82f7004a005c74c8018802f10f4012802300b6006417982ef0c2e184402089371336052475285f7002e25ac78380f100f61adc35c86ed0d1a1c04207816f1a1a0cec1d78083071e0efc4a4407b829231fc19482f9063226c431b8c4709463c543434041804a008c02d80191da201040a4829d0031010600c807b01e2066c012802300b60bbc30b861102d61a2c34386ab0dda30ac35982c304820be47688f0b1b4a128c02088f71436392a020c04112f1090663f893507de3434207838f06760eb41dc892c82db23b4490407b887a016c17986170832005c73d401980b6006401282f30c22008c21e82f705de22c43d388e1033623640a482410c2e05b447788d905b61e1c35f8739063e09f42d885710af201ec47842db85f20bf434c88f082db22c43d388d9029223840cd82db0e1213741f088b919ae230c1f7816d0aca020c69688e885b722c43d388d9029223840cd86890dfa268c78580ef1a96230a120c2f3087a128c30880250046236447084a911e217bc319857905e610f42518611004a008c46c88e1095223c42f7863705f20bdc3d3819b04821afc727831e84830bcc17788b105ee1e9c0a486a30dfa0b6c16e85b7042e11ec1c78ce102fe11e200cc025087a008c17986110be6016c00c88e111b2090425184a911e2161c319424185e6009402d82ef003222c41b68023087a0bdc191824108bd11e67ed88e8848323640a488e10336184412088c31e16166c38186fd115a1b0c3848375063e1374743827d0b4a387c2d888ee88bf0c8c45888d9029223840cd82411186166c4568123083e0f3a120c75b0c2e352c22f80ef115a268c68c8240864722c42f9861105f20bf447885870c69006602d832305e6006473d41158aca272200cc3f5087a0bdc17986170c2a3ba400c8114864710f402d82f31cbe0a741798023004a0db402d8479059621240a48d6d0d161a1c35586ed185625e47b9804187de3c2c686840f094e0eb4285804106450a76177802500b60a7223cc36d01e2287420cc02500b60bcc7b9436d86da184475d861105e60bdc012836d1d32106222fc6170c2a0fd4774811488333aec3d3436d85e60bdc012836d08be1e9a1b6c2f7004a016c7514025859a009200bc451002e0db2193c45d024622dc0138401079e3e4208ac3f51a9611544fd80fd064e1062012c43d05e60bdc012801980320084031806517fa04ec0a184550229009617982ef0fb6286421e802305e617ec2738617058e009445288a30336311c34586ed08f23a1466b9003113a15ac4534479889e30ba012c2d1143210f417982f70bf6))) (q (ReplayFast.packedGroup 6 0x3d1c0228117000a2772073c6770d8e0cfa070c27f0506226205dc0bb018a2a4a06ec073058e0b1441f40738fee0b444884009800a011c0044045800a011c0228129001204a40db804700c6388c08f89d51f95011600281b701ba01145008e231e8e3cbc070813300e6338c29e40e1808a388c0db8f47000a011c4ee8fca80e72b34576831b15bd01160028047008a04cc0044045800a03841c181b7008e0384039852f0a4e0dbc022813e81c30014023813700110376002804701ba04dc00481b714023de42d740dd800a06dc023806307063f342d78d9f006e36e41b7852c81b3056c07640138026131206bc319063a2b62064c6410b25031e2e380b9880a02e2061c3cf07fe39e205cc40300590296052892105a21ff2052c2c7010b0b1442d4081924e0bec49f405d80ba0b1416887aa80bb1e3c163879c806f011c0f084f116c500d619a86dc80170dbc107802c801336e40984005836e00140048e231e5e3de450085af1b46002a009c4cd0c8218d2005c3030a790026004806300f203742fa804706fa002c05c82bc801f112c2278836801717d40db8e150a6232ec0f084fb05e6271a004c37d008e01cc0db806303e625a413b800b0ba2381c7048e6b0011002e0238081197606dc070400986fa06dc0f982770102004c0de8c5d008e32ec74e81e101ba0e0403189690882316c28b8005001600240168321001d002606e80fb001203b2007cc5b18ba06dc02381e1037a32ec74e81f304ee16bc05880dd00f200141c0837d00c600b41a18341006e040c04f81570722039c50684cb006a0714007805d172a2e4458781e31711017618d80d6806f316c62e81b703e609dc2d78253016206f406e800507020df400480e70996122c01a81c5001e00dc558859f157500de04280d9063600da01ac45f16862f3458b84750851002e023822f0b5e0df41c0806312d2110412980b10a2e038401683210686002a009c047026604c2005c05d0016004c22f84cf09d6039c266815708e6058401a80a5158e2c840618b22814b03141f386e10dc61b3c34983651666062c56d403580ba031c07b86e10dbe1b9437186cf014a1aa43498365050a00d459680c903162cca01ac0350079038602381e105e6018c014875681932b8c36b8ae481030df40db806303e609dc2868db1019214c203fc92700e30b14432405d878e0f2c1e28bbe8027004c5a38b3d16622c9c59c8acb079602040ca80c700c2052a009c0eb0796004c57b8ae915e602040ca80611ff1004e1e580c500ba062c0098b8b16ee01c41b4401383160174062807f170a2ea45ba8013053901fe02e807f01c22dea03fc18b00ba031403f816302e62d2c36786e7032a0f9c5e884cf099503ae0628bb716062dfc5e38bd5031a017403f83c718f9002e0e285a70b3a002c5cf40c981ba03ac07d80c881d700247da400b8b4e1674570800b171d03760db804700c604a406e81bd03e609dc181813081cf13ac7ff84cc81bb3f2c08f8db081af0c7459740b98b121cc2004c1b700c6011c05c81e10a1a002403980c901d6033e0fa8f791b6d03261c08e23180239ea061c427126102e67e48009836e018c4ff8c8f008e0d14004838100f21ad409f89c7188606a430886170aa60bb40ad84e3096a1e2420c847f094d022643282810fa9021656e8b9317122e646698427023500de5738b83174a2ec45b98bab0316030c1e8807f084e31da01ac54b0a9a0c92007caf115aa2b745738afd00c2361c03f818d07a21b3c0074009836e011c0318036800b0014004803515f500de0738db104c500d60968b3f1a1e0c645d74009801204e401a8277081606dc7bc85250a2e14ac06780d706fa002400280b9078e011c0398063068a0d3c0428db11cc61064075819d15562be456f8ac5032a031c366865f006e2a4411f8dea806f00dc0b38088810b00d413b840b036e3de429280cf01ae0df400280b9008e01cc0318db101ba36c41a28f790a4a145c13b83c700c22be456f8ad71cc610640758081032a031c12a8ac50d9e19a4582819307be13343188aec806b002402381b70192033c06b837d0702002400281b7008e018c0de81f318ba388c4b480a90162300408e86110c2e164c73d8fc718860bcc4ff80f3013a01ec2868db11cee02140968adf15ae2bb454882330069021620d85af027e13b40738cc50912021422f8be1095e0ca4342411d870230041518e7a81c302047fc819481af002406b80e1037a3f6471140e1801206dc02380c98192368c07040d7808e018c0db8f9500e608141a78138819f00246cf8783169e09a470940b995ea04b46878b0d16750016004838106fa06dc0318117017206f462d81f318ba388c4b482770882033c5e08ab717962e345bc8ba701b20f2c0638197055a0012067c5af0a2e017408e83c701ae06c421383670d9e06d45578ab3019e2ad20dacff11a9a2ee45c385a11802264c164883c83632af467b8bb481af0f1c33f86790daa035c2138366823b2ae45eb8baf17b2109c6a6811b87a2071a05cc00907020df40238073036e018c15480b915722f5c5e084271fe23f2c33f834f0daa0ec45e78f9503ce081418140b9801206dc02380b91b463de4070c3031f95035e02e8b9d16fa2ed4067c0c7036102e605c838100c6145c0f880e1078e046c33f86d501ae06d41b38427168a) (q (ReplayFast.packedGroup 6 0x137c0f881ef0b22211c2cec4ad1441164624b8c4308da2814213861103fa138c0d384b30165137e43383ed089617d415d82bf09be045c4238c81094618ba064c591019213420aec0e302b9137e2fa84de8b33217c2cc80490a9a15242fd8851107a167441782cd1af6185608580230ad620822cec0490a9a15242fd819b059a35ec2ce8867187221bc07782fd1f8e203a2cec5fb059a35ec1f6844d13fa07bc2ce83090b4b25fc714459d8bf60b346bd85cf0bea01242a68549101e16942c982f31f92007c27d8dfd01de00843458d6d108d1666024854d0a9216643cd40498bf6012429e429b834e0ec2024c049053612de09183cf06ea171474383fb096e07c405980791f81135625685d713061bcc6f7851914150406080802c853716dc42f829b009203242c8854f09a2125c2b3881c89a311b432084d0836b12340da44b1891a13b214dc54f1072166426a85ff0a9e2174258882b108617d42fd82cd1af60a6c26f8c310b1307c418944b18a9e210c25685890bf6112c1668d7b05360be479884b10ad2051c4058d430fa10a6e42184ad07e20a6c08b8e6f1902388417e880a89bf12b41f882bb057e0be408b8c8089ab01242a7885d0bf6123430a882b08960b346bd85cf0c6e07c40f784d506260bb421384031b1513560f7861510560fb414d811f09aa304c7e3805109be077a26ac117091a11b44058cfb05fa32045d584a30b3a142424384d5176d18de1f6844b0a9e21742fa82bb1f6e0afc17c81171902128c3178c1309be15a43e8462f99f60c4c24282791dd9185623685cd07ee36bc6b28ee90c0f0d0c07e442f86be045c21745a79e9e14222cfc3091a7d137e2e781d3039a137a024c0490b33310c2cc429d89563e9a024c59f0b6e153c3cb804910be0a742cc44df81720f1a14ecc131f8e014407782ed0b9e17fc2a7819b186203ec41583c707d637f434586c10e1638f426f81470b4e0a7471045998bf60b346bd40c386660fea024c59f0b6e153c42f84f90c0e21742cc883906ea0fec0f7837508ba048c02480c28c0f217c2fd8fa306de0b346bd85930b49174609186071a8d168e2558d708b33168c2cc8de08b6f0b4442c45a593fa16865f48fc48b3f26a42a7884c8b270bcc7e4858b856e0a822c4c7b90a9e1e5a2b1c2cd11c9152e1e88eda8a5f0e841da452d8a36350c0a782808a57054c1788f128a530c1461b84a902921e32285c647092e13b2273c3a10ab5135e24b83e289a716242c580b287ab16246e983d51a0513463ac80b2899f042c15243ab815206a2064c30d0191043e08783aa895f04940a0448b85ee026c4cf425385ee094a23ac249049e117e066828e818f056469786650e8d008601080c68017008400540b9804202e2061c02101850ebe01083ae888300844f742db80420b6a07ec02101f905ae010816a804b0084012443980422822219c02113e510a60108706884f00844e3441980421d3a204c02108710f2601083c886ef00841bb440580421a821f3c02109a50f4601087048797008470343c780421b621e2c0210ca50536010814c877f00842e843b180421cc21d5c02107550e460108ff286db00847f44369804234aa1b3c0210ed90d96010875686a700844fa434780423db219fc0211f290ca60108f84864b008478e4321804236c218dc0211c6d0c5e0108cb085cf008468541a580420692170c02118110b260108c0a856f008438e42b580422fc2059c021016500b6010802c855b00845f141678b9e059a14ec2f9063d0a060e28d1484cf13bc326419d804218fc2bc819d1cfe098e2bc839d0cde31840e085c104e2280a0cec021016202ac0ce42598b9e0bd430c42538136093a11dc2f3054108d62bc8cec8433009c792420f9f46110c4e24205804213cc1ce85610456081405c835b19c50816010839d09e615841158a6d03e6307c170835b06920b9a0f9c02114da055469e839d05c610e42af8c09011a37d20f5c3df1989079669e8e330b8a07920f3c2f11bb10796248839d0766329424341e3804202e4317802c838f171c0e2c0210a5106d625a847a8317146c0c541b1892218620cec39f03d506562c38dc08317008475f8d37044202e2043c347133100e601c8235035e021c3318218821b00840868f7e815f00840328287051202cc1cb8da8815b034c133828e814f07bc7ad4069891a353a033c48f1aad019617b809b04a1018e17f886e8043008416382d10e920084168806700ca0ae44f682f900c6378c233846d0ec602bc0c584331f8e03bc3a6874b0f0a1d52031c06900ca11747d740219bda018c010877880c711746f14021884606546f680ad014e019c032806300421d4c16281fb150a1d941308f9d05723f5c62182f303aa1dfc2b5876b0766062c74d8312832b01a403180af08da0e2a0c9c64707c506361578b5a831717c46ea417398c2171469e416785da196a0b1c22b05d5052e6d182ba82730d4c2328c270c1e35ba09bc4f7036e144208ec49f0781046e4ab82cd11a20efc46940f7891a125420340eb99c63f42022c50f1f95002623e83d71f2500160758045022e00140db80091c46368c7a38f791f5a3e441c18aff0ac500de2b2803681e7052479840378ad62542004c047001206dc002803701f603ac031802d06de0e0a076c2c70f8903ae09b8009836e002471180471f96) (ReplayFast.packedGroup 6 0x76c09b8efd0467045c748821b8bf63a3c72f829d12f507a6671802e8357135408f836880eb00bc27881e91b720d146f885f500ea0ad407d8fc7023e0c4c15e4075805e13c40f48db90bea37c40a289eb086a01d41a3821b085206aa10dc0f91ef907a62fa858303e214ca0d5c02f1b720d5c6f88c95169d05161be80050e3d01d601785f50b9613c403a8429086a37c4051c11f057e00147b7814080eb00bc21a8ef91be236e41ab89eb09e217d46a485970a06028c0ed8c95132a06ac09b80a70e3e160c1be80b3016a17d428b82a90576051410d8a850aa21c4438786bd18e21a9c32e81e900ea29e45348a7b04aa08cc1424435805e10d46dc835709e217d42e5844706f61c7c0f783210042047c7b785fb057a390c08dc2f903323a3c2fd85d31cbe046c6b845259c9a01341ddcaff07751476759824c8a0f07d400283ab027513ee28784d58b82132615f82bd026e3d1a258c4ab1f7510e67c881371e7910ce05581a887af00141c443ad88ce35743038d64856312ac1f68c810f0a35c407781171bd102f657f843280930b34465403b9aba0ac42478d1f02ad00be02483ad017a0b442ff803b087201241eb846d10ae0d9c01284b10c8e0eb401782a1054630c43a080ef105613ec20686e909aa210c2468618887300ec02483d708da142c28343d78a4a0b4401d843907ae12c401d83ad005e304c6188fc718861d0441580ef0f2e13ec0cd8c38887300ec2588f350a7e00ec2a683ad005e304c6188fc718861d0441680ef0a3a30e421c43ad899201242bc8049075a1324012857d1c6a0c4c2984525899215e402443ad8992012401d83ad0af212c226fc3170b650eb6168803b075a13242b8880b10ae0bf46cc873d0e1a0bf401d83d70bfe00bc62187971f76285c25185271c72210a1d6c5d3099215c401d853f0a9a203417e86210e7a1c3429f803b0a9a0bf479a85fb0bfe00bc62183ad1f76285c25185251c722112264c0491cc2012467680490b5e34c401d84b1005e14c415182a105f203bc085874109be13ec1eb8785099114c601d802f05420a8c6a38d9f057204a4095838d071632641b585931f2d00be29885630a8e00ba298c53f0a9a4062293c52507ae12ac27d45259e6a12ac21c45218056007c0ef451d8bf6066c1d645078a7e15342b5881e899325b42a3882a896312c426443d787ae213227dc8390a8e261a26fc53f0a9a3cd425884390f0a20b2264c85d0a8e26da258c53f0a9a218a21cc5fb0a7e404a1ebc547134d07060e0855e87870fdc24783b1941a038c24443739f5a14c21aac0ab0991015e2bb85aa807717d4024803b0b9a015c08584671f920a9461882a30cca185c799862f083610840a683e9014e137c15d89ed0b061472037c06f070d044e2e683f70b8d015e024803b022615dc02b413d83361e5202bc5f50b5e015c23383550b5e17342fa84df0a660c6c0b485c509fa13ec1c6841d087203f409e43558bea07c413585330b3218ba089c049007626ec08985810b06119c2e680b300f20e2c1c6806f06e60d54594843886e701bc6ef4113809200ec1d885f50b5e015e6e881ef03e20dbc1b9852701fa0c5c6568169022607741aa8056876317d429985c50582107408f83ca822717341568d888077012421a83b10076044c2bf86770ce216b2089c1130b021492089c11306e616b426f4113896207c433b403b8762012421a852103e200ec2bf83c28077012429081f10762044c1598f33086a17d418984b101560dcc1eb8e610a62131c16485c51e5a183c0d4848902aa0f2c03b8387007604ea089c52103e20ec4024843518a2044c1e1c5810961044e024843518a2044c2fa85fb1cc20f0c28345218762012421a84df0a4215fc29245218762148402484df086a16bc1358f330961148602484df076210d462885210a4b160c258c4cb099a02cc323846d034e12c2290c5f50d010ec602484350bea370c2c8853903e207bc33885ad0b02149433483b10b9e01e462b8521070e0bb416d43b18bea164429c81f1009210d433885ad0b020ec4334c2bd016601e43344679800a0e1a33bc5f50a6634c427e84fb084d16b60f785f50a6213ec2d6467183de0dbc03785ac8cd3047c2e7838707160fa409582a48b23012421a86691b86044c2fa85fb0b22141e72f8e8f12f6239c74884ab09f215dc298835f0a0e3092335cfd30e7108261b78407041119a61e185918c8e16442c085aa87870f0c331854d1e8a2592331c827089a20a232fc9551bdd0f0e75c844b089e0f0a2c8c6470a1216442d544358bea0dd409184b71d0e0f3c1fe84350ebe1b4a329c30d0165194618380b28c6f0dd427c8e768227174c2eb898d0a9a2102080c11302010d6624d83f9055a03f41ac84208c5f13f42e284fb01fa106a30ac4911bea120c04680b8886b171421a85308b5b34c4213410d821a3612285c6470833279c20c850a8b33183c2d645918b0602ca29cc0490bea1b6a26fc58106e614d2087c105021d01262fd853d009212dc02482d586ea17dc091845d079e3a1c29c83fd0a62387c6a3404990be17ec02485490a9a20f42cc82cd1af60b5430a882e85ab15242a685cf08da17d416a880f18263f1c077810701f60f2c26f83e9000a0e3226fc5f5057e0fec08b835f0de10b562a4854d18861e6c16a856b1042125c064886705fa))))) (q (q (q (ReplayFast.packedGroup 6 0x5fa12ece0d0b2106b612e81ac8b5b0b5c2ae45998b222fcc16b84ff181d16460e2855c8b1718b42fc44f5847e0baa220c051181a171c22084f503bd160e2c181ff04022a0a2c1ca7d04222d72155c583055e0aac5744583959e2d822c0c12b057d15fe39b8a948ac71eec49d89210b3626722a8c3cb1b11153e08580228a97042c7e4448d891a332a0d0c3ed1a4903060d080c08a8f360c31c453b86a614ec016454388da39d41a789e917fe2bfc327838489a3134445d844d117d14fe0e68624832712340c940ad80ca02b4129453b829e0b7229ccd55067e36a227ec56910e513ee2e784fa882b175c4d240a789fa029a195c32b0829137601984dc805f13d401743778be60dda1e3c5cf078d14c624d8fea8a3f06e428f45278b9a272a1dbc2f5076d148e1a08bfe8a3b314c29d451985da0c4a185c30b016511ee163847a82030fe408045178c220922148c2450521141e0ec861288f7141c23d89028a0f113c226890089a3113c22588c68993119c20d846713a203f223fcc2f081a25f2114c229016511ee225890a86bb0e2c1c6836f06b911862c58fc6884f07440f4440f801617ec052800b0a7e1534207433d867a1932208c10b1fbd103e16387fe87bb147412443c3878635721eac0fd1a950d2634182a285b7123450642b38796152a14dc3cb0a65083e0288fc680c30a8c30b89e0805f0d24287400b801601842f8802f041e13cc6898ce303a20d14216828484ab0c0c0bf821b8b1a0e8a08dcda30235083e00580610be200bc78489c51a26338c1ea8035080a0d3c1d1407781260ef2005c25500ee00bc1ee806104360a6c16d84f10a1e3b742f885cb138a3e8c4fe83bf00160acc7b78e75081e083a1eec25500ee0b6c14d81db036e27f4030429b84aa01dc16d802f00aa36e210dc21b04aa01da074c0e90579086e01785cb09e2362410d829b0851086e03082db082200bc2e585f11a12086a1a3c04d00a2061a194c347030d0b6e12a846100ef0b3403b429d89a212ec23d429b81d2107a12ac23500c1086e1f482ba817b0da4288407791d601da03ac51101f60da2030c0bd00ea00bc10d81d903a201842368c4303d200a407d811f084e3f1c26486110c2e3ed40ad84e308fe358a05ec02f00ea37c40ec81d103d217d473a8df103a2172c27881d90042143c1ea8f6f05b6373c7e38d62814704d4271407585a201d405e846100c211b401784f10bea172c12a80a3085109566dc834500aa39d427885f50b96076c09b80a707ba1c7c15d8f6b0a460a6c1d1847d09d5075e09489ec817b0b3403bc7e90a861faa00fc02b003d01860178d35005e02f403081d900ee07440f48ce3068a0ca40e8811f01f63f1c12a4061805e338c1a780bd053a01dc030802e8357075c0d5850e87770eec1c344f7805207a200fc029003e07a208dc1f504d2092205ec02f0a2a00bc03b8357035614440174077805e3be403a802f00ee046c20884f10bea02f40a28510823725742a7800f801e198a05ec02f08220d142fa80bd1a26046c142cfb70569046e01784f10bea02f429985cb0e3e148c03b8b2905f217f41428e90817b00bc0f780bd1eae17d401784f10b9610441ab8345005a3dbc6c48021023e01dc2fd8e430236107a05ec5f5005e10441ab834503de118405e81da88c337c401744119b7200ba03bc4f10bea0dd438f81ef082201dc19044118cf2144a1eec4f10bea04dc05383dd0e3d02f615a81d11886109c08f80fb05da0af4208813a80eb00bc05e816b0052164c03a802f1cc202f40b580290a0e01dc0d9846d07060cec08f8e350c8e324c4ef84610bf617fc7478e9105720be427b4507805e01d405e816b0bea37c4278802f0b9611b405144fb85ea3dd205ec02f00ea344c05e8ce3068a07440128426817b00bc03a8647192638d414580d100ae13cc6898bf9053a11b405e40578c8e015a27bcc230dd63e2a21aca0f057509961e2855c80ef172c2798e6280eb00bc03a826500ed02f64ed838b015602f2216cda31ef21572132cc43043607640e881ab0a1e0d141908365023e03ec1768254843714442c281aa83d30c841b4850e80ef01dc01789e300ea00bc0f48060832f15ec6e7406199c60cec10d89910bf63a3c7488e5f12f60fb42558de5184a1ba4375806113061bcc3848c5f140e10b426c84db04ca2a9428c8cf9032e03143a8866c853b17dc2e584f319c6398c21485c706ae3dac64a8eab07b21572119c1f51ef23baa03bc02f1a6a01d403b81e90437086c14e844d0869086e227844b1302151c41b41e980ea10e4017407780ea00bc0f4821b087213dc03b850d08f202ac0d48f97132a16bc7218571046501de28784f5035601dc0eb83871f2e06cc2d744f780ea00bc0f4821b087202c418984f70a1e141c0b5811f09f5141e7cb857b0b5d13de27b81f506c5086e01780750a2a14441ab81aa83d3086c01781e902d6047c00d8d4900ea10e40d585111f1a13ee0178edd04aa03bc06782b905f217ec7478e911cbe1e144bd42559c86141c1d58efc843700bc0f4816b023e01d427d41e9805e01d421c899103d20d5c0d5851103b6325409b83030ae2095410d8e90886b259c2a38828853b256c2a388268437086c08b82b905f2194403c82858bf63a3c72f82b112f509560178075087207a41ab81ab0a223254181857d0ae2) (q (ReplayFast.packedGroup 6 0x1f4a075c19508fa271205dcbe90be22f0c66785c707260b042c786ab0ab233ec6e5860f091101c6621805980b217bc03882ed0b9e03ac2b183fd097e3f1c05d833308c103ae02c85ef00e20bb42e781e505d603ac1fe8155091a110460941e580b217bc03885cf18263f1c02881b907a2349c706405980e20bb42e7858d03ca0a840a9849300b20bac60c872f004202e42ac8f6683cb0f242c6807105da173c10782251a860b940aa81e509c6074c20244e38d421d1a107c0710b1a0f242718665041e101603882ed0b9e3f440e282e50ac2164424085870b150f2627180710b1a0bb42e7840509e6171c2ef848d01f60f222efc2e50c5a0c0a2c6c563020612322bac0fb020e00b20d9caff0365158e03882ed01d61af424644f7871604cc27541b38366157a262c433098903ae03880eb0919138e609807081d70bb4770810701f608ac60980eb06423832246cfc700e10c3e17680c705d50c0649b892f089224ca0c0c72f03010a462c7858d016501fe026829080e3310c03f863f00e217bc18786990af209ac2d8416d8f2e15ac3c8407f860205b403f433d858a24920b6c16d067a0c040ea85650ac50cf6180833d0c410c065ef82d106010cf66eb816c860305b46eb82c70aca1ff20b6c16d00fe13dc0b6c16d17bd07f643a856f11f505b6168856901d901c603884f90b0e15740de89fc8103388c150407183fa0bcc2e785df01021234038819d1bae1a0c2ba816d09c60a5c05282c510c220fc41886cd067a208a038c30103fa375c0388921010b15944934071810a159403843018d0207f217dc39d092229b424385c50c4e3182040c5df03fa02041808dd705f61a0e0fe83010d03375c05285e38aca2f7a180c1fd05e618fc2bc830083ab075473940818d06178c2ef86810102158a341c5e30b9e07f417987230d020b1c341856b0aca23ea341c91f0ace23e2340c1fd0af20bcc32083018b620a1c18785c1060208e415045e39bae07f22efc54b03f9158e42d82c51241138e27189110bbe2492271c5e10bc6263a1f3c1491091098e57f838283fb07f4271826307ce07f4271805b04c60b44052851f858e15ac3f944e387ce059434083e783fa1b1c69486391a52138a12ac51f0fa615bc41041fd84aa07f436142558d4e0f9c12a80fb020e173c34184271ac10f9e085825483fb0f9c12a81070ac638340ef81bb060209541f3864108da10ec24b81fc8ac7095432082a10c2e158c2368f59014604cc35d45638542185c12a83e70c8211b421d81fd83fa04cc2b146b385a23cfa1f3c2551a26074427986b301f60efc671425585460a94308825507ce1b0435346cf8ada21da360c6650af20974023812502760eac61485b08d4f1a040b2457590220b1447b43e78d8e0f9a2a3c8770ade23f21f3cd490c720b441f344e397be15a42b38f5c87cf18e428f8bde84ab0a8c1528255004a10ec33286170c2211b433b84e300f604941f385750b1e097227bc5690d8112d6353886484ab0a8c1528d6304aa12d4202839f0a8e163c35c42558a860a941518d630c2207640e884f704a91b360078853107e112441846c78c7e15e427983031f42365478b822c8d8718fc2bc85b11f2e1314660826b19e11b0654e87d48d4f15a43ea425d8cca09722a3c547060518e635388830ace226228fc5690ace1f221e0c5b10d36365c1e080550b21095612a86f50a3e155c31c434b86961482343c12b054519fe33f86868d7b089477045b9829a0e2217dc2fb0103159404042fb933a262c17d84a5135502064df8993127e25d44dc892701020fb42dc40818f7e24fc040892712b226822b1c6bb09c50bee17d85628d773da44ed46b98cee02ca35bce5713790c3e1878a028d6b262c4b88d7713550bee49d82fb12410a76236829c8d6715842ad858f1b29086e2c8821b0ac116e614b86bb0b710cf627783ed06791aae1168c210aaa02c4009863a8d5315742af84ff0745151e30b86110a8e1212353c56f0ad22542350cc6d0096198234ac32d1bf11a4e1fa845502160d2232ec31d16890ce605c833889d3071432e802c8147028c2744691805a0e8420444e7838a139c016468d800a0502342c5f10d0707141ef85c70056301a1efc1c5005a0cdc2ad85610b1e08b2139c3df04e514ce26985328973116425c46818d061a14340468b8aca19fc2b6844f110d090e25f85ef0486183c3ae4687935215a444646858aca1a0e79c85691d191a062b68f368c5715b443a41e583ca18ac0d846378aee18da32ac4a30ae205ca1b5c02b06d507260e486548cff15b42b2888e8cef11b43ee467385e610ea338c4f90f4636542b0418d8666303c79140d781ae0c740c6466d95920abc58e466986820e6c00846638c4200dc4dc432f86de0cba32ec6730a6d184e05480ab0b290dae27f861286730e8419c432f865e0dac139464f98920922326c4690836183c613432397fe10ea0b2c165064518862b38565129d184e7c0855a8ac7158c4b84607845a16b216dc3a105b517fe3bb80b28a6f0e6c2b044459e0a12121ebc36f065a0f5c29b443b887615a42b3856510fd10ee21d88950ade253221dc56b0ada22020b2c5690ada26e2084c9570d0a04242528996821b33bc0e6810c81771114095843a807329bc5438a8b14d62a0453a8a710176059401c45fd898e2f6a2fcc515067e) (ReplayFast.packedGroup 6 0x132206fc2cd01bd01966d4839b01360bdc032810d0483151404bc49f012e394a0f5c49f012e299a0b4c21f1b650546139855a80cf0e74679837f13f2192417d84c10c4e054411184e680b305a403385c500b105a624f82f102d23adc033416982a60bea05ac39b068213fc78c400f801e0b3c2684067873a3d9a02cc49f073a3184719815303d500062fd8503061a019c2a4854d0fb201642078bdf173602d400040678bf6019c5cd80130fb104961ce83c280cf0b1c0b485030fb20a4412081250ada152c03341258bf604941688f770fe21cd2148c2ed072109062f1830d0fb2125c2e780251a9d06260a48da482d30c3428181690fb2304c7e3897f020e0fe433381de82d3178c1868a050bf605a43ec82f30a96100c35980dd0e8a03bc29f82a703a60d920b4c2c70ada019a092c2d10481031e62a86550e6902d62bb8d31169e0a44185400189f215dc2fd85af1f36398402c8c610c6e131c5a781bd0a6a2cd41cb830f1f3230a4648828b06221fc401380c702d2183429880b5024a06241bd847b176e2d845438bb307a60002185c5af1b2e0a82148c2f30ef6091c76f83171f65024e17782250cc2024c172830b052210561cb855e880b0bbc11287750cc20b940d3cedf034d100e1ce849119fa0ef404980b3078a24e2123c2251da907ce3238497073a100c1de8093048e0f142d8419d8af2067463085c50b8207cc50143df87be211a201c491073a06c42de8c6100ee0f121fcc39d076a34442e281f287bf14a440743c9873a05ba1ddc2c71e350e467e3897f1dc10c3e4bf830e87131d14415437586ea344c16882a105e601c21bac2cd1a2639741a9830d0ad6133c15280ef0bf6004c005837505a2209440a8745102d0dd61a9830d182617ec00985d086a715ac37d40d59376035214ec641053a02a42f882910c66372c25d86528463351c3568230869717341fb8ee907590c36168851e861309c413242c188da17fa118c2310b750ac62e68bac84b7108c20a423789fe14da043c3f9010d08c6235801282730f3409c421b8bb60ac2104c3750411056e27884d4818f031c0ad41fd893e122a0fdc2ef08c1079605884a6837f1bec37f41b58b3e3cb20d3c0cd0721037e2b580de830f0ed423c83a281ff03fc31240d58b9a0fd42fb812304b502ee03c80d480e302ec038411b8676061a070c0e10235065e2798561032e0c0a02fc5f105de017a024c5d70baa01220cac2d1001d0636748844b12f5061e2fd8e9112f63a3c3778de48297171412d413b87ea11542fb81231e41044e08981fc826f0d5c1a28352822715a42b3887081d7069c1e240e19b4607b423a40c38c32061c0d18648817b07bc4e98c75165102ee2b5856d0f9101c63e8856f1039019e16887c480bf0c240a58ef28027310c03885f100260bb41848ef518263f1c4e68ef3057605540db810700c2368a009c235002501162eb89ce802701c400980450246351c1e783750b8a3a1c3188e76808b004c038804500ce017c7e481cd03a603ec030405f8026168402f408981c20222033c0710be201140338fc9021603ec00980bb017a173c1048678817b173c1f440bb80e23f2407d81d3039a17c42e783cb018615d2033c071008a004c2f885cf00be02ec08580fb020e019c65d40bb80be004c0388045000a161c2f882a30c22372c3198743028204ec27084c480cf13c4033850e80bf27f40094045802601c4152858501f6011402f81ef00c302e41e3405f80e20a841798611054a03ec2c285cf00be0f2c1e381c30171017e07580ba808b173c0388585054a042c07d82a105e61a12009c07100261a4c3a08f3d1b4617c42e7812304b63e440158593037e1c6415282a10c2e04dc25c804500be0a343658f27197201e43b38737046e059433f868b089e221202fc28d16b22e745be820704620652022c45d002701c42f885cf008a004c62c81b7000a367415e8f790162047c6e5814d1e46184434383888027011403885f10b9e0a943b480bd0226004c5028f2900be3c8c0308cb880270a8417980130875044e0388045017a0a940098da30be204ac15e8f470cce19cc15040bd85421844152810b0be2173c05e87430c6a3de410c8c4c817b173c15e825b04323d1a009c04500e217c42e780bd18b207446ce81d9057a3de4058811f0c760ad41b480130806171a05ec2a500eb161403a405f83da15d2022c0710be2173c7db82bf008a041c0958129017a14f402f8113039a06342dc411380e217c415f8127025204ac083810b051a14840f28a85180e06d4366811280bf14f403885f1057e04a4095810b05760c3415482a103f6185c179828d053a1b345ac8b9d16d22a3c05f805e817b01c42f88045020e3edc2e78dd7017a07441ef41138cba2e7205ec045020e01c42f88fb70179018603c838a808b01c42f882bb1f6e055c1528fc9008a01841868d95100e10ea030c0711f920a94022852100c217c47db840703ca011c0268055077610ea022c071054a17c47db85cf03a207640228369004101162e780710be23edc152806100ce0a940ec81d106d20112033c50d0d2901860388fc9054a17c403081130a4e143403340618546185c15280610377015477d406180e20a940308fcb037617c47e482a30c2e0d2c15d830d1b2a3edc011821a841f184415141e58b9e32fa0cac7d10aca))) (q (ReplayFast.packedGroup 6 0x3567978e8f008a02b40eb81e30f4e035409d8d471e7a195c131413b9cbe233c1128d110d1e0be439f8c5e81ab01147978e5f015a3a3c09d88b10f4e078c0eb80d51186057c11c88d882bf0bf42548189029210fa06ac0451e5e397c0568e8f01aa04ee45882fd0f4e066c46780c50bb612ac43787391ae2230c37e856b088e322445c812511b102b60eb823502763cbc74781e303ae01140568657044a350c688814702a60be47688f3113123cf47c88c59021f00ac2808253030d02b60eb80ad020b048c6a38c57062609d47ea8308815b3cbc7478e5f03ae01144c485db059620440fe829305fa1ce43518c7f05b2051c10b8b4f10c213bc38d83ed07e220c405688488183127c04d82f7020a030405781851c4a057c1e28191021d04ee79781d703c6397c09d80451e5e3a6474786571a22094479e82639f22316400e8027058e31b2128cd1105f208944c48c5f048b1a3c39f413b808a3cbc74c8e8f03c6397c0eb813b0ad606fc122898908060b2c40888311092066c07884a912dd0916165881110620bf4708413b9e5e075c0f18e8f1cbe15ac0df8245080604ea122c0451e5e3a644c482cb0956176c40881fd03360bf439c8d710dfa111c6448125109108e620182ce83c73cbc02281e31e9107f62f6881083c73cbc022856d1279075e0228f2f1fb63cbc02285651d2506ce6aa8da906760e3c23b419f833e04ac61e41b1889220ca0d0c785063230e20cfc39105790656333843a831f3cf422d861110f106362f58c3d1d76184443c8581054505b6254884082a305d4126411b8c36188a008c397002102ae055839700f504663358a06822f011407040fd91c238ec46140e18a060592056c48f0159037e1c9864e818b23c447088cf0bda22c2056c3f7088901b647888cf1e622362022c06d008a17ec28180ad010f004c6a38f3d04ea146443c406d815a310c0438045018a01b42b2856d0bf6004c16887d70f961f4c3c5816707921f1c2ce87cc819315441e580bc80db01b462185fb0026011400581950c021cb4386856d05a21f5c3e587cf09621e2a062c0ad0a9e021a056c045059a15b416887c2810f011428182d100e101b62fd801306f5012611b823f0a4501160228fc901f60bcc1508051038a07340438593009217ec00985cf08da017c03680998326169c132406d808a3f2407d82f3054201440e285fb0026164c197804908da073403683bf070501b6236815109ed017e2fa83d68093011417982a100da09147e4810b039a03bc2fd80130016164c043804906ca12441cc83bc8093011417982a100da08e47e480fb00a217ec00985cf00be16440248ce50c91021e07d80510b9e0acc3a0406d808a0bcc2c985fb00263f2407d810b18860a840e6805101de173c0058503038a385c0ca805f0c1e19241e18991085a180439386eb010e0a442638195061a0c3c1bf8ba116da1cd40ff806c810f02e40f183a109ce3c7c1708d110761017e0228fc901f60bcc1508051038a164c2e78e17021603bc2fd801300160f8c02481b106c901260228fc9021603ec17982a100a207142c985cf1c2e06542fd8013188607340058503094201844c886010e5a1c342b582d102da206c41284b1102d01160248045096e011416a8048808b017c2fd808700923ccc747897b0016397c22684ab17ca1cd42b882f9008a026474840458016175c30087250de617d41f68fdd008a0d7c08b837281330d2c23385fc810f021c02fc97b0bae012400585fb08da0d4c24b809901923a3c02f818d0c021c94379800b08da298c2eb85f509f20d442e38bb513ae18742518bdd0a12134a02fc34d04e60e340f7805e810f002c4bd85d70bf6397c22686010e4a1bcc02483530616126c2338c4f0c5e0fac1ac81ef13da10bc1fd40498092021c00b84590e8202b41b3865b06e902b606280878092021c323846d08320d4a043c049001611b406f8497010e063414e811b04c60ee202fc99903ae1082024c00b0bf6012402f8c331cbe0d4c748809b089e03840568e8f1b7634941f5809b02c208bc22e8e671c920df46aa40e1809203163a0801701c23cf2061c0f9065102b6261863f09bd017e024835319ae017a033c00513d9017e00b83270e820eac219871705ce0942024c05f0b2e17ec72f897b089a002c02486010e5a1c3439286f313061c9c37582a906a60e9407e8e911aee0fb411a8e8f140e12ac5528c1d0e520fcc02280c5031e067c08c405f8bf6002c281835303660bdc24f809b034217340828d7f015a3894061805f00ce07f20d9c00b009217ec72f897b089a0d4c300872d0e1a1c9c37582a701fb0d4c043c467069a008c04380fd044606cc1c143c3806a2cd2132c64705e60a847e480fb020e07147d08265016608e4352435185f231542b88fd9052a087c189409981320d445ff439198b20afa1bfc30f12a90d961b2837b8ba6175c168884086cb065430087270e4a1bac4c1830d061e197c2b88e02861f30bc20682d110690c3623f82d11065067e0cf83e48343003c2fd897b1cbe3a442eb81a10c010c2e0ca85fb001625ec72f8e910bae0fb430087270e5a1bac38682a70136349217dc5f50a3a0aea167c56b037d030624e810501810b1e177822507f23a6a156c313083d0a9e0078565059a233446f87a5118237940cd833b0ec2307c46b4273855a) (q (ReplayFast.packedGroup 6 0x191c07d81070542304c30b80a30c2e368c08285908017216c00580c880e3002403882d1137a262c4b881a1135501c641c884d10ba068441540498012003c01780bb015a00a40098fc7054a0a8c3088617009201c416886650f7626f44c5893b0ade253c1e483c1133a15c46c940719072217442d880b1056002c17e844b0e6a12b403880c7108502b6014800f005e004c61884cf02160a8c7e48611009202b42318a0f1651012600480bb00920b44067c7bb137a262c35b89ab04fe317c027c19b1bb9012641c884d0f2e217442d880b10ae12ac0cd844d05fa01b2014c00f005e004c004853d009e3f24077810b019200a4168800f05e60a842c980490cc500a60098028809f00bc004804f05a20592064c83910ba0e2442d40bb8fa20b4444b402985a200a2027c7d10ad22162017c00f0bd606347e482f3033e0a82014c9ab136a26f435a898b137235e4374400f801e11b401780091e9a013c01485f51b7237c42788edd06ae0514214811f01ca0502014c029001e00bc3238e351cc20a2416480ea8053003c7a680c9001e3d34004804f005e0d3c014404f91ce1df2014c1ab0a29003e00782d5001e02ec0178edd1f21003e05d80d50f02397c01780e11a6a05ac007804f023e056c2878511005217d47998145057a037c7474029817603543c08d35001e013c070802f02d6047c0ad850f0676379437489830052006c76e8e5f018217c474784ab02360be406782b881c325ec7c740c9819202c2027ce911ee5003e72f800f009e3e3a06ac0bb1e5e02c406a8ce281bf0be410d40d59e5e0d3c064c567037d02c605888b4818b0eac09781f51df90306016811f1f6e3d1c15e40bb8012239c79780090ef9006600c83ad07ee007460680de81571b2c156406981d2171a017c0091e5e01a447380ab005e117447a8d1280d33cbc05d80090efa01a4060834f1cea172c2fb812308ba052c47a851281773cbc00480690efa00be06085cb1cea0d3c7398bf9005e34242e285c106d227dc29240b1859a391a055c2d11f050266248839d1419022633a8714810f15542ab8d4080db17646b84069927a21b2033c57100af13cc6304037895613646b58e6c80133cbc03680130a06021c004823106ee1d02004c06d010e00dc0048fc90b260bcc15085f50b9e362c196833308da0e140948066801300dc043806d00d2015c28185210b9e17d427c85c718860a34004829f020e042c43c8e0d180e0ecc65480bb0a65002628185210cca173c2fa84f90b8e3f1c15186110ce20224004869f080e0e7c35c81f119d502261ce8023080d01a6797806d006e004c2e78c13054a161407d80c90aa20f2c0168331066a0bec022cbe90ac100de03680871e5e011404480690b26004c0248099006d01a6044806d010e3cbc2e7804501560a7c08385031c1a199429080e100d2196c2048a1504b902b60db80ac815701b415186111f8e02240438f2f0026011405580c5016215f42d8869d06c63e6a058c0131f8e0a8c0558617047a3eac2e081050ab902ae28181b7015a0592051cf59024e2842044c06d054a03ec15082f30c2e304c62180871e5e004c022850301aa170c084810f01120b6c506839f0aea089c35c40898c2e0574058802b044e022405181050c2207042d88f970745028e30b86110156133405140898a7a022414689b316221e741f388108163185c3088c21045a0ae40588127099a35f2087cf2f00da021c0848585054a03ec0e282a105e6185c3088c13002616442b081c315fe0cfc1ec802d0672133408782790572049c6be410f8c0e03ae07584ea821301b42c282a501f607141508617010e3cbc0098da3085a16440f682d7020b03ac7ac40d5854a03ec15086170c22161426785cf038e035415f8127025613b206ac1c51b4610b42b0821903da0e7c35c40ad8c8e08ca053cf9b0b31021e03685cf014e3f2417982a103a6073404383d10b26362c3a0408780da029c04380ad0786164a056c06d014e3f240778f2f0026011408280ad021603542a09013135a06844b9410580da029c17982a1039a3f240778f2f0026011462185930216041407ec4ff01f9041606a856b09fe10b40828a0512a625144a181a1129104162638109020a1ebc4a98947128625240af892c820b08dc6cb8b6d03fe2e82053cf2f00da004c281810f014e351c79e874110f20bb42c440a79e5e01b46218045021e029c00981171f8e03bc08241178ada1e84448889b111622246b9887a814f310c00985031862042c1518617022e06ec05341178a0615b43d088911136222c43d82fd0336186c2558d71088e0f6c02d410f9e5e01b40098c130ba23cbc0368045099e0a940778013020b15b4448889b1116068444440d590a621a441881a1107d021e0368f2f0a060354091808705e6164c15083ff079e1d02053c5f50262029c15d40d59e5e01b40098045018a3f24077810b0aca035207ec52f0d7903564e189af12ea06844c940c59e5e045a053c1df062609e4053406d9e5e01b40eb82cf08da142a060c56f037d02b64348541138101b60eb82351e5e02b40f181d7008a0354060806d1a8e3cf432b82251a863e4462c8153021d01b66a18d11028e054c17c806c8183030408281d68183011479780ad01aa078c0eb8503018a1ce4375856b1172026c06088cf118603f46f2833b0239) (ReplayFast.packedGroup 6 0x18418882ef04e2001c12680cb1e250286177824880970184188803904e209ac0198583003a001c13c8f6303b6035454a809d014205ec701853a808b01b4025804503b615fc06a404585de01140f08248808b09340bc86c507561914022400780da1824003404b80a2012c12580de803b00e4013801d04f209c42c840a5973e0c745a3403980c20c52019c0a5006630044f24033814a038401c81bd00c2032406882991c5200a45ab896100662a1c09982a481a3032405280e1007206f40688f8901aa145c5fd40d18072018401480db01a1037e54a80d481b7032405280e1007206f47538e9d01aa00741728a950c22027461380a90bce07e206ac7c305861f12068c0a5180207da064c0a51802388a052c1bd014a102c71182771fb102960308039037a39ec06a8e2900523bfc67780a500ba03445438033190a09a401382a105e637cc61480c9191500ce0198b75035e2e147c481c90395034673d8061007206f406a8e29005203447c4860301da1f52068c26901a208ec1454039837a018406f8e7b01aa38a406d8c5b190a09a4052802704160a841798df3051630a406480d10071029673d806101ca344c05240e599de2d5c000803081bf038406dc0db01bd038671382690bce333422f8c27051a184412f40df81be03841068207173903860028b5304262d6206fca8304262a3a06dc211041608545ce8c5b16b103561888c5d1825018631e806081a7002448182c51051033e00482c510d501fe2ea807e819333bc6098156818f0bd46ad40c582a6350a060c09b1532146c29c81cd0456094a05ec2c30fbd02ee1f5848912c502be6a4819719c5025e7128ce5012e0a02056c2f1029e2a6427a80fe8133026443040ab8c262fcc1ee40a382aa1a4204cc0090679021e00480a480ff17842ec892a806b00d4288407d9bea30141aa407581de01f2038c10b0c9a170c00782a280df00243ec406d801239ea034c7e105861fda033c81105fa21a2032c00900c3004c73d405f851202ca01ac035012e3524706403580be018401a405f80c2383402f80510c221cca030cce30372018409b8d97010e16ba030c1b919c60c846c080db00c215ec032860f0b6601fc18d817c80cb338c1908055076e076a030c5ab0c1e03e40c0405f837208b46cb900680af015c102806d1241015e030806f12360194493805f033a24ac1ce806d1242015c0bf808700ce009c034809880db1b3c030c065124e017c0ce892b0f5601bc48d839d166a24941fc84030d2e24440cd84ab00da21bc22381251211017e0b08065124e3524030805e80df019449381f300bf017c43b40659a920192034c3f707fa242448884491ab20462032c565124101863d580611b5201941cd85a9032201a41298097021a0782034c2251b2e02ba030c49f04b239ea02fc56d1a92248201fc3ed0bb212ac2248a0702323d4c39c873b0e7a1bac37b870d1aee10ac26d803f0e2a0d8407340458b962f9a01ac97f03b900be151831118320782014c7f11025009676a826b1c51008632284d6803f034c147400f8c22309a004c01f0012003c01084f1064a1442010c009001e173c00f8f3b1a8e3cf42c98879031e0bb40098588803f002421c80090bee003c2e78f910e823cf4091802b189a304c2c9818f002602aa004c01f0bea0094278800f0b9e00246f88db900aa07440108ec100263c240a6832b1f0e01a47e38588804b003c00f80091d82004c2e7802901de041c07d810b07960f1c038802508da0a8432d805f06ba03dc0998f588053003c00f80091d82004c2fa85cf1f8e0a941518fc90cca00a41f4800500de34c2014c6110bea10d2004c00f0012002e60d80128013002c004801f0bea003c2e78f09005e15d419683331e1a00a438f402f89e2074460980bc805300142fa84f10b9e07bc28380211e123dbc080832b04120e1a005c01f0bea003c15186110c0a004c0078009054a07447e3801f09e217d42e78db9068a0c84142858900d1002600f800f0146003c03a80fb003e041c1e58c4300120bcc2c9800b06de03f417d400b801e01d408580ef005e01c407d8107003e00242c9802b00c20bcc15081f1000a002c2d385fe8017042c077846d00e100260078075021603bc00f8009051a00bc005803500523b1a01ac00f01f6007c08383cb03de21e42ba82ed006a011203ac00f003e01d4051cef1002501d60078fc9054a19946218fc7003e17d4017807501460aec18982790536013402a83228147003c621802f00ea0a8c152801f03e2001433b82c080eb00247e480bb1f8e01d42b485b680eb033c42d402f9de2007e0078c43003d00a60948a84803f00a400f800f005e01260ec80fb084d00be00f800f00ea00a200fc00f1e5e00a46eb82a3003e00bc012863905a20952017cdd70a85007e0078f2f0026007c01782a51f8e04fc0a083ab000a3bf200fc00f00523cbc00982a503a23f1c062801f0b8200bc721850e805f003c01482a503a2076408f81e8803f003c01482a503b2074400f80c08053003c004802f002600a405680491f92164c077807100160b440c982f300261eec4c5899d01fa26f435b80f312750126056800f005e004c004804901de002c1688009001e00bc00980ad009203bc01480710c8e02ec2e780a3053e15bc5f3894e814700bc056800f002600a402480ef00e2)))) (q (q (ReplayFast.packedGroup 6 0x2c2b3804b1de2159448e8905050615cc0608f4b122e15a401f8873121a02d400d810d1c8a013c3d440c18ae6012c48285e9121a00fc48b802109f901662b380370016002447f847100b201be1a7850f0b8230f202cc565124500de165800900de22b4778847100c222a439088af115615942b988a702721824237889f11420164224803707c200fa05cc60f17f5012e234804b0216170c1a44097812e002c60d808c812f002442582c51229000e178849f1d0236cc1298003012d02b6178815309e600d417540ab81de3f22053c4930b9e054c063851b015a088405c80d11ece371c0da405f8586016201ec1c5076900ae0478095013603140a782250eea00f401581c5014d015e24f80c0800301bc0048c43000100ee02c800b10a900661fa80191c5a183c389845b00d900ae015803a80330fd420e8c3319ae0d0c00c8495091e105c01d805f00ae00b47218433182203247fb405f824200b202bc3f508a23b0c02b8019091e0d0c66b8c031c56033422183710562087c2ca855a80af335c1a18019091e00ec20b83f5083a11440168121027e006424a860f186610cc1d5805f0b6500ee28080d480330d0c619845119ae002400b85cd1a9602ac6fb83af07aa088c0c880cd0afa339400c824d00ae33fc1c58437007502ae6a585cd002e18641a183f5083a30cc2288cd700120ebc1ea8223032202ac066862906da090a055c3431866335c00b85cd044606442b080cd073e00642f980aa81ab088c06640d19f6200b2067cf6307b903362ae8a150ac1032e3ce819b10a503261be83810c3d01f67a8825b132d01ee0de8e27049101d6038807d0fd501c6004880100e2219403d885108e218f44338609107a018c4178111186210441ef879a80c70bfc031878500ea1b2205fc0090b6901860048060816f0bdc06440a580120eea051c00901b9028600483a8813b002477f408d801227c2042c31901ad01f60048e6880f711bc432807180122f7a035c6f90e7214147e9405d8ca2344202cce5f13b2237c2b288dd19c60d3c2b388b280af0bbc123405580aa00243fd82c30fc9015600482c505962292024c0b1053201244324053801223cc1628808809711a40384049858a004a023c87b05fa226a017c047005e0e741d34047805e190c025834107f200bc321863f0c8e012402983fd073a341c0aa802d0456011a029c0591e3e012c04e8df5072a132a025c05500a61d1c0364049873a011c0b9822b0c2a0f12023c491073a201c333866f0ac2157c05185c5078a120c046807c805f0e746fa849107f200bc0f3807b005e124430c80cd0aa500be0178df4808b17242e7806c805f16fc7b383f90922328403d4013801222b40178921008e004c0e88d12802700246eb82ed0026012428a804b06b60112025c515054a03ec2ba833f0bf20dac0f2822c8093004c49582ed11ee0bd43d5803110ee076414f856f11fa13a402b891302923cc4488812108020362023c009115a00bc49082a300920a82022c0091bae151a017c009115a15b443b82f31886011447b802f1f8d01160048085001223b4004801318861eac179892b0b9e152c48480450cb6246a022c00902be010e02b8912807b134c14a403988a63bba00dc2f90ef600f2003c103000e00cc0308039008a00a45b08043150e04cc094801b05562ba43c780fb02ae2c4c645867b11922dd2021c0070066018401c804500522d840218b85008e2582021c0610072011401480ef000e00cc13e80430332049c04582ab15d22c4c3c78c73063e305435f86590d1202dc0b8404380d6001c0198061007201140148b6105322cc402580a1008617ec02e814319f6322a050caa1051a1da41178c8b1b21010e0228061007200a4003829900662d84598804b154202dc32c86b100860aac169404399f6010c61f80f480971a6c7738b57045e06b426e4047817e095c093808b15d219f4589401b800e006a022c00700660114099804716c2080c5da404780660c6458f820316890116019804504060804547404594fa08545b44043800e018402e8031191500e60038e2918263f1c710805101c6109c7e8401b82662582003c00700c20c446218fc705da006c017c0fd03f5006e01c801b00c20c4400382ed005e310c7e38ee1182601440ca81de80730184188800705da00bc76a82790605006e0308311000e0bb40178ed504f23d8c609801b0b5d00be0308d6680370bb41308024800f01b4390801b00c20ea40368043000e00bc18a826b1de202942b9801d8fd20b0c3ff400780da001c021803300720072021c0611dbe30046514039859601841d480390ae601b41628c01115100e67348ef6805f39a43f5401d803a09ac709401b80c201b47b1801b19e900765b581ff173d006e030831100360bbc0038edf0ee60c54135812d026601b400e824d187a05d42e08fb5085100760308edf000e1dcc00d831504d6007418880a105de04cc0a8802e8037001c0308edf0ee60c54135801d04f2006c18181dd152a05ec6e482dc803b010c023824b152a006e06a82cb019d001e0368061062200cc01c827104f209ac2c1801d000e0114025801b095e357c22b86110756032406a830303ba2a5476782ea81930254126404b800e007401c826b04e201b4030831100960bbc05081e101923a041d584971d15032601c826b0096) (q (ReplayFast.packedGroup 6 0x57c14b80970232009c59a8083013217942778147017604ec25186f8803f127c066809b018236d40618034802f008c0628235002e004c09540178072005c06c8009046a000c18880310c6e026403f803f003e025c052803d01f20c5c2be821f04f5007e02c8099008a0a5c00f40459a92021c2778013025a0254072403d8232029403b80b280733524043856d001900d60638da903d635540c8833e805f0124011c02f0b2e008a017c565010e159c04e805703aa0582016c33b017d009e04b83bc8007027c00480351a223d8c001802f044a021c17780390eea0f740268027046e00b46a180e31f8e045201cc035034e344201acd111ebe10f2017c09d1a8a015a015c09702320ee2011c01302b9006669a80390046006402d40258fce0b0c3fe4011800600d4008401f802603aa008c0870ada004200ac009021d0046001800d802603da001c06505e2000c06d8499004a03c40a78d1101ae011401e802b005e0c1c047843d003e0a3c6808347038a0a042d680150bea0034272808d01be104c008815101aa02b2017cf5f0e5602da015c02b0cc1009600181a305e2000c24c8183039e000c60b823f19de02bc02b4003800603b407882f1044a038417480250c91000e0e782f10006032411282e9004a055a001c003039e03240ab4003828e048c001802f026e024417f8c831e6204e2017c1cf005d048e0e780870192048a05bc0b70501032606480030c9102ce07c80b2827304e400c8144819f0344067841a82a7055408e84a5023d0546239840680bf121402f413b890e017a08cc39d00bd03e625e805e81e3054c02f40ed8926017a067c48f00bd02d64ec80b48067002401940bf88920462053c01302a1027e0128d10812703c461c4091801204ea037c2c3017d01760cd812e80b3004c0834001800203e202bc01301d900be2b58086804b00940178059059e021a012c02f05de002c01280a70012015a012c225005e002400582ef004a033a017c225005e004c04f402f80060894177802f00de024c202809100b900be11282ef1a9200bc1758e2502b105860098100824715ac0914001800224f204fc001013d010e000804280fb000403e40cb8002032a024c0010091011e00080468133000404c40678002019a05dc0010175057600084b482b7000418041578002198a02dc00100b50106000804080630004018415580023b920a8c00105a50536000895e829700044994149800226120a2c001128504ee00088fc827300044a2413780022522099c0010f3904c600087b4825f00043d0412d8002214a095c00110d104a60008888824f000444841258002226a091c00112a504860008940823f00044cb411d800226c208dc0011255045e00089768227000443d4111800224ba087c00110ed042600087ac820f0004408410580021f02080c001104503fe000888a81fb000441f40f9800221b207bc0010fa903b600087ec81d7000440140e980021eca073c0010f550396000883081bb00043d840d785c631d2068c3f700bd031e04d80cd093e0bdc7e780d7048102c60178290811b023423c83b51f260bbc1da822501a102b606e89ec814b21f402f4001800217ec0438d49014a15bc0568013001203b2056c0010bf602d40434091878a1052031c48300bd0046048801100c500d60568034815f068c24c808705323d6405840a785ea002c2498153018e34fc295818b043a029c25981a51d3e194201ec14f044a00f41da855f016e13e41364045808a02ba070c04517d90036022800c81bf011419b40dd808a10c206dc0451c010366022865a81af011467240d5808a0fa2068c045090103360228bee819301145f54023804611947958dbc8047008c085806c812f124402f408d808a171a014c0130051015e1128e9d1daa3b7c13c86a8806b13cc01a400380ae000a031c2f10ca208a4172405f80be0334237808c80bf03244ec80cd01a2017c06880c9019a035446b8097019a182423888c500c630f445e83cd0aca235206ac2c301a3002400987f8819b03244ec80d10aca0332064c0d5019103360668d4901ae03442b380131031035e06a89d90191035600480131e8103460098070819b004c42140c980262122013c501004e08ac0b183b302b1027e04f800900160bb471480251daa3d8c1268279019214b475940c980120bb40058025100621a471482f902ce00bc6d9885310921e741228c36813f0bb417587470492093c144817705be00bc04f40c5802601d2058c5650161025625483ef0df1023e04780951a2219446a18479029e0712001c225000503061438168816b375c03640af89322fb203dc00b046a02c201ac035015d01be1448f6080d70bcc036405989e63e34214404f802620ea01fce2300f500de20582a080433b7c265401b860a0a5c2ee83ed0956317c224806a80270b14165801b05a2004a00dc00908e21c8400d803f00de247c01b80210ada21d4027890f08b6184402c82a1016a0ada02cc00908e21c8400d803f00de247c01b8021009e243c107845a8043006c004803708e21c8401f806f123e0084315404f8012012c483800b125224640d080ef0ada3f2443a403f807e006c00484710e42247c2b588fa807f00dc0048dd708e21c84089401b806e00242b3801b0aca23e42b48dd710e1006e00d847100dd006e02c8009006e) (ReplayFast.packedGroup 5 0x2764038864b00521594426401f8002006e2388032801b000400a801b004e000400681990036004c02580150022002c223801f027e03bc08189d91de201c4014884f10aa15cc042826d15dd0036011800d0545009e2388ae880470004013801b002a2b24009804b0022002c081813508660eac00384cb003e2bac01181b11081008e000800b0956276477880710b2a008c02740278002003400d80151592004c008800b0ff62154151810308660eac4ec8ef100e2165442780238ae62b4a006c01b002a2b2400980110016184430b82f505da10cc2658aeb001a008c00081350116309c2e1805e8047004400a801b15920bd401180790351008e00084710281006e00d80010026012c00a801100160a640cc8023055e009c223813f01de040c4ec8ef100e200a442788550ae602141368b64804f009c0004029805200ac3c2813c8057066c3c940298016066c3cf402380261fdc3fd8805014e1fd435780890f09006e0088013002a002c011801b0002008c013c4710555008e0008c430026012c00a8011003e19b400080110026012c00f82af002a002c21983ab09962b44212884113b23bc40388595009e15cc5b2401f8fee1fec22487f480371fec3fb8d7510090066000837906622bfc05c8062802f002c00b82ed0621005e000800b06220a8c7898c3501f630b200ac009001600a46098fc700a20be471481b91c42038c0f482f90b4900462378000801b002c006816d106d003614c84a5095a00ea001cc01000301b40058c4300020064004807d002630c408580a30256041c033800301a2033c7df84470196168c09640038002006407e80f30265000601180010026000c02480b5010e15ac0804003802600342b781008003008c03d80171a92021c2b6802f000603fc0088015000204bc0898125008e03cc08c816e800315b427d8000802b000c6a480870ada004408981250252005c07f812700360052008cd49010e15b40018129002e03fc092802f003e049c043856d002204bc02e80930162015a00fcd49010e15b4001802f02ce0002001c02f002e000c00f8121004e042401580030296048408880530336024c61c80ab00ad009e08880db1b52014c0ad81b30231007e00b8d49010e00240188027003e00d40738131020a03a400d80dc806b19a4086401f8062009c020802f1a92015c00f806e806300bc015c06b01b1009e0178003001200c400b807d1a92021c013802b01a6045c255819b1ae2004c366402b80fa0fb401a811d0236112414b802b02a6166a015c11900562cd419d8267013100d607980430036004c0964027800600c403e8d49010e053408f814900e6))) (q (ReplayFast.packedGroup 3 0x1c8400040158c160002008cc3d0001003e009800900d1002e00980090015003600280a0801702f43fa4005801200043048005000f11c400040058002004c002872100ea004400583111f8e001c60980211dbe012c77880fb002e00642b2800d056a0d14732400d907220ac224884c800b0004238800517f6184407a82a2800b0004006801b001a0054008800b088e001400780a91882007c0d4826e803f040c3468cee801f00040fc80370bce003a002c0010026003400280150022002c42a89d91de201c40fc884f0fde02040548573166e0bd40d44005800200440258013002a066400f8447028604fc00280ef0206) (q (ReplayFast.packedGroup 1 0x3403a85730002159400c4001800a0004007800d1a6a004400a800b0b820154016850e8037004c00e401980260092006c061001900067778000802f) (ReplayFast.packedGroup 0 0x38009002e0014001801b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21910 : (runProg 6 (evenMask 217) (s21910,get4 s21910 0) p21910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h79 h84 h89 h96 h100 h104 h116 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5099 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z978 28),(R Z6150 u104 104),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u121 Z2125 121),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5265,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 Z1197 32),Z6825,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2339,Z3441⟩,⟨⟨Z476,Z5464,Z476,Z476⟩,⟨(R u32 Z1562 32),(R Z7288 u116 116),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3739⟩,⟨⟨Z701,Z5797,Z701,Z701⟩,⟨(R u100 Z1859 100),(R Z7687 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2857,Z4699⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5145 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z6318,Z1054,Z1054⟩,Z2188,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z296 u69 69),Z5318,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1336 u89 89) u92 92),Z7005,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,Z2396,Z3521⟩,⟨⟨(R u76 Z523 76),Z5497,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1659,Z7435,Z1659,Z1659⟩,Z2632,Z3841⟩,⟨⟨(R u76 Z795 76),Z5835,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u117 Z1914 117),(R Z7730 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2888,Z4935⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5164 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,Z6398,Z1110,Z1110⟩,Z2239,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z341 7),Z5379,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u89 89),Z7173,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2441,Z3616⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5586,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u100 Z1739 100),(R Z7482 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2670,Z3967⟩,⟨⟨(R u65 Z856 65),Z5868,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7825 u104 104) u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z2955 121),Z5056⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5185 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z6690,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2279 100),Z3375⟩,⟨⟨(R u65 Z415 65),Z5401,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,Z7247,Z1481,Z1481⟩,Z2487,Z3691⟩,⟨⟨Z652,Z5761,Z652,Z652⟩,⟨Z1779,Z7601,Z1779,Z1779⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4334⟩,⟨⟨(R Z914 u84 84),Z6038,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2044,(R u57 Z3033 57),(R Z5079 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5108 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,Z6178,Z982,Z982⟩,Z2151,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z269,Z5275,Z269,Z269⟩,⟨Z1224,Z6866,Z1224,Z1224⟩,(R Z2346 u125 125),Z3452⟩,⟨⟨(R u76 Z481 76),Z5471,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1592,Z7298,Z1592,Z1592⟩,Z2576,Z3759⟩,⟨⟨(R u7 Z707 7),Z5804,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7713 u104 104),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u117 Z2863 117),Z4730⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5150 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z6338,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2207,Z3246⟩,⟨⟨(R u71 Z321 71),Z5322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z7036 u116 116),Z1341,Z1341⟩,Z2404,Z3550⟩,⟨⟨(R u76 Z574 76),Z5507,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),(R Z7442 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,Z3860⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5840,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u54 Z1927 54),Z7783,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2913,Z4960⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5170 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u118 118),Z6478,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2243,(R Z3315 u96 96)⟩,⟨⟨(R u71 Z361 71),Z5384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1403 28),Z7193,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2451 u79 79),Z3635⟩,⟨⟨Z609,Z5736,Z609,Z609⟩,⟨Z1744,(R Z7488 u116 116),Z1744,Z1744⟩,Z2677,(R Z4130 u84 84)⟩,⟨⟨Z885,Z5966,Z885,Z885⟩,⟨(R u7 Z1986 7),(R Z7830 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5192 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z6718,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2284 76),Z3385⟩,⟨⟨(R u65 Z428 65),Z5406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u125 125),Z7261,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2504 u104 104),Z3707⟩,⟨⟨Z663,Z5771,Z663,Z663⟩,⟨Z1791,(R Z7628 u116 116),Z1791,Z1791⟩,(R u62 (R u54 Z2787 54) 62),Z4535⟩,⟨⟨Z941,Z6070,Z941,Z941⟩,(R Z2056 u36 36),(R u121 Z3047 121),(R Z5083 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5113 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z987 28),Z6238,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2162 u46 46) u58 58),(R u126 Z3203 126)⟩,⟨⟨Z288,Z5296,Z288,Z288⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6915 u116 116),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u126 Z2382 126),Z3471⟩,⟨⟨Z485,Z5479,Z485,Z485⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7351 u116 116),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R (R Z2608 u116 116) u118 118),Z3793⟩,⟨⟨(R u7 Z716 7),Z5810,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1894 u53 53),(R Z7718 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2868,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5155 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z6366,Z1077,Z1077⟩,Z2219,Z3257⟩,⟨⟨(R u71 Z332 71),Z5338,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z7123 u104 104),Z1358,Z1358⟩,Z2428,Z3585⟩,⟨⟨(R u76 Z581 76),Z5556,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1700 65),Z7457,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2660 u116 116),Z3868⟩,⟨⟨(R u1 Z819 1),Z5852,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u54 Z1936 54),(R Z7790 u104 104),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2928 u104 104) u118 118),Z5019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5175 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),Z6618,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u100 Z2270 100),Z3328⟩,⟨⟨(R u71 Z366 71),Z5389,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7224,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2459,Z3647⟩,⟨⟨Z632,Z5750,Z632,Z632⟩,⟨(R u100 Z1751 100),(R Z7510 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2689 u36 36),(R Z4171 u84 84)⟩,⟨⟨Z899,Z5994,Z899,Z899⟩,⟨(R u7 Z1996 7),Z7837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5211,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1169 71),Z6789,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 (R u76 Z2288 76) 100),Z3413⟩,⟨⟨Z459,Z5417,Z459,Z459⟩,⟨(R u126 Z1536 126),(R Z7273 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2535 121),Z3715⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5777,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1796 100),(R Z7641 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2825,Z4566⟩,⟨⟨Z961,Z6090,Z961,Z961⟩,(R u57 Z2095 57),(R u121 Z3057 121),(R Z5088 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5140 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z6278,Z1044,Z1044⟩,Z2183,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z292,Z5310,Z292,Z292⟩,⟨Z1288,Z6978,Z1288,Z1288⟩,(R u126 Z2390 126),Z3495⟩,⟨⟨(R Z514 u12 12),Z5491,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7392,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2619,Z3824⟩,⟨⟨Z758,Z5820,Z758,Z758⟩,⟨Z1902,(R Z7726 u104 104),Z1902,Z1902⟩,(R u54 Z2879 54),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5159 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z6382 u104 104),Z1103,Z1103⟩,Z2233,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z336 7),Z5371,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z7165 u104 104) u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2433,Z3595⟩,⟨⟨(R u76 Z590 76),Z5574,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1706,Z7470,Z1706,Z1706⟩,(R Z2664 u116 116),Z3882⟩,⟨⟨(R u65 Z843 65),Z5860,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7796 u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5044⟩⟩,⟨⟨⟨Z88,(R Z5180 u84 84),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z6674 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u76 Z2275 76),Z3355⟩,⟨⟨(R u1 Z389 1),Z5395,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7239,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2475 u46 46) u64 64),Z3665⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5755,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1756,(R Z7562 u116 116),Z1756,Z1756⟩,(R u117 Z2764 117),Z4278⟩,⟨⟨Z910,Z6018,Z910,Z910⟩,⟨(R u71 Z2019 71),(R (R Z7848 u104 104) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57),(R Z5073 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5221,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u71 Z1175 71),Z6806,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2318 u46 46) u61 61),Z3425⟩,⟨⟨(R u76 Z467 76),Z5458,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z7281 u116 116),Z1553,Z1553⟩,(R u121 (R u117 Z2544 117) 121),Z3722⟩,⟨⟨Z689,Z5793,Z689,Z689⟩,⟨Z1817,(R Z7671 u116 116),Z1817,Z1817⟩,(R u117 Z2853 117),Z4614⟩,⟨⟨(R Z968 u84 84),Z6118,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2117 121),Z3069,(R Z5094 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5100 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),Z6154,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u121 Z2126 121),(R Z3118 u116 116)⟩,⟨⟨Z247,Z5266,Z247,Z247⟩,⟨(R u32 Z1200 32),Z6835,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2342 u125 125),Z3443⟩,⟨⟨(R u76 Z478 76),Z5466,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u32 Z1563 32),Z7289,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2560,Z3741⟩,⟨⟨Z702,Z5799,Z702,Z702⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7700 u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2858,Z4702⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5146 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z6322,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2189,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z298 u69 69),Z5319,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1337 u89 89) u92 92),(R Z7020 u116 116),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,Z2401,Z3524⟩,⟨⟨(R u76 Z529 76),Z5498,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1666 1),Z7437,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,Z3854⟩,⟨⟨(R u76 Z797 76),Z5836,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1919 u69 69),(R Z7732 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u54 Z2890 54),Z4937⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5166 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z6430 u104 104),Z1113,Z1113⟩,Z2240,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z342 7),Z5380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7179,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2444,Z3619⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5715,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u100 Z1740 100),Z7483,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2671,Z4086⟩,⟨⟨(R Z859 u89 89),Z5872,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1977,Z7827,Z1977,Z1977⟩,(R u121 Z2956 121),(R Z5057 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5186 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6694 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u76 Z2281 76),Z3378⟩,⟨⟨(R u65 Z418 65),Z5402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z7258,Z1487,Z1487⟩,(R Z2501 u104 104),Z3692⟩,⟨⟨Z653,Z5766,Z653,Z653⟩,⟨(R Z1787 u36 36),Z7602,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R u117 Z2771 117) u125 125),Z4342⟩,⟨⟨(R Z916 u84 84),Z6042,(R Z916 u84 84),(R Z916 u84 84)⟩,(R Z2052 u36 36),(R u57 Z3034 57),(R Z5080 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5109 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z984 28),Z6186,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z2157 u46 46) u58 58),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z270,Z5283,Z270,Z270⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6874 u104 104),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2347 u125 125),Z3454⟩,⟨⟨(R u76 Z482 76),Z5474,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1594,Z7303,Z1594,Z1594⟩,(R u54 Z2579 54),Z3760⟩,⟨⟨(R u7 Z710 7),Z5805,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7714,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u117 Z2864 117),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5151 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z6342 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2210,Z3247⟩,⟨⟨(R u71 Z322 71),Z5324,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1346 28),(R Z7051 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2407,Z3566⟩,⟨⟨(R u76 Z576 76),Z5508,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1694 65),Z7443,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2657,Z3861⟩,⟨⟨Z811,Z5841,Z811,Z811⟩,⟨Z1928,(R Z7787 u104 104),Z1928,Z1928⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),Z4964⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),Z6518,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2245,Z3318⟩,⟨⟨(R u71 Z362 71),Z5385,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7198,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R Z2452 u79 79),Z3642⟩,⟨⟨Z620,Z5737,Z620,Z620⟩,⟨Z1746,Z7490,Z1746,Z1746⟩,Z2679,(R Z4150 u84 84)⟩,⟨⟨Z887,Z5970,Z887,Z887⟩,⟨(R u7 Z1987 7),(R Z7832 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z141,Z5193,Z141,Z141⟩,⟨(R u71 Z1163 71),Z6727,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2285 100),Z3386⟩,⟨⟨(R u65 Z431 65),Z5409,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7262,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R Z2505 u104 104),Z3708⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5772,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1792 100),Z7629,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 (R u54 Z2789 54) 62),Z4546⟩,⟨⟨Z943,Z6078,Z943,Z943⟩,Z2083,(R u121 Z3048 121),(R Z5085 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5114 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z988 28),Z6246,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2166,(R u126 Z3205 126)⟩,⟨⟨Z289,Z5297,Z289,Z289⟩,⟨(R u57 Z1242 57),Z6942,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2384 126),Z3472⟩,⟨⟨Z486,Z5486,Z486,Z486⟩,⟨(R (R Z1603 u79 79) u96 96),Z7366,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2611 u118 118),Z3795⟩,⟨⟨(R u7 Z719 7),Z5814,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u53 53),(R Z7723 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2869,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5156 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z6370,Z1079,Z1079⟩,Z2225,(R Z3258 u125 125)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5366,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1384,(R Z7126 u116 116),Z1384,Z1384⟩,Z2429,Z3589⟩,⟨⟨(R u76 Z583 76),Z5557,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1701 65),Z7458,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2661 u116 116),Z3875⟩,⟨⟨(R u1 Z821 1),Z5854,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1937,Z7791,Z1937,Z1937⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z5027⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5176 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z6634 u104 104),Z1129,Z1129⟩,Z2271,Z3351⟩,⟨⟨(R u71 Z368 71),Z5390,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z7226,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2461,Z3649⟩,⟨⟨Z635,Z5752,Z635,Z635⟩,⟨(R u100 Z1752 100),Z7518,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u117 Z2757 117),(R Z4182 u84 84)⟩,⟨⟨Z907,Z6002,Z907,Z907⟩,⟨(R u7 Z1997 7),(R Z7838 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57),(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5216,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u71 Z1171 71),Z6793,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3417⟩,⟨⟨Z460,Z5424,Z460,Z460⟩,⟨(R u126 Z1544 126),Z7274,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 (R u117 Z2538 117) 121),Z3716⟩,⟨⟨Z679,Z5781,Z679,Z679⟩,⟨(R u100 Z1797 100),(R Z7655 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2830,Z4582⟩,⟨⟨(R Z964 u84 84),(R Z6094 u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2099 57),(R u121 Z3058 121),(R Z5091 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5141 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),(R Z6286 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2185,Z3211⟩,⟨⟨Z293,Z5312,Z293,Z293⟩,⟨(R u28 Z1302 28),(R Z6980 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 Z2391 126),Z3498⟩,⟨⟨(R Z515 u12 12),Z5492,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 Z1614 32),(R Z7393 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2620,Z3835⟩,⟨⟨(R u32 Z774 32),Z5821,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u117 Z1903 117),Z7727,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u54 Z2881 54),(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5160 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z6386,Z1105,Z1105⟩,Z2236,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z338 7),Z5373,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z7166 u104 104),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2435,Z3596⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5575,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1712,(R Z7472 u116 116),Z1712,Z1712⟩,Z2665,Z3883⟩,⟨⟨(R u65 Z847 65),Z5861,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7817 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2949 121),Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6678 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2276 100),Z3357⟩,⟨⟨(R u1 Z392 1),Z5396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7241,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2477 u46 46) u64 64),Z3670⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5756,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1757,Z7579,Z1757,Z1757⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4306⟩,⟨⟨(R Z911 u84 84),Z6026,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7849 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57),(R Z5074 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5233,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,Z6807,Z1177,Z1177⟩,(R (R Z2320 u46 46) u61 61),Z3427⟩,⟨⟨(R u76 Z469 76),Z5461,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 Z1554 32),(R (R Z7285 u104 104) u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2547 121),Z3733⟩,⟨⟨Z692,Z5794,Z692,Z692⟩,⟨(R u100 Z1846 100),Z7674,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u117 Z2854 117),Z4666⟩,⟨⟨(R u28 Z972 28),Z6122,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2119 121),Z3071,(R Z5095 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5101 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,Z6158,Z980,Z980⟩,(R u121 Z2128 121),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z267,Z5271,Z267,Z267⟩,⟨Z1205,(R Z6837 u116 116),Z1205,Z1205⟩,(R Z2344 u125 125),Z3449⟩,⟨⟨(R u76 Z479 76),Z5467,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1566,(R Z7290 u116 116),Z1566,Z1566⟩,(R u54 Z2566 54),Z3756⟩,⟨⟨Z703,Z5800,Z703,Z703⟩,⟨(R (R u100 Z1866 100) u104 104),Z7701,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2859,Z4703⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5147 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z6330 u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2196,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z317 7),Z5320,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1338 u89 89) u92 92),Z7031,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,Z2402,Z3525⟩,⟨⟨(R Z545 u79 79),Z5501,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u1 Z1672 1),(R Z7439 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,Z3858⟩,⟨⟨Z799,Z5837,Z799,Z799⟩,⟨Z1924,(R Z7777 u104 104),Z1924,Z1924⟩,(R u54 Z2894 54),Z4949⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5167 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z6434,Z1114,Z1114⟩,Z2241,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z343 7),Z5382,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7186 u116 116),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2449 u79 79),Z3620⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5723,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u100 Z1741 100),(R Z7484 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2673,Z4114⟩,⟨⟨Z864,Z5958,Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z7828 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5190 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z6698,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2282 100),Z3382⟩,⟨⟨(R u65 Z422 65),Z5403,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7259,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R Z2502 u104 104),Z3694⟩,⟨⟨Z654,Z5768,Z654,Z654⟩,⟨(R Z1788 u36 36),Z7604,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 (R u54 Z2783 54) 62),Z4362⟩,⟨⟨Z938,Z6046,Z938,Z938⟩,(R Z2053 u36 36),(R u121 Z3045 121),(R Z5081 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5110 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z985 28),(R Z6214 u104 104),(R u28 Z985 28),(R u28 Z985 28)⟩,(R (R Z2159 u46 46) u58 58),(R u126 Z3200 126)⟩,⟨⟨Z286,Z5292,Z286,Z286⟩,⟨(R (R Z1230 u84 84) u96 96),Z6878,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u126 Z2377 126),Z3456⟩,⟨⟨Z483,Z5475,Z483,Z483⟩,⟨Z1597,(R Z7341 u116 116),Z1597,Z1597⟩,Z2596,Z3762⟩,⟨⟨(R u7 Z713 7),Z5806,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z7716 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u117 Z2865 117),(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5152 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1070 u69 69),Z6350,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2212,Z3255⟩,⟨⟨(R u71 Z328 71),Z5325,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1347 28),(R Z7066 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2413,Z3570⟩,⟨⟨(R u76 Z577 76),Z5540,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1695 65),Z7454,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,Z3863⟩,⟨⟨(R u1 Z814 1),Z5845,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u54 Z1930 54),(R Z7788 u104 104),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R Z2926 u116 116) u118 118),Z4977⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5172 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R Z6582 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2248,Z3323⟩,⟨⟨(R u71 Z363 71),Z5387,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7200 u116 116),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2453 u79 79),Z3644⟩,⟨⟨Z621,Z5740,Z621,Z621⟩,⟨(R u100 Z1749 100),(R Z7499 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2681,(R Z4154 u84 84)⟩,⟨⟨Z895,Z5974,Z895,Z895⟩,⟨(R u7 Z1990 7),(R Z7833 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5206,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1165 71),Z6761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 (R u76 Z2286 76) 100),Z3388⟩,⟨⟨(R Z436 u89 89),Z5410,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u126 Z1533 126),(R Z7263 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2506 u104 104),Z3710⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5774,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1793 100),(R Z7630 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 (R u54 Z2790 54) 62),Z4554⟩,⟨⟨Z954,(R Z6082 u104 104),Z954,Z954⟩,(R u57 Z2086 57),(R u121 Z3055 121),(R Z5086 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5138 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),Z6262,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2171,(R u126 Z3206 126)⟩,⟨⟨Z290,Z5300,Z290,Z290⟩,⟨(R u57 Z1244 57),Z6955,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2386 126),Z3489⟩,⟨⟨Z491,Z5487,Z491,Z491⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7381 u116 116),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R (R Z2612 u116 116) u118 118),Z3800⟩,⟨⟨(R u7 Z720 7),Z5815,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,(R Z7724 u104 104),Z1899,Z1899⟩,Z2876,(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5157 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z6374,Z1082,Z1082⟩,Z2226,(R Z3259 u125 125)⟩,⟨⟨Z334,Z5367,Z334,Z334⟩,⟨Z1385,(R Z7143 u116 116),Z1385,Z1385⟩,Z2430,Z3591⟩,⟨⟨(R u76 Z585 76),Z5564,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1703 65),(R Z7459 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2662 u116 116),Z3880⟩,⟨⟨(R u1 Z823 1),Z5855,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1940 54),(R Z7792 u116 116),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z2941 57),Z5040⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5177 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6638,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2272 76),Z3352⟩,⟨⟨(R Z386 u104 104),Z5391,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1447,(R Z7233 u104 104),Z1447,Z1447⟩,Z2463,Z3651⟩,⟨⟨Z644,Z5753,Z644,Z644⟩,⟨(R u100 Z1753 100),(R Z7520 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u117 Z2758 117),(R Z4186 u84 84)⟩,⟨⟨Z908,(R Z6010 u104 104),Z908,Z908⟩,⟨(R u71 Z2016 71),Z7839,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5219,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u71 Z1172 71),Z6802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3422⟩,⟨⟨(R Z461 u12 12),Z5425,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1545 126),(R Z7276 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2541 121),Z3718⟩,⟨⟨Z680,Z5786,Z680,Z680⟩,⟨(R u100 Z1799 100),Z7656,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2848 u53 53),Z4594⟩,⟨⟨(R Z966 u84 84),Z6110,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2112 121),(R u121 Z3059 121),(R Z5092 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5142 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z6294,Z1051,Z1051⟩,Z2186,Z3231⟩,⟨⟨(R Z294 u69 69),Z5316,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6988,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2393 126),Z3503⟩,⟨⟨(R Z517 u12 12),Z5494,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7414,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2623,Z3837⟩,⟨⟨(R u32 Z778 32),Z5826,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1905 117),(R Z7728 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2884,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5162 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,Z6390,Z1107,Z1107⟩,Z2237,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z339 7),Z5374,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z7168 u116 116),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2438,Z3613⟩,⟨⟨(R u76 Z594 76),Z5576,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1729,Z7475,Z1729,Z1729⟩,Z2667,Z3885⟩,⟨⟨(R u65 Z849 65),Z5862,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7821 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z2951 121),Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5182 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 (R u76 Z2277 76) 100),Z3359⟩,⟨⟨(R u1 Z398 1),Z5397,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7243 u104 104),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2478 u46 46) u64 64),Z3689⟩,⟨⟨(R Z650 u69 69),Z5758,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1763,Z7584,Z1763,Z1763⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4310⟩,⟨⟨(R Z912 u84 84),Z6030,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2022 71),(R Z7851 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57),(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5234,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z6814,Z1182,Z1182⟩,Z2332,Z3428⟩,⟨⟨(R u76 Z470 76),Z5462,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 Z1557 32),(R Z7286 u104 104),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2548 121),Z3735⟩,⟨⟨Z699,Z5795,Z699,Z699⟩,⟨(R u100 Z1848 100),(R Z7683 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u117 Z2855 117),Z4675⟩,⟨⟨Z973,Z6134,Z973,Z973⟩,(R u121 Z2121 121),(R u28 Z3080 28),(R Z5096 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5105 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),Z6174,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2131,(R Z3120 u92 92)⟩,⟨⟨Z268,Z5274,Z268,Z268⟩,⟨Z1212,Z6852,Z1212,Z1212⟩,(R Z2345 u125 125),Z3451⟩,⟨⟨(R u76 Z480 76),Z5470,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1590,(R Z7292 u116 116),Z1590,Z1590⟩,(R u54 Z2572 54),Z3757⟩,⟨⟨Z704,Z5802,Z704,Z704⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7703 u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u117 Z2862 117),Z4722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5148 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z6334,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2198,Z3245⟩,⟨⟨(R u71 Z319 71),Z5321,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1340 u92 92),(R Z7032 u116 116),(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2403,Z3547⟩,⟨⟨(R u76 Z573 76),Z5506,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1689 65),Z7440,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,Z3859⟩,⟨⟨(R u76 Z802 76),Z5838,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1925,(R Z7780 u116 116),Z1925,Z1925⟩,Z2897,Z4950⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5169 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R Z6474 u104 104),Z1116,Z1116⟩,Z2242,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z344 7),Z5383,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7191,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2450 u79 79),Z3633⟩,⟨⟨Z599,Z5730,Z599,Z599⟩,⟨Z1743,Z7485,Z1743,Z1743⟩,Z2675,(R Z4126 u84 84)⟩,⟨⟨Z879,Z5962,Z879,Z879⟩,⟨(R u7 Z1984 7),Z7829,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5191 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6702 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 (R u76 Z2283 76) 100),Z3384⟩,⟨⟨(R u65 Z424 65),Z5405,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7260 u104 104),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2503,Z3696⟩,⟨⟨Z657,Z5769,Z657,Z657⟩,⟨(R Z1790 u36 36),Z7627,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 (R u54 Z2786 54) 62),Z4366⟩,⟨⟨Z940,Z6050,Z940,Z940⟩,(R Z2055 u36 36),(R u121 Z3046 121),(R Z5082 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5112 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,Z6234,Z986,Z986⟩,(R (R Z2161 u46 46) u58 58),(R u126 Z3202 126)⟩,⟨⟨Z287,Z5295,Z287,Z287⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z6879 u116 116),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u126 Z2380 126),Z3458⟩,⟨⟨Z484,Z5478,Z484,Z484⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7348 u104 104),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R (R Z2607 u116 116) u118 118),Z3763⟩,⟨⟨(R u7 Z714 7),Z5809,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z7717,Z1871,Z1871⟩,(R u117 Z2866 117),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5154 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z6354,Z1076,Z1076⟩,Z2213,Z3256⟩,⟨⟨(R u71 Z329 71),Z5326,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1349 28),(R Z7116 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2423,Z3581⟩,⟨⟨(R u76 Z579 76),Z5549,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1698 65),(R Z7456 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z3866⟩,⟨⟨(R u1 Z817 1),Z5850,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R (R Z7789 u104 104) u116 116),Z1931,Z1931⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),Z5010⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5173 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R Z6610 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2254,Z3326⟩,⟨⟨(R u71 Z365 71),Z5388,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1409 28),Z7223,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2454,Z3645⟩,⟨⟨Z631,Z5741,Z631,Z631⟩,⟨(R u100 Z1750 100),Z7508,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2684,(R Z4162 u84 84)⟩,⟨⟨Z897,Z5982,Z897,Z897⟩,⟨(R u7 Z1995 7),(R (R Z7835 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5208,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1167 71),Z6775,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2287 76),Z3390⟩,⟨⟨Z440,Z5415,Z440,Z440⟩,⟨(R u126 Z1535 126),Z7264,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5776,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1794 100),Z7639,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 (R u54 Z2792 54) 62),Z4562⟩,⟨⟨Z958,Z6086,Z958,Z958⟩,(R u57 Z2089 57),(R u121 Z3056 121),(R Z5087 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5139 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z6274 u104 104),Z1023,Z1023⟩,Z2180,(R u126 Z3209 126)⟩,⟨⟨Z291,Z5301,Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z6957 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2388 126),Z3493⟩,⟨⟨Z493,Z5488,Z493,Z493⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7388 u104 104),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2613,Z3823⟩,⟨⟨(R u7 Z722 7),Z5816,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1900 117),(R (R Z7725 u104 104) u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5158 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z6378,Z1088,Z1088⟩,Z2232,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z335 7),Z5370,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z7156 u116 116),Z1387,Z1387⟩,Z2432,Z3593⟩,⟨⟨(R u76 Z587 76),Z5570,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),Z7460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2663 u116 116),Z3881⟩,⟨⟨(R u65 Z840 65),Z5856,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z7793,Z1957,Z1957⟩,(R u57 Z2947 57),Z5041⟩⟩,⟨⟨⟨Z87,(R Z5178 u84 84),Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z6654 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2274,Z3353⟩,⟨⟨Z387,Z5394,Z387,Z387⟩,⟨Z1461,(R Z7236 u116 116),Z1461,Z1461⟩,Z2472,Z3663⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5754,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1754 100),Z7535,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u117 Z2761 117),Z4254⟩,⟨⟨Z909,Z6014,Z909,Z909⟩,⟨(R u71 Z2018 71),(R (R Z7844 u104 104) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5220,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u71 Z1174 71),(R Z6804 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2316 u46 46) u61 61),Z3424⟩,⟨⟨(R Z464 u12 12),Z5429,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1546 126),Z7279,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2542 121),Z3719⟩,⟨⟨Z683,Z5788,Z683,Z683⟩,⟨Z1805,Z7669,Z1805,Z1805⟩,(R u117 Z2852 117),Z4598⟩,⟨⟨(R Z967 u84 84),Z6114,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2115 121),(R u121 Z3060 121),(R Z5093 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5143 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),Z6302,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2187,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z295 u69 69),Z5317,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1331,(R Z6990 u116 116),Z1331,Z1331⟩,(R u126 Z2394 126),Z3505⟩,⟨⟨(R u76 Z522 76),Z5496,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7419,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2629,Z3840⟩,⟨⟨(R Z780 u12 12),Z5830,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u117 Z1911 117),Z7729,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2885,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5163 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z6394 u116 116),Z1108,Z1108⟩,Z2238,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z340 7),Z5375,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z7172 u116 116),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2439,Z3615⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5584,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1735 u36 36),(R (R Z7481 u104 104) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2668,Z3886⟩,⟨⟨(R u65 Z853 65),Z5866,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1975 u118 118),Z7822,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2952 121),Z5054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5184 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6686 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u76 Z2278 76),Z3373⟩,⟨⟨(R u1 Z402 1),Z5400,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1475,(R Z7246 u116 116),Z1475,Z1475⟩,(R (R Z2480 u46 46) u64 64),Z3690⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5759,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1765,(R Z7586 u116 116),Z1765,Z1765⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4330⟩,⟨⟨(R Z913 u84 84),Z6034,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2023 71),(R u57 Z3032 57),(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u32 Z1193 32),(R Z6816 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2336,Z3430⟩,⟨⟨Z472,Z5463,Z472,Z472⟩,⟨(R u32 Z1560 32),Z7287,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3737⟩,⟨⟨Z700,Z5796,Z700,Z700⟩,⟨(R u100 Z1853 100),Z7684,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2856,Z4686⟩,⟨⟨(R u28 Z975 28),Z6138,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2123 121),(R u28 Z3091 28),(R Z5097 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21910 ok21910)
