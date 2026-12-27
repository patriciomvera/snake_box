import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s32192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 819754096684089396) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 7674674273965792755724) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 125353654730852) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 1053942375476887606) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7969822192339821985828) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1116987273641295912) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 1035940071326974016) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12618104422856315822162) (lf 1103489673193881656) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178761)) (node (node (lf 120409073868947) (lf 1053965465221333032) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858475188) (lf 9150539935839179931724) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658228184424664121374) (lf 6789140484234552836104) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440955))) (node (node (node (lf 1597579) (lf 98959536488459) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 954862082686779444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126458200178882) (lf 1130525561388253192) (lf 126458200178882) (lf 126458200178882)) (node (lf 9224444023324234498250) (lf 7969759133148945661972) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7527046280383705464964) (lf 6715425576528734748700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 981884782781349942) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 1130500274499485732) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 8191183122324250886182) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136348821) (lf 954863182198259752) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930775) (lf 1053959967663112256) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603593) (lf 1103503967650562116) (lf 48934106603593) (lf 48934106603593)) (lf 3211543)) (node (node (lf 86321998758028) (lf 810742499382820908) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126002723126591642) (lf 981901275455766612) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 7674674271766769500168) (lf 1843297) (lf 1843297)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 98965375156276) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 9150566944242804670516) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1103500665357533196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 7010591492808599076886) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 1035913683047809052) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1053944574500143162) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103483074916057126) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8781623053369664536624) (lf 2039929) (lf 2039929))) (node (node (lf 117658348609682) (lf 123151745286184) (lf 117658348609682) (lf 117658348609682)) (node (lf 135802505322647) (lf 1117018059967332416) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 1130534362850115672) (lf 8120901705) (lf 8120901705)) (lf 3195173)) (node (node (lf 14966579351) (lf 981879282807078956) (lf 14966579351) (lf 14966579351)) (node (lf 105015844192414) (lf 1026938371241181270) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 6124985642184786214924) (lf 15369789603) (lf 15369789603)) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 125351036977163) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 7896044233139708969014) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 1130534358286712852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941713) (lf 6789149501329412243482) (lf 1941713) (lf 1941713))) (node (node (lf 11879456905) (lf 1026906485403975708) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1116994970625966138) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 1130514568553513002) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884494345342271550) (lf 8781623064364780814404) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 50029725442067) (lf 981901273039798312) (lf 50029725442067) (lf 50029725442067)) (node (lf 3825655849) (lf 1008923970718318664) (lf 3825655849) (lf 3825655849)) (node (lf 122610245001371) (lf 7674512142180183867400) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 1663171) (lf 1053965466563592288) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 6272631652368769122316) (lf 15906676933) (lf 15906676933)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 98960878862388) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 1130496974085505032) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711999717) (lf 6124994653782087483412) (lf 16711999717) (lf 16711999717))) (node (node (lf 42334217805837) (lf 136348771008632) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 100064014434358) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1130504671874973722) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7969903257133114802212) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 98960878764072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 963886874261880896) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441748119) (lf 1130534360702631992) (lf 119311441748119) (lf 119311441748119)) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 125352782102568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1008918475173527628) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 6494001586253917896712) (lf 123710025195727) (lf 123710025195727)) (lf 3277119))) (node (node (node (lf 873787397950750852) (lf 9328656424) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005875298467) (lf 9150503893848021368884) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1130485979237498892) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444022773874507946) (lf 8191183112428646236180) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253963) (lf 8486313007608072929308) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1026920779055136822) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1103489671851704356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 7010555475006696325162) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087519248530) (lf 1116992771199516712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 1026940568519524416) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1103500669518282826) (lf 6510288983) (lf 6510288983)) (lf 3408153)) (node (node (lf 6375596059) (lf 8412535047308448284716) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321433) (lf 7231979435594699227144) (lf 15101321433) (lf 15101321433)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 837769590141796359) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 1008905281033994292) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538181550126) (lf 8191183113528157863958) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 85770363273244) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1116994970222919738) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1130514568285077542) (lf 5839151171) (lf 5839151171)) (node (lf 16711884985) (lf 7453367412465659838520) (lf 16711884985) (lf 16711884985))) (node (node (lf 1543675913) (lf 136347495432232) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 126452293746752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 6789032397843495747592) (lf 136904298930389) (lf 136904298930389)) (lf 3260711)) (node (node (lf 10604478608) (lf 1053936877918748716) (lf 10604478608) (lf 10604478608)) (node (lf 35738356228145) (lf 8412724223781565628506) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442819) (lf 7010429357724455305228) (lf 15772442819) (lf 15772442819)) (lf 3359067))) (node (node (node (lf 9664798852) (lf 136347495432203) (lf 9664798852) (lf 9664798852)) (node (lf 8633859947400709554314) (lf 8486340043499488362550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 1130496975025029142) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723101360) (lf 7674674281662374150170) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14027202705) (lf 1116978477951549468) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 119852807815232) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 1130525563669954602) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991329)) (node (node (lf 85231410240267290920763402) (lf 116556688949288) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 1117012562409111624) (lf 4362543157) (lf 4362543157)) (node (lf 1126020317460381850) (lf 6124994647185017716744) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211569)) (node (node (lf 12013887651) (lf 1008900882987483180) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 9150639028225121796196) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 981883680853590068) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 1130504670667014152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 7674521155976508391444) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 963856087935942684) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 918834387998048310) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1130522264061280282) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 6789167522324991524902) (lf 1859795) (lf 1859795))) (node (node (lf 5704491029) (lf 1008905279020367912) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 1035944469373550656) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1103500668712976446) (lf 135804250415255) (lf 135804250415255)) (lf 3293453)) (node (node (lf 156132597514260) (lf 136347898544168) (lf 156132597514260) (lf 156132597514260)) (node (lf 1414162721943142426) (lf 9150639015030982262860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099727) (lf 6494019600652427411464) (lf 122610245099727) (lf 122610245099727)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 8456044555) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375714) (lf 8265096207105371308084) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7674755343157132083220) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 7822239228152575868956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1116992771602710582) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1130517866685792292) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 8781623050071129653290) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 1035930175722176552) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 119855223881792) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103500669920936016) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 1302683) (lf 7527109346167288709164) (lf 1302683) (lf 1302683)) (node (lf 96111964126363120197550110) (lf 1117009264277127252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 7969876220142187741192) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 918836587893719098) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1035926878798266420) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1130500273425743892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 7674728322658879438870) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 8634031075386093895708) (lf 3288473609) (lf 3288473609)) (node (lf 35737416572945) (lf 963872583295090746) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 1130522264866586662) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 8781532985775163473976) (lf 2056379) (lf 2056379))) (node (node (lf 5972877321) (lf 123151745351720) (lf 5972877321) (lf 5972877321)) (node (lf 1515577) (lf 981896874993221704) (lf 1515577) (lf 1515577)) (node (lf 136354476007638) (lf 7969624018563054534664) (lf 136354476007638) (lf 136354476007638)) (lf 3522857)) (node (node (lf 15033663632) (lf 954857684640268332) (lf 15033663632) (lf 15033663632)) (node (lf 1597507) (lf 1026940570264436826) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 7969660049559096819724) (lf 195719848542276) (lf 195719848542276)) (lf 3277151))) (node (node (node (lf 9664798852) (lf 112159514787912) (lf 9664798852) (lf 9664798852)) (node (lf 1417261) (lf 100060390490166) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1103489670912180246) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7969741127546529169444) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 94562295316520) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 128649974579264) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1130514568956166192) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 87421711769747) (lf 1117010363385823272) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 123153758814280) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034767) (lf 7010438362724686807048) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 55528894275619) (lf 9150638997438796218412) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 1117019159881777254) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 7010528436916257636364) (lf 1892579) (lf 1892579)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1053941275965259828) (lf 56627600613411) (lf 56627600613411)) (node (lf 14362984642) (lf 1130514566271811592) (lf 14362984642) (lf 14362984642)) (node (lf 1630363545429098538) (lf 6493992585651732906004) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552835717) (lf 7527046286976412385308) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 954863185017077814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827023) (lf 1130494776941264932) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 7231952430489609371686) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 98964502642728) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 981902372551442496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038103) (lf 1103492972534120516) (lf 14967038103) (lf 14967038103)) (lf 3244303)) (node (node (lf 10537361557) (lf 7822230229749414133804) (lf 10537361557) (lf 10537361557)) (node (lf 102816351084699) (lf 8634040113371674230868) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708973726) (lf 7969786148149640167432) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 918828887084204043) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 954862085505450036) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607107) (lf 1103489670241091596) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 6789149499130388987926) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 963856087936139292) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 981886979388473402) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130534359360454692) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 7969849220534656024624) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 112155286831144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1117015860944044096) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1130534362313244752) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 10671579287) (lf 837764097147093036) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 981902374967394390) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 8781623031379431981064) (lf 7181492323) (lf 7181492323)) (lf 3391829))) (node (node (node (lf 1122313) (lf 102263910547514) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 837769590544482358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 8781623039076013375510) (lf 1958125) (lf 1958125))) (node (node (lf 1187981) (lf 1008892086894460956) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 1008908579568877626) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1103483075184492586) (lf 14698569923) (lf 14698569923)) (node (lf 8523735135) (lf 8191291218610912624696) (lf 8523735135) (lf 8523735135))) (node (node (lf 5973155861) (lf 954875276826345512) (lf 5973155861) (lf 5973155861)) (node (lf 66524279136309) (lf 963886874261880904) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 1053962168028708954) (lf 1614019) (lf 1614019)) (node (lf 195719848296484) (lf 7453160222693544607756) (lf 195719848296484) (lf 195719848296484)) (lf 3514795))) (node (node (node (lf 352267) (lf 1053962168901124186) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 981884780365217846) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 1103503964563554326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 7010555471708161441828) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 981879282806915112) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 963882476215304256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 1130525564072607792) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260675)) (node (node (lf 120407060603027) (lf 1117012562409111592) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639529) (lf 1117021358502264904) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 6272586614173472079880) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 55528894341157) (lf 7822239241346715402292) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1103463281693196296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023655) (lf 7010555458514021908492) (lf 2023655) (lf 2023655)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 837768491032854580) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 7969876222341210996748) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 126452293746699) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 1116992771199598646) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7969849213937586257956) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 94566456066088) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1053954470104891456) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215151126) (lf 1103496270263746616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 123153758814248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136351858475188) (lf 954875279644983372) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658228184424395685918) (lf 7231862342004387381256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473723))) (node (node (node (lf 1335443) (lf 98965375057960) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1008905279020531764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 1130534357481406472) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 7010591491709087449108) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046286980976582794) (lf 810733699129049116) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 9150593966940080570422) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 1103483074781839396) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 8781478932684030279718) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 963870381587218472) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 1117010363385823296) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1103512763743715396) (lf 66526426882133) (lf 66526426882133)) (lf 3227927)) (node (node (lf 1302559) (lf 6863008545114027376684) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 9150593983432754987092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 7969822176946659196936) (lf 53332690018385) (lf 53332690018385)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 981883683269722164) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813212455107) (lf 1130525561656688652) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324303) (lf 7231952421693516349462) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 1116978477548437532) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1116994970222854202) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1130504672680280102) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264353848) (lf 7231979461982978293816) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 117659959222418) (lf 125351036977192) (lf 117659959222418) (lf 117659959222418)) (node (lf 135801968320663) (lf 125352782102592) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1130534363252768862) (lf 123709622509781) (lf 123709622509781)) (lf 3162407)) (node (node (lf 14966841503) (lf 1008900880973955116) (lf 14966841503) (lf 14966841503)) (node (lf 105015844126878) (lf 1035945570495938646) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619)) (lf 3359063))) (node (node (node (lf 4899282953) (lf 125353654517824) (lf 4899282953) (lf 4899282953)) (node (lf 102816082649251) (lf 8043618185729653817398) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 1130488178931875862) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941681) (lf 7231889373497756303386) (lf 1941681) (lf 1941681))) (node (node (lf 14026940553) (lf 1035913684658733084) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 112155286896704) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1130517867088445482) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1040505)) (node (node (lf 50031738724379) (lf 1008922871206674472) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136297) (lf 1117010363385823304) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331868874) (lf 7969660047360073564168) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3506477)) (node (node (lf 11476983971) (lf 981879285223211052) (lf 11476983971) (lf 11476983971)) (node (lf 1728707) (lf 1117015861346893920) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 918833285130879028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 1103478674856214536) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040039) (lf 6272568606372032331796) (lf 2040039) (lf 2040039))) (node (node (lf 80999653353768227677749252) (lf 774704900767809564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 7822338321638029361206) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1130507970409906202) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 8191264186018032074788) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 954862082686615592) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 981901273039798336) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054551) (lf 1130511271360757822) (lf 14967054551) (lf 14967054551)) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 126452293746728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 6789149491433807593480) (lf 123710025195679) (lf 123710025195679)) (lf 3309887))) (node (node (node (lf 1089541) (lf 125351036780555) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 918833288486420532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061188648968) (lf 1130488178260787212) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1941739) (lf 7453367392674450538516) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 9150395794262824747036) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1035927978309894198) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 1103492970386636836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 7969786166841337839658) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087049461892) (lf 100064014286888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 1035947767908483136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1130522267282505802) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 4228112407) (lf 819749698637578284) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 1026937271729553492) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 7969849198544423469064) (lf 15101321425) (lf 15101321425)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 837769595577647158) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145828) (lf 9150611980239078457396) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129206375243971) (lf 1130493676355878932) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 7231979443291280621590) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 8043735265026314502172) (lf 1140957193) (lf 1140957193)) (node (lf 26941189365801) (lf 102263037689914) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 1103496269055787046) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 7674728341350577111096) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825393685) (lf 8456241192) (lf 3825393685) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 1117021358502264896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 7231754255613330292744) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309863)) (node (node (lf 123155906789520) (lf 1116987273641459756) (lf 123155906789520) (lf 123155906789520)) (node (lf 4362592305) (lf 9150593986731289870426) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 7231790286609372577804) (lf 15772442787) (lf 15772442787)) (lf 3391835))) (node (node (node (lf 9664798852) (lf 136348770959424) (lf 9664798852) (lf 9664798852)) (node (lf 8633913991695816810634) (lf 8633913996089433210934) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1130500273559961622) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 7969903251635556663322) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 810742494416699432) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 123151745351744) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1130534359763107882) (lf 119311307530437) (lf 119311307530437)) (lf 991297)) (node (node (lf 85232590831888008332066826) (lf 981902372551442472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 119855223881800) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 6272568599774962565128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375413)) (node (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1053967665586847844) (lf 1613893) (lf 1613893)) (node (lf 1612353545167495266) (lf 6789149493632830849036) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1008905279020466228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 1130507969201946632) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 8781325800401094754324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1026906483658653724) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 7896161326730020814902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695947) (lf 1130525562596212762) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 6789194543922755797030) (lf 1859763) (lf 1859763))) (node (node (lf 5704687637) (lf 1026919677798285352) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296319140) (lf 1053958868151468096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038163) (lf 1130522266477199422) (lf 14967038163) (lf 14967038163)) (lf 3326221)) (node (node (lf 156132597514252) (lf 6715425585324827770924) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911276715) (lf 1053954471447314508) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 6789167505832317108232) (lf 122610245099679) (lf 122610245099679)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 810742494416699403) (lf 1409392645) (lf 1409392645)) (node (lf 126456052433063) (lf 8412670159695316156468) (lf 126456052433063) (lf 126456052433063)) (node (lf 50032947060803) (lf 1130500272888872972) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941733) (lf 7969903248337021779988) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 819740902544556060) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 102259413745722) (lf 11879702699) (lf 11879702699)) (node (lf 14027448525) (lf 1103500666968145956) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 7010591507102250238000) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691241495) (lf 1053944574500093992) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 1026943867054456896) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130522267685158992) (lf 6510288981) (lf 6510288981)) (lf 3293467)) (node (node (lf 1302679) (lf 8043618180232095678508) (lf 1302679) (lf 1302679)) (node (lf 96114251527134608856825886) (lf 8412697199984778100822) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 7674755336560062316552) (lf 6913040483) (lf 6913040483)) (lf 3260753))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 9150639001836842729524) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1103483073708097556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 7969876227838769135638) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 954848891365916700) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 8486484160886587736122) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 1130525563401519142) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 7674755362948341383224) (lf 2056429) (lf 2056429))) (node (node (lf 5973155863) (lf 125351037042728) (lf 5973155863) (lf 5973155863)) (node (lf 35737953558581) (lf 1035940071326974024) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354476007636) (lf 6051198663690790535176) (lf 136354476007636) (lf 136354476007636)) (lf 3162411)) (node (node (lf 1335331) (lf 1116987273641525292) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8634112174264247173210) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 8191020978444014092300) (lf 195719848542244) (lf 195719848542244)) (lf 3293535))) (node (node (node (lf 1138699) (lf 8456306699) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 918834384642506806) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 1130514567211335702) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 7010528450110397169700) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 94562832187432) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 136347495497792) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 1130517867491098672) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3219847)) (node (node (lf 102815008792731) (lf 117656200593448) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 1117018059967332424) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 7453160220494521352200) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 29140078370853) (lf 1053936879261270060) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1117021358905032810) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 7231889365801174908940) (lf 15504007335) (lf 15504007335)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 85766202163211) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1116991671687970868) (lf 56628540153895) (lf 56628540153895)) (node (lf 15436726466) (lf 1130517864806744072) (lf 15436726466) (lf 15436726466)) (node (lf 1630361895557480490) (lf 6494001592850987663380) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 7822194192156302082076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 963870384271835190) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 1103475378200330276) (lf 1958095) (lf 1958095)) (node (lf 2007269) (lf 7453313359374526644262) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 837769590141796392) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 1008923970718318656) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1130514570298343492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 10537361549) (lf 8043591158634331406380) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078634) (lf 9150548947436481200212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 7010591485112017682440) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490121))) (node (node (node (lf 4630683653) (lf 1026915279751708683) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 8043744285419708792884) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7969741119849947774998) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 981870486714056732) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1008908577555349562) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 1130496976098770982) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 7453367408067613327408) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 116553870213160) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 123153758814272) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1103503968992739416) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 12819095707) (lf 94562832351276) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 8412724221582542372950) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (lf 3424597))) (node (node (node (lf 2751537157) (lf 4832362507) (lf 2751537157) (lf 2751537157)) (node (lf 102816082665643) (lf 837769591081353270) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1130514567077117972) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 6272631660065350516762) (lf 1958097) (lf 1958097))) (node (node (lf 11879456909) (lf 8486529180390187106332) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1026922978078392378) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1130507971483648042) (lf 14698569875) (lf 14698569875)) (node (lf 8523735103) (lf 7969876249829001691198) (lf 8523735103) (lf 8523735103))) (node (node (lf 5973155849) (lf 981896874993221672) (lf 5973155849) (lf 5973155849)) (node (lf 35737953558569) (lf 1035944469373550664) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558297154224275482) (lf 6789068426640514777096) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1117012562812010586) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 7674521151578461880332) (lf 15369789637) (lf 15369789637)) (lf 3375461))) (node (node (node (lf 614411) (lf 119855223881735) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 1008906378532094006) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027648652) (lf 1130525562327777302) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 7453277329477995986980) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1008900880973791272) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 981896874993221696) (lf 1482805) (lf 1482805)) (node (lf 1098997070629994644) (lf 1130534360165761072) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293443)) (node (node (lf 120409073885339) (lf 119855223881768) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 128651317035080) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 7453178234893030866952) (lf 69825364451407) (lf 69825364451407)) (lf 3473719)) (node (node (lf 88253503491431971867082756) (lf 7896026217641687826484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1130484879457419272) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892519) (lf 7453277316283856453644) (lf 1892519) (lf 1892519)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 8633913994989921583156) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 1103473177297993736) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 7969903243938975268876) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 1117021359777448042) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 100064014368822) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1130500273828397082) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7453367401470543560740) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 819754091852234792) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 1117004865827602496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104422856315822102) (lf 1103500668310323256) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 1035953265466703912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16644513974) (lf 963882478899740748) (lf 16644513974) (lf 16644513974)) (node (lf 105785658223678075989245982) (lf 7969732104954111623176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211583))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1116991671688036404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 1103463281961631756) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 7231952420594004721684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 8043591149838238384156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1008906380545622070) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130504672546062372) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 7969849215037097885734) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 981884780365135912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 117656200593472) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 1130534361507938372) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 2080595991) (lf 819749694476828716) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1008922873220038740) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 8191183105831576469512) (lf 6510338129) (lf 6510338129)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1026919677798285323) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8412724202890844700724) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 7674674279463350894614) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 85770363207708) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 102263037624378) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1130507971215212582) (lf 6107603027) (lf 6107603027)) (node (lf 16712130777) (lf 7674701319752812838968) (lf 16712130777) (lf 16712130777))) (node (node (lf 117659959279767) (lf 126450682822696) (lf 117659959279767) (lf 117659959279767)) (node (lf 7010591510958326464662) (lf 1053968763756265536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 5460866824533992112136) (lf 136903762043093) (lf 136903762043093)) (lf 3211559)) (node (node (lf 15100797085) (lf 1026915279751872556) (lf 15100797085) (lf 15100797085)) (node (lf 105015575691422) (lf 1053959969005453398) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363)) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 126450682822667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 8264979114614571089974) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 1130493676490096662) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906513073) (lf 7969759136447480545306) (lf 15906513073) (lf 15906513073))) (node (node (lf 1450129) (lf 9150638988642703196188) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 116553870278720) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 1103500667370799146) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1040481)) (node (node (lf 50031738740763) (lf 1026937269984591912) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639543) (lf 117656200593480) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331868826) (lf 8781316786604770230280) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522861)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 1859779) (lf 8634112179761805312100) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 7010501415318493364236) (lf 15369543845) (lf 15369543845)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 1026919682631049378) (lf 954862082686713908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 1130500272620437512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040037) (lf 7010438369321756573716) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 810733698323644444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 7896125297933001785398) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712335) (lf 1130514567479771162) (lf 1712335) (lf 1712335)) (node (lf 2056403) (lf 7969930278730879074340) (lf 2056403) (lf 2056403))) (node (node (lf 3556941843) (lf 963869282075574312) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740181) (lf 1008922871206674496) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 1130514569895690302) (lf 16577667287) (lf 16577667287)) (lf 3244301)) (node (node (lf 1286173) (lf 1117021358502264872) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 9150611993433217990732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 7231871349203642138632) (lf 123710025162959) (lf 123710025162959)) (lf 3350935))) (node (node (node (lf 872488965) (lf 128649974317067) (lf 872488965) (lf 872488965)) (node (lf 100067236438178) (lf 7896161325630509187124) (lf 100067236438178) (lf 100067236438178)) (node (lf 1477229061658451976) (lf 1130493675819008012) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906726117) (lf 7674728321559367811092) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 810733703289798684) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 9150639002936354357302) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 1130514568150859812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800631) (lf 7969849217236121141290) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248516) (lf 102258876825640) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 1053962166686400576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 1130525565817438282) (lf 8120901719) (lf 8120901719)) (lf 3195163)) (node (node (lf 6375596055) (lf 837764092986343468) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1035944470984310868) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272273) (lf 7453367386077380771848) (lf 15101272273) (lf 15101272273)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 100059853537291) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 1026919679543509044) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129207314768067) (lf 1130494775867523092) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7969849206241004863510) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 8412670146501176623132) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 8043699252721969889338) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1130517866820010022) (lf 14698586323) (lf 14698586323)) (node (lf 2056427) (lf 7969876246530466807864) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 112155286896680) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651826838) (lf 128651317035072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 7453115184498247565320) (lf 123159866687700) (lf 123159866687700)) (lf 3408169)) (node (node (lf 15033680028) (lf 94566456229932) (lf 15033680028) (lf 15033680028)) (node (lf 4362543153) (lf 1008926171754922074) (lf 4362543153) (lf 4362543153)) (node (lf 8634112179769926238370) (lf 7453151215494289850380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987))) (node (node (node (lf 1122436) (lf 8456241159) (lf 1122436) (lf 1122436)) (node (lf 8633913990596238000266) (lf 9150422830154240180278) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 1103483073842315286) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 819749693805658152) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 125351037042752) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 1130507971886301232) (lf 119311307530389) (lf 119311307530389)) (lf 794689)) (node (node (lf 85232590957989897477251082) (lf 1008923970718318632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 1053965465221333064) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 1026915281496997932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1117018060370149476) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 7453232280287582666764) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 1026919677798383668) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503909059) (lf 1103489669972656136) (lf 15503909059) (lf 15503909059)) (node (lf 58830516477995) (lf 7453178241490100633620) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293049477) (lf 85770363011100) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8412670160794827784246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1130534358689366042) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7969786164642314584102) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1035926877187244072) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 1117009263874179136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134423) (lf 1130525565012131902) (lf 14430134423) (lf 14430134423)) (lf 3162383)) (node (node (lf 1279038238836817932) (lf 810742495222071340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 1117004866230616140) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 7969759126551875895304) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 837764092583575559) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652258) (lf 8486457135990288580660) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979623499) (lf 1103483073171226636) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 8781623037976501747732) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 85766739329052) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 954865381221597242) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 1130525563267301412) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 7231952435987167510576) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838725143) (lf 102263037575208) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091735) (lf 1035951066443415616) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1130525566220091472) (lf 66526426865737) (lf 66526426865737)) (lf 3326235)) (node (node (lf 1564831) (lf 8486340038001930223660) (lf 1564831) (lf 1564831)) (node (lf 96114251527134608588390430) (lf 8634058128869695373398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 7969903241739952013320) (lf 7181475939) (lf 7181475939)) (lf 3342673))) (node (node (node (lf 188423) (lf 1053944576715079738) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1053941277307781172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1130504671472320532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 7674755344256643710998) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 981870489130188828) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 8634058113476532584506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 1130534359494672422) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 7969903268128231079992) (lf 2007277) (lf 2007277))) (node (node (lf 3825377289) (lf 136347495497768) (lf 3825377289) (lf 3825377289)) (node (lf 31339772813353) (lf 1053954470104891464) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 2617548835) (lf 94566456295468) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 1035947769519194202) (lf 5570650179) (lf 5570650179)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 106507) (lf 1026932871938015243) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 954863182198341686) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 1130517865746268182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 7969759141945038684196) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 954857684640038952) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 8456306752) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 1103500667773452336) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227907)) (node (node (lf 120407194837147) (lf 1026940568519524392) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 125352782102600) (lf 66524816023593) (lf 66524816023593)) (node (lf 69825498701911) (lf 7674521149379438624776) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 55528357437477) (lf 1116987274044571692) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530236715013) (lf 1103458883646619656) (lf 55530236715013) (lf 55530236715013)) (node (lf 1958119) (lf 7453250294686092181516) (lf 1958119) (lf 1958119)) (lf 3260783)))) (node (node (node (node (lf 1204363) (lf 85770362912779) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 98964502741044) (lf 56628540137507) (lf 56628540137507)) (node (lf 15436792002) (lf 1103500665089097736) (lf 15436792002) (lf 15436792002)) (node (lf 130307900137643) (lf 6789149498030877360148) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8265123229802647207990) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1130496975964553252) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7674674288259443916838) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 100059853537320) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1026938369496236096) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1103496271069052996) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 86322065875085) (lf 8264952087519248678956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 963886876946251860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926440472734) (lf 7231952413996934955016) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 963869284760207412) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1103496267310956556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 7969759134248457289750) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 1008892084880932892) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1026922976333267002) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 1103478676869480486) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 7969876242132420296752) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 117653516058664) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 1035953265466703936) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1130525566756962392) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 14966579355) (lf 918828887084367916) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 9150593984532266614870) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772459235) (lf 5682263784414951669772) (lf 15772459235) (lf 15772459235)) (lf 3473749))) (node (node (node (lf 2751602697) (lf 119856096297024) (lf 2751602697) (lf 2751602697)) (node (lf 102815948431523) (lf 7527109351664846848054) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1130517865612050452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958065) (lf 7453223280784909303834) (lf 1958065) (lf 1958065))) (node (node (lf 14026940557) (lf 8634103132980131954716) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1035930177333149754) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 1103489672254357546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523604031) (lf 7969903274725300846660) (lf 8523604031) (lf 8523604031))) (node (node (lf 1261056277933621256) (lf 1026932871938015272) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362543159) (lf 1117009263874179144) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154224209946) (lf 7010429355525432049672) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375405)) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 9150612004428334268512) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 6272586616372495335436) (lf 15369789605) (lf 15369789605)) (lf 3391845))) (node (node (node (lf 1155211) (lf 119856096591962) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458380) (lf 1026920777310011446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7969786163542802956324) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1035922479140667432) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1008918473160097856) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1103486374658949176) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 102815008776339) (lf 1026943867054456872) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416630964) (lf 136347898544200) (lf 12416630964) (lf 12416630964)) (node (lf 69825364451359) (lf 6125057697579801018376) (lf 69825364451359) (lf 69825364451359)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 8043600170231632674868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1130485978969063432) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 7231952416195958210572) (lf 16040911075) (lf 16040911075)) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 9150422829054728552500) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1130494775062216712) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 8781623033578455236620) (lf 1892581) (lf 1892581))) (node (node (lf 24740152582149) (lf 136347898544139) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577771) (lf 918834384642572342) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1103483074110750746) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7969876235535350530084) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 98960341893160) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 112158642372672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384979) (lf 1130522266074546232) (lf 14564384979) (lf 14564384979)) (lf 3326217)) (node (node (lf 8043618172539944263818) (lf 1117018059967332392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644513972) (lf 981896877409255500) (lf 16644513972) (lf 16644513972)) (node (lf 123710025195735) (lf 8781388844198808289288) (lf 123710025195735) (lf 123710025195735)) (lf 3244351))) (node (node (node (lf 1597603) (lf 4295294987) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 98964502806580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 7674674278363839266836) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253969) (lf 8412526031313100505116) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 9150611981338590085174) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 1130507971080994852) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 8781623047872106397734) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 1026920777309929512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1008926169741606976) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1130517869235929162) (lf 53332287348809) (lf 53332287348809)) (lf 3293463)) (node (node (lf 4228112411) (lf 8043600165833586163756) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8486529211176512684116) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 8781478916191355863048) (lf 123710025179345) (lf 123710025179345)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 1053941275965161483) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 9150593965840568942644) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 1130488178797658132) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503584176538449985582) (lf 7969822184643240591382) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837191354318986) (lf 1116978477548503068) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8781505959783715651750) (lf 981886979388538938) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1103489671985922086) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 7969849224932702535736) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870386419851410) (lf 128649974513704) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 1117019159478976576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 6272523563778688778248) (lf 136904298930391) (lf 136904298930391)) (lf 3227943)) (node (node (lf 15100780689) (lf 1035922479140831276) (lf 15100780689) (lf 15100780689)) (node (lf 860289795624386718) (lf 1117010363788755030) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 6789068428839538032652) (lf 15504007331) (lf 15504007331)) (lf 3424599))) (node (node (node (lf 9664798852) (lf 128652189450304) (lf 9664798852) (lf 9664798852)) (node (lf 6862972516324592599178) (lf 8412553067204515938358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712305) (lf 7231952423892539605018) (lf 1712305) (lf 1712305))) (node (node (lf 1712273) (lf 1053928083168247836) (lf 1712273) (lf 1712273)) (node (lf 12282405043) (lf 117653516124224) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1130522265135022122) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1040449)) (node (node (lf 50031738707987) (lf 1117009263874179112) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953542185) (lf 1053962166686400584) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967331803290) (lf 6051207670890045292552) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178801)) (node (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1035953267077333092) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7453223273088327909388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 963869282075672628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1103483072902791176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644882660) (lf 7453160227091591118868) (lf 16644882660) (lf 16644882660))) (node (node (lf 81000834017446539126980612) (lf 954848888546983964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8412634131997808754742) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1130517866014703642) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 8781623046772594769956) (lf 2056371) (lf 2056371))) (node (node (lf 3557007381) (lf 981883680853491752) (lf 3557007381) (lf 3557007381)) (node (lf 99517816152213) (lf 1026937269984591936) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384919) (lf 1130517868430622782) (lf 14564384919) (lf 14564384919)) (lf 3260685)) (node (node (lf 15944730714125) (lf 128651317035048) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 1026932873683042380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 7969741112153366380552) (lf 123710025162911) (lf 123710025162911)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 136348770959400) (lf 2483101701) (lf 2483101701)) (node (lf 126455515504802) (lf 8043735278220454035508) (lf 126455515504802) (lf 126455515504802)) (node (lf 12101460473106039078920) (lf 1130494775330652172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726093) (lf 7969876226739257507860) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 819740898383806492) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1053942376819408950) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 1103496268921569316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 7969903260431649685546) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 981886979388424232) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1117012562409111616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 1130534361910591562) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 6375858207) (lf 837764093523214380) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 1053958869493825620) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 7674728314962298044424) (lf 123709958062288) (lf 123709958062288)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 100064014286859) (lf 13221666949) (lf 13221666949)) (node (lf 10920724719606218129416) (lf 8634112153373526245428) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8043708269824413548682) (lf 1130496974890811412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 7453367393773962166294) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 8486457122796149047324) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 954865384040333370) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916739) (lf 1103500667102363686) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 8191237175415384080440) (lf 2056411) (lf 2056411))) (node (node (lf 3825393673) (lf 116553870278696) (lf 3825393673) (lf 3825393673)) (node (lf 9076653868811560468630) (lf 136347898544192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 7674476113383164837896) (lf 136354006221012) (lf 136354006221012)) (lf 3457321)) (node (node (lf 15033680016) (lf 918828887084433452) (lf 15033680016) (lf 15033680016)) (node (lf 1441187619047669808) (lf 9150612001129799385178) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 1179785) (lf 8456241163) (lf 1179785) (lf 1179785)) (node (lf 8633913991695749628042) (lf 837769594705231926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 1130507970141470742) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 6789149506826970382372) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 837764092583575592) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 126450682888256) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1035945568885194792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279119913) (lf 1117015860944044104) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034775) (lf 6789077433839769534472) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 1351717) (lf 8634112148975479734316) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9150639029324633423974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353544697692198) (lf 6494019602851450667020) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1035926877187342388) (lf 1368103) (lf 1368103)) (node (lf 15503909071) (lf 1130511267736879112) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545429098570) (lf 6125057704176870785044) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479093893) (lf 6641602571436743295004) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 8634031089679745056822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1103473179177041956) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 7010591501604692099110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 1116991671687872552) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 116556688949312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716439) (lf 1130534361105285182) (lf 16577716439) (lf 16577716439)) (lf 3211535)) (node (node (lf 156132597465100) (lf 810742495758942252) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015911211163) (lf 8265105231896812109908) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 6789194527430081380360) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 94562295316491) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 9150539922645040398388) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1130507969470382092) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 7969732112650693017622) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 954848888547180572) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 963872580610555962) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 1103512761596231716) (lf 15101206733) (lf 15101206733)) (node (lf 16712130775) (lf 7969822198936891752496) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 4832362536) (lf 5838921751) (lf 5838921751)) (node (lf 135802505339063) (lf 1053965465221333056) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 1103512764549021776) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 1826975) (lf 8633913990591875072044) (lf 1826975) (lf 1826975)) (node (lf 96114251522628260181950494) (lf 9150566962934502342742) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806339) (lf 8191327221019652587528) (lf 6778806339) (lf 6778806339)) (lf 3375445))) (node (node (node (lf 319495) (lf 1116994971498381370) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1116991672091082804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1130507970007253012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 7969903249436533407766) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 9150593952646429409308) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 981886981804605498) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 1130500274902138922) (lf 14430134419) (lf 14430134419)) (node (lf 16779215084) (lf 7969930289725995352120) (lf 16779215084) (lf 16779215084))) (node (node (lf 5972860937) (lf 8456306728) (lf 5972860937) (lf 5972860937)) (node (lf 3825655861) (lf 112158642372680) (lf 3825655861) (lf 3825655861)) (node (lf 52232909840411) (lf 6272559592575707807752) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 2885984291) (lf 8043699245025388494892) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 9150639022727563657306) (lf 6644392003) (lf 6644392003)) (node (lf 1603336999258325028) (lf 7231799293808627335180) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342687))) (node (node (node (lf 221195) (lf 1053954470104891403) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 963870381587300406) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 1103500666028621846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1666396739890462770) (lf 6789194542823244169252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 963864884028997672) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 954875276826345536) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1130522265537675312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3252619)) (node (node (lf 102814874558611) (lf 1053962166686400552) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 126452293746760) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938767) (lf 8781325793804024987656) (lf 52232909938767) (lf 52232909938767)) (lf 3408183)) (node (node (lf 55528894308389) (lf 819754092523339828) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 1130480481410842632) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 7969759128750899150860) (lf 16040911015) (lf 16040911015)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 94560953106443) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918833285130944564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15436792014) (lf 1130522262853320712) (lf 15436792014) (lf 15436792014)) (node (lf 131407411765419) (lf 7231889370199221420052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7526974222789667537028) (lf 9150359765465805717532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 8634058111277509328950) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1103478676735262756) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 7969822193439333613606) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 918834384642424872) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 1035945568885194816) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 1103500669115629636) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 10537312397) (lf 9150395803058917769260) (lf 10537312397) (lf 10537312397)) (node (lf 1126004372998013082) (lf 9150566961834990714964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1004422578034032798) (lf 7453313342881852227592) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 94566456066059) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8412697181293080428596) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1130517865075179532) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 7969786155846221561878) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1026906483658850332) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1035930175722225722) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1130500274633703462) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 7969903263730184568880) (lf 16577650871) (lf 16577650871))) (node (node (lf 100066162565266) (lf 119852807749672) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642742935) (lf 1053967664244621376) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1103512765085892696) (lf 8120967257) (lf 8120967257)) (lf 3178789)) (node (node (lf 12819095703) (lf 954857684640202796) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192430) (lf 1008923972731666518) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 6051198665889813790732) (lf 15369789635) (lf 15369789635)) (lf 3490133))) (node (node (node (lf 4899086345) (lf 123151745286155) (lf 4899086345) (lf 4899086345)) (node (lf 129204227498147) (lf 7822257256844736544822) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1103500665894404116) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 7969732114849716273178) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187977) (lf 9150611967044938924060) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 1053944575842664506) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130511270018580522) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 7969930296323065118788) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 112158642372648) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 116556688949320) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558295504352788506) (lf 7453151213295266594824) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440941)) (node (node (lf 12013838499) (lf 8634058105779951190060) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1026943868799320160) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 7453178237092054122508) (lf 125909316706469) (lf 125909316706469)) (lf 3424613))) (node (node (node (lf 1269899) (lf 123153758814219) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 1035927976698970166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1130493676758532122) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7010591500505180471332) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1053936877918584872) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1026932871938015296) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1130507972423172152) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 120409073901723) (lf 1035951066443415592) (lf 120409073901723) (lf 120409073901723)) (node (lf 136351858475188) (lf 8486457149184428113996) (lf 136351858475188) (lf 136351858475188)) (node (lf 105784551419033653416149022) (lf 6493992579054663139336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803)) (node (node (lf 99517413499043) (lf 8412535051706494795828) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 1130488177992351752) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 7453313345080875483148) (lf 15504007335) (lf 15504007335)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p32192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c3668f30a0832d2c81fc6e3169940f603d86cf1fd2320c05887170e321bcc37b872d0e4605ac09c855709fa167c674502d9f5a40b23b4cfad03763e0407c8c4f1f8606341528fdd186200cc045870b0ed20b52616c273185940ee409870aa0733e5416a50378a1e16ba81ad0171a6940ce80b8c429f5f19dc7d787da8db31b645ec503180920272817c07b205a015c0df901719d21b440d480b10e321bdc1df8747063a0892816c0c901a20334604902b9f4e30c27c5c27100f6015c36887170e321bcc37b872d0f3e1d1c1128221063a00340088f8b078e05ac21d80bd031a116404480a3186140a640987549fef3fdc3a350178932405a813ccc91832406c0688f2ea04b1c544088708a047033413c82d480d301a4810c03f008206827d5c48b1f551bfe05886ff0e3d407e38c80b0a03b074c137501b83b208827d5c07d0d9e1b347d55019833e072280bc6cf202140567c082bd004609ba809c2bd04dd404628c859ea01f1b3c3668487201b3cc46784f9980fe3e62805c0eb01e23eec64150099e623232803c0df1f614016385876990261da2801c6d30d9e3fca800c04100cd3ffe0208f029ffb020c24580c69ff720143914ff98e463fde40287189feb1b441e14ff39dee19a27f8cff1192606b46314ff1834a06a463d4fef80ee01e46414fed81aa034460d4feb85823ed27f4cc83034a31a27c8c07d033e3e427f3c2c1066608b27f2c7f70e613f860da80c69fab1b3447f89030c8223f2684c6d10d9a3f821e0c6d30da21b341e08fd500fa34247e782c11f8e0a547f0c1e304dd3f7e3688333077d3f3e6848cb91faa3f3c66a8fdf04763f827efcd0907821b4c3688fdf03463f1c14a8fe3857a0f0a7efcfdf1f8e33ea7f0cfa718453f7e6848cb919aa07547ea807d07821b4c36886cd05920a5415e826f0032008c7dd8c9500ee3f7c7ed80d501a234e477a8c229fbf0af47ea807d1f9e11f47c780c70386350a7edc2a100ae1b4405887190dee0efc3a3831d043d34260da8d089f271b3c7c98f971a723e3c10a4fd985820d2a684cf791faa3f646118fcf0392067c6308fdb1a12052419a8c7c9fbb066c7e14fdb8392067c0aa8c609fb33f540248fcf00cd3f5e40887429fab0f047e9cfc71f393f46409872c9f3b1b4c36886cd052e0a6c04082bd1f393f3e3688fcd816a02dc1e14fb785363e760ee826e87833eb467583c11f8e33ec13a8c4501b23eb46758fc719f60f0413a8c4500fa09cc65c80491f3a342404e819f18c201240aa8fb68ddf1bbc3d684aa9f971cb47e4c8130e2d3f1e0da86d11f8b0adc1e14fc38da21b3c7e0c07f030d3e767ce8fb49f7f02d416e4fbd81ae019a7ddc1bb1f013e763688f9d077d3ee607b813e9f3b02dc05e8fad19d60f0415b8cfb04e632e413a8c450092027419a8c7d0092067c7ce4fb780ce308a3a4c7250fee1d227cecf9d18c13ed63688fb3836a0f0a1e0c1b50da20f0c7d480b705820adc66a83c119f53ec602180669f5f20643ff4fad8da21b347d0c0811f413eae23484529e2b020c78a46fd8dfa1d2a7d4c9030dce23c27d3c03f00cd1fbe40a87ee9f4b0cd409f4fa38e9602c437e871c9f331b443678f989f430af413542159dee350a106c20d003208527cfc6d1066a0efa7cec1491e06308a7cdc1d9043d3e6607f818a9f2f0b4c7cac0b10ece204438a4f938d9e1b3406a82d30ece1bbc38a80b108fe3e327c8c04701393e3e36786cd090a3e367988d2e9f171b4405a80b7078d3e260ed822c9f0f0b047c2c1db045d3e0e0228ef49f031b443678f7f80fe062a7bec68d0d06106c20e84990a353dee1ec8ef9083612642d74f798da20efa1e0c23f00de308a1dfc3c101820efa7bbc6d10d9a0b1432b8f7581860f0a7b2cf650ef93dce34e85450d953dc60f281e70d2d1db640a876c9edb1a7c7b64f6f8d5e14027b6c2e706293dae78e80289ed301241074f678d32132c2a2812109e91dd640c87749ecb20643b54f63898a138a196c13706593d8639c87bb90161eea7a6cf4d13893d7e2478f5d81ce031a7adc04d041d3d663db87c990321f227abc0e505b93d562808f538f6e1f0e40c87c29ea3043c1814f4f8da20e741cf82f504d13d3637389ec9e933d2434b4f4b898e156a7a4c023004a17327a3c6b30a523d1609b85029e870af41334f41857609a279fc5211e7b130c2704f3b802e00942054f399c0609e475e4f3783be07741d04f35873a0e8404081dd057a09a2799c5190a260422227c3e1089d3cc6041849307c2115a797c2d51e5b1d0c408876687431b441d04f2b8172030c0e54f2988361aec20c4f2789263c9620d8f238be217e434b4f2185d20c4a78fc0bf00513c760ef81e10d2d3c6e35d849308353c6624984189e2f020c3668c211e2b125422b4f138d92154a788c0df1e1f06cc0e44f0d893a031a785c6850d22146a784c1b70b2d3c1e23f84ac9e0b037c0d981ca9e07037c0354f018aaa3bdc77d41d181ee049a0e6c1d1016a073277fc6cd0da22b7a77ec0e100d5113e0418493089d3bee60c855718413be6246859987b2106a2cac5990186165277bc1b70b56123c2cd4ef581c601a2779c48d08313bc6104820100513bbe40487dd902a1f72776c68d0cfe3bae31e86d69dd310d42af48179032205a773c10703093b9626784d100513b8e2b784c70ab1) (ReplayFast.packedGroup 6 0x74c6158c831fde032c0168257011641f63ad87118faa1c42835c77902b60544644833918c528160698a04a06331fc800c0db051e0b72502c667191d234603e80db051e40c217fd00105fe31fc468900717fd234617f8c7f0ef241ec029810b0292018c02e815718c6324419a81b30672322c64082ad047e321407281cf039216a42d681a11926323c03e828f009206bc24082dd01420acc22c84ab1fde1bfe37f87b485ff1de483d8a0505fe32244688bff0476320419c814918c52346085867b0d9a1a3483588d109f201b6022806ca0d706848108fbc940b19ec085868f03de0c643bc86cd0da2281452a8a1920020ea41c38c8b066a318c0a686c91921415e0f182bb04dd2346087811311a14006644815517fe3de606f806e9ecb0ad41164bef8ffa1d3a5f2c06316f52b067ff8bfe949f02d4800485581ee1e060d9813e8ef31de477f8ac08ef31b34368877914d621543c08f7906fa33fa42ac7790cf61a3c7bc90771916215462b907d0631215636886cd10aa415a3bcc6cd20d62a0483586cd0da20b943bc81ef077e293c1a88be51eca28625f2ca4f20ee0c4483f4a4f8f0233fa3e5c1b51f8e19ec34789df1f763f7418a8023002e3e74105407380e632fa3bcd06b0cf61a3c3bc87cb0631219e2fd82328f971b3436883bf10ce415c64547798ef21e061b0907a8efb20543e54779a1061ab4172907b0d9a1b8c527838f0efa1e0440c880b0ed61de4180832b03ee086c5f28be90c0e2fba5f2c6cd0c1618345f24a4fa1061b8c3668a530d5a0b9483d86cd071e1e0440587790656086c3058a4ea10741ac3668b4ca0ff315c83ed07d0292010c60950578d9e1b4482b506ba0d61b441df907b06e633fc83b812f19161a0c366868d070a41fc2b681370dce2f1428d854721031bb45f0507f80fe1b3c3688d15037a062c00b80f918ae41f60a48f03182541ae366906aa0f71b3483a898ea0f31c74058507799163e6463750758dce251a3dcc8150f7141ce1718302a0e30b8c1c7506d81c24002834c26f19b53bfe36686d120da41a477f4ac18d9a1b448368ac0a03b015c36686d11f36087c80e8c82a0df3204645868f0d061b343688c63069e0c9c535906d8d9a41b41d383af169941b63668aaf07522a02835c6e7155d41a61d58a6aa0cf1b4c832c4b70cd1418e1718300a0c334342438d16a0b701fc36686d104da09ac01180c11f01415e0d880f9031541460d88fdca08b2d347fac6eb17e53e660dc8f989f4b01fc36786d101f206740c44f9181b23e4201dc0a9078200ec48190511f4932666418613191900ee7f58c991fd600ec6618237047e32948038c10993308f412182491932401c6034efb9df62ffa7edc2c51fe93f560b2857d19253e96371890080770b2401d80a900e53e7e19a83c693bf03e47dd4769837e3e923abc2c50542015c36681d91fb611f432b85e91e5e406a01dc03b01530b147da403b859e068c01d80a91f021bd600b8f028153068c781902101be0722053c2e31ec900ee16780a903460a8402b8fad0d9e1b3436880a713be23fc4db89f3047e413c0b2857d18122ffc0ec8f8104ae008c00b802501d603e43ab820f1e2e2fec40285e518321bd460b83d30076004a053c2cf0152029c1e08fad1f3e3ed405e80c51faa3fa4604823f0ed13f56150821700ae1b3c3668613208a08fc7ea85e9204f3cc4813504583461b3c3668bfd1832069422b8bff004a3e02167c2c9059d40f612b902d81623f243aa475390221d4a64ec6eb139930b664e8c2d18613c06071806e8def1b3c3668f3119c10b4602b82a501621c6437b874705a10b3e03982cf07811bce04082bd0da21b3413781d31fb50b4636890571f350b3e8228f9f054a1b4436786cd036a3ed405b80bd018a0af41df81c9063a063481e82cf1f3a026c7ee84530de640b40688fed18122ffc7808613165a0b444bb502d9fde40b2379cfef191a31cc60c80f101a21bca81ec6cf0906121c24490431a4e3bdc69642cf8d9e1b3479886d1077e0c747da82bd00ae0a941678c1919c2034411f807901623fdc7cd500b900a1d1a167c18d0da20efc18e8fb5057a03140da8f9f00ae0a9403d90611fba402c30982cf205b416c11f8bfd17fe03c437942cf8d9e1b340688fed17fe3c044bb82cf13bd1bce02b86cf0162416c7fc8717047e13f43798bff0b3e1cb477d816aa01731a4805902d2079418603d818d036a015c152905d01621c5c38c86f30dee1d543a3906118d2402c81e819920bd418603d8057054a07647cd8613047e095c13a8bf6a0bf31a462781491811417606880cd17ed416e7f7805701621c6437b87471f3631a4805903d19c141463058fd4a09f08dc11f8c02993b09e413a8c9ca08b06d406f81c900ce408400b8f808e0b201438250158d9e1b347988c1880e73e7c7f58073209e1b4c3678c67208a06b482840738da21b34039807700f2320465d81bb2029413e064904ea08b3fac63390450782415415286d30da21b3c0da8fb5016e03141df831d1ff213f42cf81cf19a613fc66885ad0cd141663098cc8a0af0c741df50558d9e1b3424390539e623322828cff319a53fe602a80b11ff204e2827c0d1019a301c7d38c2ea08b03ac0789044a09b03540584f6586023d941c7504b90321df2824c0e70b5a073a823c3db08f541167dd8c80a087)) (q (ReplayFast.packedGroup 6 0xabc8448cdb1a2e09bc83f8027186e197c22b8d0f08ee343422e855712b50c9683480f100ee068c06180530d9e1b341928d0f01a6120405887170e32204c40286f10e5a1e7c3a382210bd23cc4686855702d6063419483d108350ca605a80bb00a6004c21d802b005a116404f8c36864b247c1918cff06520c9483480f1025e014c1ea82210e961f548218d0d090a155c1e743d5818619ec341868d0bd23be420f851b0b5a1b240e68f130702048427c43cf80ee068c029871d0df61ccc058816b01a2063485383cf00261e3c1ea83d7153b2054400c8010ced247e83480f100ee068c02986cf0d9a247c10f874b0faa1c74393813902a2344c7988d0d090a155c0588aa101a615d468785ad1539247e06180c101761b3c36986cd0da20a8415382af19da336c68b826f20fe009c61b865f08ae343c23b8d0d08ba247a84ac0c11f6940c67da8d148ae3414c09781b10d1e1a0c1d28327069e15c442781b71dfe40c2388c077055a030405d80530d9a1b441c5816319d209bc135907f03a609c4621821f019600b404587110e9540c6368892b205b0ea448d4eff80ee0ab40d180b50182014c11f823b19f232d416e8c4b20021974138866719d2310c6a18d3503b20e2c0658483205a0952427c1b7192515c677f8327212a0ab40d880c301821b342b8884f0dbe3254459c5f50cad213e0d881a3018202ec02986cf0da61b3442790a909fe15bc2bb8c91154a3cc445985ad191a02c421a87191522201423b874720624072854c84f0362068c02986cf0da61b347988c8d090a10d454888b301623fe438c800d100a1d1c10f8227206217a423c8ef908ed22ce36686cf1e6206c406080d10196034c6428c2b191e41fc64c865f192915c684a81a300ee03c452d83a902c622cc0e28aa50ade15c47fc805f1511296e078807703461b44537857b0af23fe402f8a5aa0a704bc0d880c10d9e1a3c34186cd19023ed40db834f198a334c8549053215b1b3c3689095074e0eac56b50a9836e334c060812f1f6a33143478683069e06c464080c301761b3c36686d1215232ec137802708ae33242ab90ab8d9e1b4453c8b31075e2ae2854c1b719a603047da8cc50362320436786cd0da20e2c55c90538aae414a853c0b5017600ac0168031186e429c6855069818202ec36686d103a6076483450a788de027a852cceb189632e2818c1b1018208fc11d90311909428e154829f19d9428606180c10d9a121c84b8d42a13f184c696509d856233aa84dc0c30182426636690978bee195a7c7c4891f1d3fde7fb8224a12b1b3c3688aa10752298a849c0b1076a1c6c848c7f70f11423e6258cdb0186030405d86cf0da61b34800865d0cce345c3098d0d08a6411c22b508da0fe30a2845c6cf0d9a12147988c72a11333b41938c6a9f93004c0588fc90de11e2e38e82550eb71f543ad43b183b21e2c1d883b507161b7c32e8c948f171b343c3878b100a1f543a3871d044e02c42f484891f1e0ae432b5087a10e3252625c1dd1895421e1c58cea98a305246284793900a1e4a842c1dd052d420e1598cbaa0ff01f436686d1050a09aa83dd025016141ae38b80b09f970e2c0588fcb02d1411666b838b19d93f9e0408ac098971b343688081050609b2623c1db1fcd2de6382870c8f970e2c12a474f8ade2f7a0c3c07904a9029e0c3874f0ef2016c05390451f3201fc34786830da61b340d88fdd1fa60d3c5608297056a08bc30586e316f11d3e0c3805b00fe06c47c08fdd0046415a0c3c05b1f32311c3a78c6500fe1b3c36881b1030e0664625474f814e016c03f87790cf61b3c34786cd0da21d3c822820b0f9606c40c38199062a0dec5bc50459f321a3c341802303b63eec1a747cb8dc6029a3a7c07f0d9e1b4400b81b10315029e02d807f0ef219ec367868f0d9a1b440d881870332029c52a831506f64112053c05b03623e040118fdd0d9a1b4456f8c471f3201fc83d87790d1e1a0c17d906b13e6415c05387cb0691029e171868f0d061b4c1a880a706020e943b7834f0ffa085c560874f052e0b24125506b83623e0400b802300fe1b3c368818703323e64138820b18ca312e0a48c4a988f41ec0f7805b00fe19ec367868f0d9a1b440d881871f023f740cc80230632311c0f9905713e61b9c4e450578da61b34368829b05323226159826e988f1b345f2ca550dce28625bcc6e716952b0636686d120ad1dfe40a877e85ff1fdc3ac405b85fe311c560805b190a1de483d8249047e3224640833918c641ac83d805b190a092464486cd0d922f9436686e300c62de2837cc6320d70544648405b85fe311c8368bff05fe311c3bc907b20d641fc7e3805b20de1a3c3418347190208ec63f83110d920e1a837c77920f61b3419c8c890c970dcc578405ba0f641ac7e3805b00ba322c83f805305fe311c83782b501ca0b74138864b039e07242d085ad0b5206340cf8c8f192630ac24084af00ea022c684c7b50f1a1c4a325cc63035602ec0db8d091926320c7f782a90ef20c7436786cd1e62323424280b10e2e1c6438e8813100a1f543aa879f0e461fe412b81d3002200341178441027217a430185790c96325283fc06320f541ae7e38c9105fe311c3bc907b0cf61a3c341868d191641ac1a38c8120de08ec15680f718fe0c44026812b024a13cc0c685e5041a0844138828f0506) (ReplayFast.packedGroup 6 0x34c433829d01621c6c3fb8789216e338481b8d0d05820adc85cccc919e208fc1685037816e1b4c81b82b50cd140de2ab90371a5d42de7c780770352349c0698053053a02c438a88110ece02f415e8ac1056634346648cf1047e42e2433c5571a4e034c65a8d2f1f1e06a403b805310ce1c4467082ab216702c438d87f70f12017c36890b7055606a4368838b0dbe21641d980c701ca0f2c678471180a61b343688081158209bc664802703a607741578cad04761c442b848678aae349c0698cb51a5e3e3c0d4807700be014c36880b9078e338415580b10e361fdc3c4886707864222433c5571a5e0aac0d4838b0dbe0edc18e8867206f0e2c0d482ab0dbe0edc18e855719920c9c84e8145206e073a1e3c0bf196a155c6978f8f035201dc02f80530d9a1b44560826f1992008c0e981dd055e32b4058823b0e3220143a3821f063a04fc1e3909d064e343265ac6cf0d9a3cc432d90bd1a5a01dc0298d3501a611fc859829d05720b0c1628cf919a6345411f81a72175246e02986cd0da22b041378cd303ba0ab448d8cb4a17b196c85e50bf81a2032c61950bda1660b1484490b305860ae414e8557035201dc36786cd1e6242f2192c325016142f60298d2719e233240698481047e42ee058871510221d9c85cc3cb05ad42de1e18d0ca16b3f1c6784ac78da61b34368808104d609bc06381dd158d42ce366849b116542c627e8140a11f09cc01d508b858a0f0a7d1c0d9018d2b1e06e829a923702c411d802f064b1c64382806480bf06c448d80d10196034c02f8c851856323c7d5865f1f45017e192908b12361b3c368805f158d0c960da832512360344069908f0716343c7f386672089429e2fd841ea11f03040618325123642647f38ceb036a336c0db8ce90dbe422c367805f16d5422e48d80d101a6410c8458d270cce33c2845c5571236034c0db8d3501a2199c67c491b864a030c06086cf0d9a246c79890991f45246e0d883251fce3fbc0d180c30182014c48d81b3036a06dc847908b01621c5c38d88130fee1cb43aa879f0fa2426436686cf1e62429c85190a101e205bc1c590af9a2a42a61d88d0ca14731f48518d16a14f1b3c66d8ce919d61b7c2c086ed1661428e078838b02dd42866378c7314b63c4a84fc6df213d1c7e38f80b0923706c41928fe71fde068c06180c100a61b3c36681b5036e42248479069211602c438d871d0fee1f543c487f912363cc484d838b18ca34b436f83b7063a08cc2f4864898cb0e2c36686d118c9427663d855718e5426e6a185571f19425663e848718e5424e7f390992119423e84782a90556426468b508f9fce336c84c8efea11b1bdc2438ceaa0a73bfc829508b8186030436786cd21323e3c85087429f1b1b3c3668f8ca1131b3c3668d151e62155c68650698dee155c674505399b60aac68b503d85320b72818c4f10a99407627885529f470c947f381b11f27029c796cc9919293c4e30984409dff0aa484e4c658c261b6c56f4a5b85520e2c007801102de10e412c4a5984e626e2502c6e717b1256e1398cda923f1c54058491ba1360c92457d0a30546336a192c1b30649213e36786cd090a4022426c65d19091e3e3c782af056233123c7ccd5055a345a3a1cf311a591b6613882d4879f199c67143298c262b52192c1b7064a06c40d180c10176014c36686d118c6319c63d80770652422c1e78c6904de009c0ee8c6504761b6463e82af0e8615c406880cb211a31aa3a1c0c30e2317a420d46d9864a06c463181b718f602ec06186cd0da203041e78c6904de319c0ee8c650476422c19480770346014c32b85e90db215c41568fb518dd15c67d18220879f0c940db8c7b2116319c19481b118c601dc0d180c30182014c36682a7079e31f432b85e90ae208843a587d50e3a02c436cc0d101a631ac32f8c748ae308fc32e8c6a879f0c940db8c7b0362318c36786cd208631cc2ab83b18c261b62194c0c101761b3436881d303b209bc63443258d1e1a0c0979053064a0ca41d2834f079e0ec21eac1a30e961d1c3ea88050e4e1e1c09c83b50af242aa1d8c32707621d0c15681b70ae21b4467c90ab0e2229621e7d053064a0ca4193812f0d1e1a0c1d2834f07621d0c156805301a20f3c1ea81b71a8601dc15686d10f1e33a41c5891a8f1f068c06180c101761b3c36686d104de09ac013827108ae3e5c2438d2c87ab014c1568327076203441e7874300ee06c40d180c101760f543c786df0912424a3c7c6cd0da23e4c843827104d50f3e06180c10d9a195c2f483cf04491d0e15681b10346030405d884f203a1d0c3a38811100a1d9c3c383b50dbe325432e8c8501a20b5a1d8c327055a06c40d180c300a608fc11d878f109e321463f8c4b140a21341d88c828f1f0c9c15681b71dfe15c61ea90ab150a058c2b988af038a29ea1eac6cf0da2296c5314329a0a606c406081b720624254645807707aa08fc11d832887ab425406081b720620c940d883d519150f5e3098cda87ab1b3c3668f311a1a155c49f43cf9e5a0b5a192c1b1018215c40db83251f6a322a192c0770ae2414c0609031064a08fc11d8fb50653068c05a80c100a641a46768ca705ba312c800865d211e09c466d8c371a2e0a9c065848920790c96060812f0ae240c482980c301761b3c34786830da61b343689095069e247c19282a1054e))) (q (q (ReplayFast.packedGroup 6 0x17c38b88130e5a1c6c3fb87d1218a246c214871d0faa1fe438c88050e8e0f44007801102de0e2c37984fd083a17a411383af0c911bce0d3847d018a02fc36686d102ce161463d8ce91a7a09bc28786f2a19f1c5c40987550e5a069c03b8f8d1faa296c86750c5834e11f466990d119a9246e36686cf1e621c6c3fb87d10e2e204c3cf81a708fa058486290cf1236434636f85a50b01246e0d3847d018a02fc0b080771235433e38b88130f3e1cb40d3847d017202fc0b080771f1a3f5421d838b08b2116c22e816d1a4a31140c6804b013d246e48d8d2d1e2633a22c2c6df0b09431638b88130e5a069c05c816100ee017c007816b158306340e446f380460502168c0b9039d05860b08ac105a2034406990c91f8e430a168d0d521a21b3c0b0856d219e43148698ef700ee017c36786cd199a33cc63a823f1e620694693848705a21bcc67150cf9582433c1e350d78cb60f1a86acfeb2189434e7e390c4a1a3127c36990cf218a3f1c33450cfa18a3f6e02f8fdaa18b0584367805f218a167c56090cda02e142c63781511a2543263678ef71a1d431e36786cd08af020c22b50c58932058285ec2a5055e32fa560c16100be1b3c56080c901a2032c06990c3217a0e2c862807d0932431c8218ef72191432e193861314d543261d2856d0d1e1a0c36686d11a4e40d463a8ccd069e0c9c32e8a6b0c2634e2863c2b5018d43163678ef7187d430e3678ef719e542f63678ef71a6730fc3c48ce295831b3c3668f311581346e36684831a363e32695c42509511e1e04186cf0d9a115c1ed84530da60ad41e58787018d2b060b0805f0d9e2b0423e859f1a66405c2858d2b18e534ce0b08ac108fe1b3c02f847d0b3e15b402f86cf0a163bdc63a81511a652b06560816100be1b3c85e8c65202e1264639859f0a1634ae0a88d2aa17b2b04154816100be1b3c24c859f09fa42e48608cd1217a059c80b8c72a1831b3468d50b98d9e017c24c859f2172142c0a88d40a17b1b3c0b0805f0932166c2d0859f09fa2b041548077034e014c058871710261d5438a88110f5a0e2c2b68cd103b2096421a816721723c1c32d8c75a06a31d285cd01718f9059e0d3807702cd42de33490b58172031416e4ac18d9e1b3479881610d9e2b0485a8483090e3bdc69350b582c2017c36790b51fce405c24c8c690b3e142c0a88ce6a16b2b040b0907f216a05840d38077216e334602f86cf202e1264633859f0a16054466850b781020ac402980b10e2a20443b3805f0d9e1b3436890b7018a167c80b850b19ee08fc85c86d98db209b285cc719100a1d1c029802703a608842f48f7c99ef33dc0a88c6aa16f020402f86d30d9a1b44135826f03ba0a6c24c8fa2a16b02040b0805f056642ce24c90a581ca031a83fc2b100ee069c02f86cf1976405c24c907f18d12b060b08d170d9e34bc560847f1dee34e2560cceb01022b0466a83a50f1e069c03b805f0d9e405c24c8c7d20ff167c078832709fa3fe27eac719100a1d1c6758081158233541d2878f00be014c36686d1214a0acc11d81d504de087c011831d064e04fc63e4d1b8586425a68bc6cf00be12742cf90170a16216465acce702a231a2459c2a3055a32fa433c6cf093a167c27e81a700ee405c42c8cbb02ce31a242cc6cd057e22ca0b3c0f1064e3fe20b0c6cf0d9a3cc40b3816101a233e406986671a691e26159907e82c332d40b38d431a5a121c0b08d15086633a430987891fd6334a3c4ccb502ce350c2198ce900ee057c36686d11f8e33e411f898f05a23f54499443380be1b447f14161996a059c6a181611fce31946744161996a059c6a1848700ee069c02982b101621c5c409875519a6058467486130716076412c416182ce334c65a8d43090e01dc0d38053056202c40b08cf9047e0ac485d416181021c5c40986f10e2a2044384816700ee014c36686d1056641fc135826f188609c40e9802d043a022c219816100250f2e04183ca8f0f036c23d43cb891603a406343c78782345a1d9c6d30cd1059e36686cf1e62059a10ec02d011d059e2ab8cb51f1e06a403b8d2f078e059c670821d1a1a0b0415b9037217108762ab816719c20f1c14e8cb51a5e3e3c0d4807700a60e2c36f821d056a33c406880b10e361fdc3c483cb0765087665a85571a5e1b7c0b38ce107160f1c14e8f8f035201dc02f80531992076410e80b10f0e0c74193909d028a04fc28780f71a56055c62d478780a60edc3c388050e8e017410f421d8aae332436f838b03521c6c3fb87890fa20edc1d9831d064e4274376858309fa05120b3c3c7053a02dc05e8cb50aae34bc7c781a900ee017c02982bd15820acc6868cc919e21b7c06880b10e2e1c6c40987f70e5a1e240b383b7063a0c9c84e81c9027e0634075816882cf32d47c7807703520f1c14e80530aae0acc67880d101621c5c40986f10e2a204438080bd1582332411f8d2f057a343436f80c510ce059c38885e91df2346c018841f0836019427e83d1084e004c695821d0a1e3fe484e471181621c743ea87f90c910f1e4338cb50aae34bc7c781a900ee017c02983c719c20aac38888591a1a42cc81bc0d12169216667086d107161b7c42c8f5c8e23123443343c7996a155c6978f8f035201dc81b83c70e2140de06880cb19e241fc61d4867996a155c6978f8f035201dc02f80531a4e) (ReplayFast.packedGroup 6 0x3cc480b8d0d1992345c1a78c7315a70e2c1938a62879708fc1e54a5b8d9e1b3480640f3893e0ec436980f30cd101ce124823f00e6330a43cc4fd0a1e059c63e400180ee014c058871710261e7c3968161005600140008003005a10ec0b58801188a11640c682710149200603b805301621c64402874702c208fc7cb821f063a42b230ac05f0d9e167c28c850b19ed03ce7ed80f301eb126c86040f380be1b3c24d80f3034e06947ea40f38c2a126c0b0807700a61b3c36680f3198a3cc442c823f0542343466d80b10e2e17d440986570e5a1e7c05e80b7207209c413a8273186e329c02480a1013a11640c6843f04a605b2079c6150c7e058403b80530d9e1b3436882a301621c5c409872d10020e2c56a8ad702de03d407985f515a616e435485eb153a1fa2400c6150546126c42c88790bea109420d83d919bd185631f83b102c201dc02986cf0d9a1b4467681a71e62126c42c8cf12182335c82288b315aa2b5c2fa80b10c2a2b4c38b86a9102617ac39687e902de205407a80f3100121e603b805301621c6440287470e2e204c396871510221d9c38081611976336c11f80650002000c0b7821f074e0b5a3c3c78f217a3f3a1e5c38b125d0ec60b0805f0d9e1b341d88fe7056a0f2c23e8a5b212642647fb83c7090e1e1c07480c710fa190c43c4ff79f1e058402f86cf0da23fdc19447878f0e349a52dc47d090611fc8608f8c87973f1c52d83b1056a3f9c0b0805f213e42641e59083202242a21e5cd0f078e03a41e59095018d404636786d1202142a63678ceb19b6338c36f80e910fa031a84fc4990936427c85490b3215e0ca2859c48d1a1d42be36786d107161b7c56b50a98936123469c509f891a338a808c38b15ae214c36f80c701d234e27eac8d1202231ba52dcfc714b60ec415a816100be1b3c3668fd52182420c1e38d151e6242cc84ac3cf1a19420e15a8fe702c2017c36786d10652167c65a8ff78716214c8594cb58a32142c65a43298d9e1b343688ce91a863cc41c583291a593f561d88fe702c21b3c366865d1faa336c1e38f3121513f5652d83b1056a3f9c0b0815f00be1b3c36880e5018e214c43e86df210d296e7e38a5b0932234252dc3b11fce19740b086cf0d9a296c66d83c71e6212648574a5b87623f9c32e905300ee014c058871b0fee1f440b086cf0d9a1b4486790d114b60e2c56a8ad70c8217ec5694a5b893233a2468c1a7035234521d8cfc707611cfe7fb80b087af0a9c7cd43cf8d9e1b3404083d710f10ec61d883cf0cce343a1e7c16100be1b3c34786830d9a0f3c39f865d1e62405c1a79095217241541938aa10c862a7a39fc6cf0d9a19747c78d43090e1d0a1e7c3cf19a20f3c1d8849900be19743c786cf0b3e13f42b681671dee31d21e7c3b102c2017c36786d10e7e19741e78cd3199a335436f80e915ae21f4063838b21050f3e1d8873f0cba1e3c0b086cf0d9a1b4479888d1079e0e2c56a909f15ad0f3e02f83cf1a6a33a4074891a879f058402f86cf0dbe21f407280c705660f3a468c1a700ee014c058871710261e7c3aa872d02c21b3c3688d391faa3e34074838b03b2296c21d885302da095422c8089031a09c40518c448e7f069c1d8816100ee014c36786cd0da202fc062865d0f1e02c438a88110e121cfc2468d35199a34e436f8ad70716338c6998c4b04de09ac0168cb10032008c0e98271047607ec04582fb021e06340928c5c8dbb0e2c36e8ad6876323441d8805f0d9e1264866859e9a7b204c3cf48d191a2120c23f865d1f1923460d383b102c201dc02f80530d9e1b34468859f09fa19743c780b10e2e204c39687550f3e42e46688f31202e059c850907f01ca246e04082b3018d114e041845291a312641d8c49f02c201dc02986cf0d9a0ec48628d3d1a2a33140d48f311a1a19743c783c701621c5438b881110261c04396879f12360f4400890db11a1431636786cd090211fc3a14d3d8762058402f86cf0da219743c78d3d19a6335436f8ad710fa0e2c65d82b3214934f636686cf1e6201dc0d3805301621c5c409879f02c21b4469e842921ba43141c58ad721a6069c03b81610e2e204c396838b02de03ac02f90a31a82437e2878140a18b1c6c3fb87d10e2e204c3cf81a702c201dc8628fd4a1bb01dc0d3805307a2004486dc41b0bd2018c2b84d3d8e2e204c39681a702c201dc86e8d3d071605b40c690daa1a73c4c86950db80be436a69ec6cd0d9e3cc438b88130f3e058403b8fd51a7a1b7c5b550dd8e2e204c39681a702c201dc02f800f02d6063486dc0e50391435615990d4a1b3014c058871510221c0403280030ae1435636686d1010209ac379c2db018d0ec60b0807700a61b3c36680bf018a11f43798d1503523cc424d8d0d0f1e0f1c05887150e2e204440987090f3e246c00290d50762336a86ac6cd0da21e241358c3704e21174047491b9e2610ec66d845d0f1230da468c6cd0d9e3cc4686816100ee014c36983d1000a003c1e9806502d6342c11d818d194e179402888d108ee1032379c47d02c201dc02986cf0d9a1b440d3849b0f1e02c438b871b10261fdc3cf87d11e62246c86786f3218a0e2c7898ad721a71b7c69650c5893e1b3c3698d3d0dbe1604252843b170e1bdc3c484769a7b34b4674843b0f12117462146f380a6058424d847d00ee069c3c780b1219e)) (q (ReplayFast.packedGroup 6 0x1ec642823f01a2014c02e8c93109e42ea1e5c05f1fba42fa1d8cc6702923132169c5f7045d02b6000805f0d9e1b440568c8b20ee01fc0b6c18b01f2052462b40ad8d9e1b34798865d05a60004053805f0d9e1b441e5807f1f32062c05680f9056605b41d88ce106531b3c368807f00be062c07c8f990002029c30983288c871b3c368807f00be062c07c8f9902d90f2e02f90d5076700047c942d380020b4c06280bf0cba017c36786cd0da20ecc2468c8e85a7031405f865d0002017c36786d1093201741e58fe71dfe0b4c2c2c18b004612462fd822e8797000424c805d0cba1e3c06280bf00be1b3c36686d105a60ece7cc818b004603e41378f310002029c194816d0763184c079432980b2417a169c0d308fa031405f8001014e014c36786cd0da232547988c99191a312c3c4826b00f631fc6158271016200bc22e9025011d08563098c6882db31f40b0c14918c103ce639814918b502be1568cba815b01fc85240739f3231a436786d100fe017c0c580f900c30524627405d835606bc63d8f991925003e05886ef0e29000602f86cf0d9a058400080d101a6003c02e90bf19e63eac81b80a9078212347e78cd70c2625dc0308b6680bb3f1c007c16100020344069800f0d9e01748618ced19f633e436f897b00020584367806116d501760b0800101a2032c069800f0cce1b3c36686d119e6343c69c8d3307162b5430983b2801f01cc248865f0002034402f86d10d9e0584069800f00ba33b2039c00101a6032c06881610d9e1b446798d0f1a6601761c5892f00ba00060b0805f0762000423e80af00e602b41e08feb05a60f2c82a8fcf211a08fc19440ad8cb60ec4079800100e605b4366847d015a058403b86cf0da233cc8608ccd047e1d5c497825312ed05b631f83a521ae05b2039c00102c21b3c36686d100e616147c783cb0dee0e2c56a8ad70c86085237bc0010b0a1b3c3668f3120c1161632d85848c2b09d44d9458580e6000423e80f302c2017c367868f0d061b343688d0f21820e2c6668f311a4e121463a9035064e0d3c5314433a15a42aa039c0010d9e01cc7c783cb079e121c77b86cf0d9a1d0a1e7c6cf04290f2e00080f30d9e1b3469c848707673cc469342d3a01e33ea039c00100e61bdc2428d1719d101ce23e8858801f33cc66b82bf158d00061d881610c2a000400783c11fd61e1c16980730653014c02c86cf0d9a1b44497897b12ee19041298613204d0b4e1d88001001e3fac3c383c10c2a03cc0b0807702be017c02986cf0d9a05b41698fcf197608fc4bd89770c821bdc8178fe901623e2c81c42d380be000436880c5078505b62198ce2801f3f6c000c61501e60ec40b0807700be014c36786cd14b600047f388af01621c5c409872d0eaa1e7c16983cb02da343c1e38f311a1a0f3c3098f13087e003c008845902d6095c0c6827104ea30dc06e80a282db22bc52d80770d9e1b441c5885302de05b41d9800d01de03c40c6825504e209d413990430b0a42848579017065116166308c45197201347fb43cb85a603cc52d807700a618541d880011fce22bc058871b0fee1f440b08cdb213e429c675816109fa32d42c2832885a703cc52d807700a618541d880011fce22bc058871710261d5439686cd05860f2c38e82d31a1d1c76079816100ee1b3c368838b10a605bc0b6800d01de063412a827104ea09cc32d8c5d187e32c4860804d017202721e5c2c31fce1b3467182d38922425a000c0f314b618540b0807700a61b3c36683cb0f1e02c438a87170e32204440988050ece1cb43cf874700020b4c6878cc5078e3cc411f8d0d20363c4c2f483d31df2342a169c1610f1e1b3c36686d107162b5482182d320b23352169c0f314b601dc0b0838b02de03ac36886cf15ae017c029823f1f36406c18e8879027e428a000c0f314b601dc02983cb0f1e02c438d87f70fa21c5c409879f0e2a204438086150762058402f86cf0d9a000468790b3198a336c7988ac7047e343405b82d31df2342c01883d300ca10ec2138459083e344c25f84fd0a1616842bf8d1485a7020436686d10bd23f52000c0f314b601dc02983cb0f1e02c438e87d50ff21c6c3fb87d102c2000466a8cd1199a12347cb8cd2800303cc52d807700a60f2c3c780b10e2a20443b3861507620584367823f07663d74040880105a603142f4800112f621e636786cd0da2190456a83a905ad000630a823f00ee014c058871510221c047c680011df201946928427083e21e46a04f5d879603cc1d8816100be1b3c1638ceb213e41fc19486df10fa3d72169c08101621c5440887670d9a1b4439f8571063a074c856826d04e20b4a400c0810c2a1b3436888009fef037404e4fd58ae233de0e9826d04e240e2400c26f100209aa52dc1a7219223421e5ca5b0cb6185407981610d9e1b4466683cb1a1d296e32d861501e61b343688ccd19c6343c1568081057e09bc13581a71003074c13888008c2b03cc1d8816100be1b3c3668cf30c2a33dc67d8a5b091a3f3c66b861312ee018c5b34fcf857a2b1a30ac0f3076233cc03b805319da069c67b8cfb056202c438d871d0fee1f543e887f9091a33b467d82b1034e058430a8cf91f2f161436f8d1b89fa19242f4841e99ef0ec4079865b19e503ce0b0805f0d9e1a3c34186cd0da203cc23e848308fe43147c68d1b1fb6) (q (ReplayFast.packedGroup 6 0xf1c0574437807e3bd2057c6cf1dee00040578c2087970e2c01588b3034e01dc36786d30d9a1b4414b8615079609d406689b3106a26dc2ab843719a602c40ec878a8c2b000436786d11df618545fb467b8716039c3678ef700021b4c3688c0d19f2155c8038295194226cc13b8fa7186503ce3678ef71166069c0008c0919ae32ec6748057090a155c1e3800118121b3c77b8ce901ce01dc61880cd01621c6c3fb87d101e6072c2d085ad0afe339c27e84ff18d205040128ef28b3f1c6c0584071805601c42cf8cbb07160f1c65f8cbb199a1b4c368829708ee30bc22e82751361167e0158071079e0f1c2cf464388fe41322cfc49d0d9e167c27e856d11661b4c36686d1052e11dc321838b0cf633cc61f8275136e26cc21a89b08cf711fc33d8c3301aa059c8198c288cf70e2c06f86d108ba26c413a82771f623282321c8b319ae30c467180cd08fe219a1e7c3b3078f00fc7de43b38d9e1b4c368829708ee0ecc1c583cb078e33cc69a82750aae26ca1e5c6d3052e1b3c3688c331886155c05489b2878f1b3c368845d13622b3413a855719f10ece36982970d9e335c6188ce919c6155c22e89d70153401c61640719166069c03b8001180e306c6048c0d00ae035423f838b03b202c438b88130e5a1d5412a827104ea09cc5fb8c0300fa01247c880d917f60274077818d02d100ae00086cd0da200ac05d80c1034601c46458c8d17fe320403d8057055a02a402d8c9518961e24135826f090e31fc6158271003200d41e38069019e0eca1e3c00117fe11741d9cef5191d02a6164884c80e300ac06080bb00021b343688071182602a41e58cda815301c432e83c700563314686868f0d06184c0d9834f036e31bc0008c13016a19ec367868f0d9a422454f832319fe019c527837d00860c62043c0431df901c601580c10176000434786830d9a1b4432e808718323324038834f18e60c9c05483cb19c102a669786d1071629bc36f81b71a59021e01581b70d1e1a0c038834f0cba00ac06080bb0d9a1b44043826f01520ec600086cf180e2ff46118efb18420c9c1d8408787660e2c04383ce876733ac65d8c69064e0eca1e7c6cf0d9a1b445358a630c26426a10ac32701e20ab402b86cf0da20e2c0ec8a6314de089c2bc82150e9503a636786cd0da229ac531843514b901c60d9802b805600041e78bfe805700ac00083cf182500ae03b865d0da200ac3668081056609ac13887891896069c07483cf000201c460c40e981d210e624680c6879f00ac04086d10d9a0acc1e5c0a904dd01c60008c23090e301c02b80708153038400c806680e300046038c1b18062fdc156803508ba033c034d07b011d00ae015865d00b6069c0d288d100bf405c637402b9fde0004054865d00b601c40158c1301c201a40e4402b8d1e1a0c1a7805f0d9e1b34368838b005633246398d2f00ae0764078832714de29ac36f86411a5a089c24c859f0e9613f410ac7d50e4e04e2015c68f0d060d3c02f838b0796038401583cf064e319463e40878866155c84e832719a500ae1c586cf0d9a1b44424884b14c629ac21b8557042a184c21c80f119aa350c24c81d90b3e13f40b381390e4a1c8c3fb88050df21d64397801304aa05a4015808704e2063404e8c44879f319466a43cb80021b343688c0717fa432c61140718cba016c347868301520d3c02f86cf19b6338465d8c6919d60c9c24383b30932167c27e81671dee000460480e100e2338a1d9c6cf19d241a41d8c6df15410ca63478683069e000436786d1180e2ff46098efb15a502a6054865d00b605840b6c0f31e21016e796805a82c3000436786cd0da2304c60c8c230716184c56a90171df503ce8108f02815f155c00086cf0da21b7460940a980023024053c0e100dd01ce38d87f70fa201cc80b8ce880e700046048ce119d6121c6418cdb0dbe155c2c085a100d23c12038c0cf20550186022807080bf017c15482a71989017e0578cda80031b343678f3100c2017c36786cd0da2058403f818b0046404c0b0805f01e6018400080a701520f043ab8fdd1f3a00ec039861304ea30ea0b0c06100be1b447f1806100be1b4484583b2815302a403040f39f8e0186000806120ee322c36786d100fe017c0b640ad893a4302030c6cf0d9a3cc437780ad1fce0ecc36786d100fe017c0c580f91f3203cc37780ad1fce0ecc36786d100fe017c0c580f91f3200040538fe700c102b637780ad00021b3c369871d015a1bbc3c781610d9e1b4403f805f031603e47cc80f30dde1e3c056816106520ec4242848708fe0f3c69c43b1a0b61b3c368807f00be062c07c83cb1f32190c1d8807b0e85190e6288c6a86530ca432141618002017c64a83b3190a3234640807b090e05840d5805d202e318a0b0c23f01a2020400080530d9a1b4405887150e321c6c40888050fee1c043b387470fa20584631832719ee087a0b0c23f01a20204000805f0d9a1b4480b8c930dbe058401186d882c3000402f90171926014c09f8141063a13f4287821f0b063244001853d00c9018610a80610c26058210ac21518f91d5e6788cd70c2633ea3a1c271047e014c81c471d9fe60172377c49b21821bba37bc8f111de0ea448146ef815a126c377807f00be1b3c368818b004a17d420d46ef9166000402f86cf191a3204377859f0a32142c83746ef8002) (ReplayFast.packedGroup 6 0x1bc400943d780ae0f5a38ec48d214d1c6e35b8f728e3302047a0471781023d0a052c07d0149028603e80a0862f1a7c18b43198d3e0c62228c08308a1115604184548c471b34311426f810209ba133c08104cd09a6040826884d70204135426d810209b21cec6d1073913d634e84f48acb1b3c2b246278d9a189a2b3c6cf0acd15a636785688ac71b3c2b1409f80fa027a04ec07d0139028e03e80a28bcf1a6c2f344fb8d3a13ea27bc69d09ed13ce34e84f289f31a7427c46258d9a1892314c6cd0c5118863668620862b1a7c18a431b8d3e0c6a189c69f06251b2e34c86ca87471b441d1439f8da20e7a1cdc6d107351c5603f8ee6830b01fc0c2418380fe060a0c4c07f031115ae367856a8e1710c4039405b8102016a02ec1a700b91be600090148def1a7c79046ef87c23c6236ec0e31f611b660008c228cf70004610465f8002307a321c001183518560008c188b0b000460b4581800230422bdc001181912860008c08886f000460344338002300a1eac00117f90f3e0008bfa879700045fb43b380022ffa1d8c001182509560cf82548653172401442ff8c5e1b5a16ac76f0ffa1d82163c6390dad095606c807d013e3bac04e42158c7a0a520c5c7ad095905b62d681cc816301dc058416182ae395a07ac1b70b52072a058c16f04b20bfc39840ad8f1a1e92039cfc70055019e5028b2c808b22ec37388d480570114015807f00021b3c36881b10316005c7818c19182601ec0d88fc3033206347ee8f9900021b3c6068bfd20ba2fdc5fd82a300aa06ac019806701161c2c40987170c8602c460d84851dee3082033c00104e209d482d8c08808b011415a802b00fe1b3c36881b10b090116015807f0d9e1b440d8818b0046011402dc6cd0da23222022c6cf0da200ac03f81b10316005c0728f990d1e1a0c1a78001008a019c60940458d9e1b4403f81b10316005c7ee815f0ef23e640728067086600043698c0718322ff46048327086a184c0228c230cbe11da022c07314e500ae0158fe7008a03d402d4045815a00ac0b68ced0002304c06f8fe719b63434369900700ce329c14a8041007e4084022827318ae30dc0b08d0a82db00040538c12815b3de405640e983660ce409f40ad82da0e2c074802b1fce000436786d30da2303410a80ad125e2ae416689b3052a063e0ed818e815b00040568efa842b000436786d318463fcc12a418f85860b4a0b6c0e900563f9c0008c0901be338466b86d3200e019c14a8041007e40840228c4f186230b466f816188f2063c22f889881d3197407480a7000230646328c2281d303940158fe7000230247d3802b00023f9c604900701ca0ad4369903c815f06cc0634071979a1b9c593405f83b6083a015c05f0056322c6408c8500022ffc36986d1200e058463f8c83052a08dc13986f680bf00ac36786d300e2343402f8ff3015d017e6628ced0002304c05781b72192017c8038ca680bf127403b80e9034a017a074c23703aa035423f82a100ae1b3432185710e2a17a440886570ece0afc4ad82d4815f331468a855719da00046099007194e08dc0b08ced194e1b3c3698cdb052a09cc47c40a9857e195a039c0e907522a42038c02b00e2400c038802b000201cc60c8d2f1a5a1b7c0b080011832401c163407380e200ac0008329015e01cc0548c2102c3037c04086cd0da2401c0b080668153121c45981a70d1e1a0c2ab86df08660d3c0d9816d00ee000405480d90392073c0c6819f0b422fec2c080ef0fae05ac3c6873481531b3c43d821520ba02dc05881cf0e3616843fb87d10b0101ce0158071015e0ca412a8073015233a2039c02b00e20ca434786830aae42bc2198cbb00e606cc1a742558002302477d90af184102be0578254865322cc0d3807700021a3c3418c2319f633546a180df00ae3e3c2ab8433200e0c741a78cb903663c440ea8237039e063410f85a10e961f5439987d302d615fc07590b0858f32b467886d30da2338414a838b14b102be04080010d9a1b4460680df200e02bc0b0c019007e415c13640a9879e10dc1e54073805601c412a8329090e1a3c341807301520d3c1e383b08153121c03980d900fa01c401582c7018e02a40b08437079d02a60008c09091a0f3a039c0570056095403888b3034e01dc00080a9079630c460480cd01be01cc058432980021b3c36986d1184633ac8438d43200e155c14a8cb904e626ca12ac001181a335c33d83ce842b020436986cd0da23edc13540f3891e19a2038c2150da600ac366807101020afc368826b04de077414d80d903a622cc3478683018606cc32b834f0bd203cc7d381b7036600046038efb1842413c5fe8057215a0884078832707a90856369802b0d9a01c404082bf0da209ac13781dd0536036424d80c681e70064057c00100d63032038c1a70d1e1a0c36680710182030c32b85e9015e332467081b3036e0d3c63982151a5902be03880b5036606dc05480af1f4e0ca2057c0b500023e9c60440a9805602a41e583290cf60eca054c6d3052e1a3c341834f00021b3c6048cd7197633a46348557064e02a44d34071805622cc0d38077000201c460c8cc919c2015c0ec838b078e338467886cf0da61b4414b8c3b04ea03344d9825513721d544098717016215ec6968ef71a4e11dc4d884a1135d01c601586cf00e23bdc079867b0796))))) (q (q (q (ReplayFast.packedGroup 6 0x365609581a09aef14cc7b14d738a8a316a6b5c08300fe3502196c6b306593596261852509c5357e00e8015024d355e2718d518606350e3b987c09a8313342b448d18176234269ccc03053134d63a585d09a6707d46464d2f8b6a174a696c77f0eed34ae34f86d69a4f020c03f8d2589a615a268bc6b70d95345615d81e3045d259615a8f8492b3012c050494f92ca25641f8894e9a27126479241e983d207ac34b4d0f8d2e07ac1d04d0d80f20a7c83c4d0b8b52167267dcc8908ad07ee11d81d503f533e62d1858299ef03947f04cf381ca06dc0634cf19c4e10947124ced8936107a675c1dd04cd33a60128cb51dca049a673c6eb1691338e5d886e71629338626a851707ca1a5a66fc4d31899336e2a18c1f8996307a66bc5b50bad33560288814999b32fc063807f0741306622e845b1b951f4e1c281b5039e1adc2a383bf0d9630641df86d1036a0f140628ccc82c305843e98d5f1b6a05346b947d382c233543e98d570c2635923e9c14d0fa533566b586131aed05860b08cd50292055c72c86131c79335666a81511c16184c7094cd59c42184c71a4cd39ba205446dd4ccd8d6e073c2a38699199a16bc2898cd18d2e17c41f2841a999b1a643fc47d39aa2363c6dc8d951b6a033401982750c261f4a664c0e701b2373a662c31d077e3066174837c8c07155c21d416984ea05a20c3c04d025505a6045907d030d05963018234802306940788168800f121c30982ab019e117404687090ea61e2c21e843f000e004460c816504b132fe04082bd018d32ee798844f0c5e188a65cc051005132d62e28cb18d7a1a5a656c093052d329e2f386390c760292650c50f037203fc0a34c998932107a63fc49318fd32560dd8397057a0ef2649c3970e2d324635c837b0d950a461488c8f81b60282190ce9f064238ea646c5b30ba5322e3a187da9913134c2b2412d81f2060a094c12d002e04a2642c2bd0789320e2c48450990313342794c7f87c2106a63ec7910fe1104e36786d68813102400d841298f703740504c758ee60c02639c6930bcd31be26684f498d70ba41d04c698f721f742e8867109c1319e26684f898cb081418c4c6385d20c62630c17b0341317635f834889ef132c27b4c5b899613d262bc2e7062d1d763a3875c98a310042f34c4f8b7a1882626c17b0ac9312e3e687bb09c5311608f84f8988717042df8028987f13342b146f385b21bca61bc1c7038a031a619c121063130be39d8115032930b6130862298570b8c1c84c2983ba09a2611c07b00f230862da861a91071b3436b486590ca1b9c4414c1f824213d260dc4c50abd306603d84870f19305e03e8fa298270f6420c4c118096027a1dbc38b076d3036229904708ad3026188804d0421301e0db8f5e98071a7c34d821097ff170c310478181fe1e025fec59109a6158a5fdc1b901fe060a5fbc63d08f12b56070806095a7134c2c38562959b03e40d8819903052b1e106820f05d60c5254fc3d90a3220123e9c2a703b21f4a548c0cf006e11840474a6f81ca4062194c5cb065129ae2fe86010d2d17362e6869694c71a7436b416194c605240b04a639c1e05447194a5d80fa068252dc2dd14b318dc36b4a0587ca0f8c34b49b780f20aa47e549b38e4a160a4d8c48d083526be0da9018934f0adc16e495b898a156248fc2e70625235616a827a91a3007409f48b38b56073a457c0230249226633186d690f718bc31348798c561b5a408c62b1021219e0df82b71f3d213e42783c28fc30a9c0ec807900ae407c83c900b0eb61f8242cc0c10391214e2d985d68ccb199436b484f878a0bbc1d048138386204a426c127025a03ec189484b8b86189a327c64f018d212631a86d6906b03dc0a348198282009420c481587ba103a1a0c34106761a5a409c2c51e1920462de8626901718ac313480589321062401c2e307192006230808c8fff1b241c247fd804e08423fdc0d903911fe633086d68fef0f6420547f3804e10323f6cf1d041d1fae34c86d68fcf0f6421047e1843e096418e838907791f7e38280648fb3126c2cc418b8f1a062a3ebc0dd08de02823eac3d9081d1f4e045907d04ad1f460d081c887bb0f7c1ee86968f9706a43c647c788e21b5a3dfc5e30dad1ed61a6814084ab011c12a434d8d7e0d1a1a2c3450d120d32034c07500d115c602b85708e7f015c39f47ab9e36146a3d4c3e11e4d1e9e03c87ca8f4b034c695479f80f63c4a0b3c2ad02cd1e763688f34843b01d410e479b80023bea3ccc6cf1e2d0196029806482d301dc0b4421f80ae087a047c075011d095e03c825682d701dc0b5416f80ee05ba045c075011510f603d843c8447015c111422780ae089a110c0570441089602b82248273015409c443b80f610ea21fc07b087d023603a808c84b301e412c444180f611023cac80b0f8d1e4640587de8f1f20543d34737902a1cda3c6c811123d1e2e408879c8ee71e443b947658f221d923a8c7910ea11cf63c8873c8e571e4439547898fb21efa3c3c7d90f551de63ec879a8e771f6439d47678ffa1fca3b0c7fd0fd51d5e3fe87a88eab1ff43cc474b8ffa1f8237dc8190df51d1e40c87ec8e8720643f347418f1a1fea399c78d0fad1cc63c687b48e5b1e343ca47278faa1fe2392c7f70fa11bc640986f08e47204c3a04677900619da37dc7ff0ced004e37d80128de3) (ReplayFast.packedGroup 6 0x38d286ec40521a3081c2f34f9b9f361114868817f04ba060422480830392024c86e50d1a1c212dc0d88183004609bc48d90d0a1d71b3c3f550e98a5e14c45b950df86b22a0286dd04f09d1435e3718b149f37436c87090d71f36437a873c6e31685438e37686e51439437e36790d321c6199c86f50e583c60aec13750e38032005c13780c10305438605b80b504de008c0c1451f8a5e14c428f8b62a1af111486b50df8536077410850d78106435415990d6a1b73e6c22284490106060412e90db21bb00a425d847b00a20b6c14d4f9b81263e6a46cc6e311b1436e12d817f018d435e0418669057e43560d880c6a1a71a6c36b50d1857e19a2867c1b1030542e629785311449428e50d90938dc628727cdc1b103951f7e06987de9bf3121c7cd49b7834e26da69cc6d51a7105a606681689bcb37e46f242d781aa0b5a67cc48119f10ede15483b6a11f18c48475059806a416273bc2411ced3e660d48f989ee70ddc7b94f418d3a3d020fdc02f03f52006067880099ef0adc67b4d0b836e342a4d7c0d9135d1e9e15487a68f3f121c3cf508d83ca42e2804c05121453f3e23f9092913b06f444e4de783660502627c0ff1f9d05961618164843b032c10e479980021e6241dc0770d9a1b3c03d900883131b3c3688189004a1b347e080c308ae06ec015482185d20e6a40fc62d189d11b62f9908c851b1874236828d2192308c050475d8c5620ec3ae807500f618dc3198821103e08346f3481f8c6618dc40f50cd87b613e26f0c45308a2009c1f38c4d04d91d763ae883b00ea01e441086370c66083440f8de09847006400d8269018a11423aed0cd104218dc3ae845904d2031461150cd90421d7422c80271cbb124c228483b904220ec06c86370eba18cc22c80a10092028c40f807700f6066c72e50cb82f6159a41dc8210eba116486580b908a2009c00d8637219220843ae8459014a18cc109883aa1971d7422c86370146028400c801b0092114406282691075396e2b28695074120ee03b80790c66207c0cd8e5a903f207c0fb81f31075432605b80b904d2009c228482b857e031a40fc82b03f2207a611c3e108a121de06c80a090eb12642858c12907305ec84f475d8c661d7431a88748ebb18d431b807500f220e431581f910ee09fc3ae8c22908f044c6b248458a921b2a419c7910ba5208631b88330c662114315884718461fc43c885b50ba607d441050c3856a08ca85fc1f5049a323485ec7dd0e9942ee0118017042142e61988230a167076c11850b18d2a0d2a857c2e9073942b60e1859a9f1f07647c750ab87ee335a854c6af0d4a1aac5f850a78d7e1af420e494d87ee0fcc4a650a583aa0ab410f50a385061794850c1dd041d427e2668564a13b06f4096509b819e120c03450998d2e0f7484bc5c7005142561ec8ef2a1270f4c22d843aa04f17d47db471983c61c6244ec495204d224e31785c908961882445c88b1126225c0fb889c912707cc0fa88a69117222c44981f91119296e0728a5aa11f098414a508d8d0a19f434586911ee20ad4117508b80960272294c5250a5242262968ba2a10f01bc78180b92107006c20c507f8b5a41f634e86990aa541ee303840ea0ef1314270506f8dfa0882834c5550b2d418610585e6992b0c7464a505f8b021b5a82ec69109f1364615082a71b21416613c808ea0ab075410f504f8f821dcc184504d8cbe1b5a823d0c71f6a00aa822c1d90ae140f60fc8309206f395c2ec503584f240e2819d08f094136ce38586149a9f36cc22f8d4e9fab05ec7ea42c78d360b1a707c69d1c1d40be36186fb100d40ae3bc880ca04f15842cd4c098bca3022812c76d0611408634d8e0ea037178436b50198c7a026c23d501783ee418a80ac1f90bb1404e2d985d0a02318ec36b500f822613a2806c23704763662801cc7519193fde11f81571c3135b66b6814d1ab13ebe17081f70b6632343588fae9c93089c3a481389c53369472481491c513fce14182dc9fdf350c8394e77847e08ec73b4fe98c76081463983129fbb0a842b84fdb8d221a540f64fd585de0e727e7c1b921bd3f2e0ea82af04413f0e279812a8fbf12a43ef87b09f7b3c7c20d4fb78936106a7d3c5fb1f090b4606182d09f4702e405b86569f3f3dc41164f9b887a191439387a29f33155c0b74169853e05a27cbc1a501e204e27c9c055035a41e27c7c2a7044d3e360ce812c9f1706ac09c4bfd888a2ff27b9c37306d2245a7b0c7670f9d3d7e3a3876a9ebb05041a7480f8ee6203c3614a339466043c08988cc9467229c0888a329ea308bc00f80c69e871b4436b4f4189963cd635f8696860b0fcc27487bd0f821d2c3b985d70ce60c12796c3f31aaf16d42e8466d8cda19bc6ab4f2789a631fc2b14f2187e2174278dc7870fc53c66176811b06313c5e31e809b052d3c4e0cb8f6109cd3c460fa82cd05013c3602580a49097020c040884a9e0b3a4474d86131d453bfe2da85d318eb31d43f24efd80fa020431d820505313bee0888d649ca31a744244ddb83ea17626ebce511bb6116c6eb4e5188ba117c7284ef58a8e345a773c3f70cef19dc73cc78909c1388631a8e209cb3174c72bc74b0edd38f61708f509c6b0b841814e338a86316a6fcc27704e637e26f2cde504ea39e2710c08300fa12dc23b4e1383ea34ba707c6330dad382e2da82530c31)) (q (ReplayFast.packedGroup 6 0x1ef42704aed909e3d3a551c6eb160d239625b845291c30fcc57a48df93ba1b9c4df48dd97561b9c58748db84a2308246cc6e7160523166a884e891571b9c57648a78dce18d4571489f8226222e8aa87e282eb05d431a8e5a8fe307dc481473d87ee174239cc76f0e9632321b7c1f91a5d05d60ba9136860f0b8418041979cae0c220c8c6bd069505d686981750da206446568197117e443444f83071155065e72d8191195a0dbc25b85af0a3a05d437586e7032e227c47488ad03f2151c089916a86df44cc46c914a860f07e447284311a5e1f6c3a388c3118a182c8b688c084ef039442c82dc832f10c446e88a711be23845198369032e222c18441978ede1d9c8b6860b11b502460488d948323396c0ba8277022a06440cb836f22f607e4183913316950c1e84086e7096e16bc5bd851d222a0c120cbc6eb0dc61ba45a189f317c207e425b85af0a3a0dc40cb419182ea396c13b811503220dbc39c87f122e607e455184b70b5e147439e84e909c60fac260867508f615941838085185d2a8e89985b5022a43843729175154543862da917515611fc637386ed0fe207e487084b70b5e14748898196a1c31bb4373811521c2454a3f8c115135627a487884b70ee216bc4ea87890a3a0fcc27447398b6a045439c917303f21fc435c8e5906120c1c1a886750d96147427191210ba545662da8e588fe32ce425b85af0a3a1cf427483f315e51cf63de87c10e961cf48ac8cd6832f045418490db0ee20fac39d847b010a065a39cc6e70dda1ce40fc87f122c612dc2d7851d0a8e45ae1b48309060a1dc45b28789108d458e0fc898306ce0c24870c76f0e96335c1f98b708fe31b9c59c84b70b5e1fc4419c36713211fc628e830516f91ce64f484b7120616bc4ea836703ee147418244459aa2211a1b7c36f22662d021b7c6e7221e2fb425b85af0a8e1bba0c8c1150dd61b8c5a18191088a07e42da81151cb24384184836f125511164d58f4321c219fc3b885650e76458a0c8c5b50dc61bac3608445139a07e441982ef0b6a020c21887390fe2308430b82510c7e2ce425b866919ee06440af83a2a2cf1f04395815ca2b3065c1f5808508f509de13b91789e7f12dc2d7427784ee424c8998a1a9e27456450e42778862459c373913121ee45ac25b85af144e151c1f98a3d09863cfc08887bd1e261d2c3b38cd704ee30828b8c5b522e14626170835303f20c0278dc4651e36175a8c3c74b1aad46162328f1b1aad460e31f8668a3031b0486b517f82260c1a44fc6d10fd6227a63ac35918ea42aa8bec2e106b20c028bdc6d10fd627c28bcca550dc644cc529517793ea1b944f3517585c2396418348fb83ee23ea8b9c6d10fd6272a617c15f185e1dc28b8c74b0ba545be3718c9c87d3009c00d83e8a0c3031405c9060a2db16e43208616a2d726843738994a2d328548b3c6e7149923963f588e491571b443f588aa91b31ba446c51658ee60c1a8b1c15f0321418616e8f9a87d30fa41ed9060a2c3102c2f3515d8092027a0bac6d10fd6435c0ba8ff5195a45728afce57060d45768988f430d36457408a914fa29e4436375910ca2bb457c8a691610dce2d041fb915d03ee25228b0cbed07ee45740fb8990a2bf1bac3718b0716860fdc8ad915da156455e3f187e50ee61e248ab8306a2b707dc4a550df86d6437a8acc641142d455e33a84e6a2ab1e2427451538dce43c4552515186aa25228a7c8e90dce230a8a6cb050dce2e528a5c8e90dca235a7cdc48b1f35452626d81810ac9451e0fb8c8ca1e70fdc79e4e5d8da20bbc65a4e5b87c23972656c17b21e505d63688175010611143f58e5b02fe32b459c4ee396623b8c592514585de0eec1cd4cad896e3d0c340839b0de632b48a1c2c50cd132b63798cad018d450637686e510dd44fe0418ee509e613d41ed8119005144f62bc8558a19b020c0148125219944ee06183c4976715d45d94c45880631120bac1751e612cbe89c86e70dc62cba89ccb310dd62f6a89bc6d10fd6435e82086e721ad410658b86eb17613fd682086e71fe92ce659c91358dd21bac3718b3a96732ce437386ed17c52ce65a786e5167144ce36887eaa26344bc849c6eb212544be52b86e7143544b6011802504de031422b511d8182030c88e512b804a006c095512980360842893c10b0605449626a8028a24706d41ce50d38da2434a890c7890fc5447e24b82bf223b09bc0138456a23706e407f8184a233202488bc76d0f720c0c33a84e2a22b0da45a6511386ce0d4c495511180520bdc7acc4d70d2d306e2628c1b1eb21382886c6e31189442606a800ea20f0d9c1b5898ca20b06c40c24f9b892e19a20bacf9b02ea44123c1c0c1039d05d60418449088a441c04d86cf04a210c40af817902ea4424137802905660a6c1038051203212dc36b869921da29248868c2b0f061d9c30d85b5221f443c37386ed17bd443e5a186e516654436871910b8dce1bac57050e3958a1b9455d4a49a146438c3738a48a2130774379829aa20f05ec882ceed0ac9440e88186e70dda2e92881cb0d0dca2c5a880cb0921ff1b9c5ce50fd975e1b9c58950fb94721b9c50650f9964a1b9458d50f7a1c629243738a12a1eb0fcc79f4f9b9f3643ca876d0ed21031b9c84050eda1da2cda879c5650cfe104a878c3531c6943be028847aa1db1b945a650e186b2) (ReplayFast.packedGroup 6 0x2ce2742c63508f539ee68484a89a4f0fdc855912120ed32c606a82a520710d661708359205d1ace359867693f71acc4fd4b89870a1bda57ecd4309cd28868eb8cd693f704dc57e47f183f21fc23e7d121215514ce88a910f222a14cc8aa87cf144232c4876807121ee23ec4fd91d321da440c20484c507ee10d466b87db0f9215642b6817507ee10d41068e8494431f3c8aa85330d32445436886d7144243b48e980710b2a43dc21a8175041a349c37389e922f62e244c14d2796362cec87885791d152e9672b8cd697130b343318e7a8f9f455429982e90f9e1b9c5c48cb11ece2f848818ba50a6e2dc25dfc3f100c63a1475d80871b592e263e7908105d23b8c090831903de4554693817b02be1f3c373853317122efc5e68435098e157c3e687912316335a771c7cf21021f3c37382e922aa14cc8da8bbf220614945d24afd9ec2156a3e7c2e922aa14cc59b8afd0f9e32c47b38b27161a236c29b8aea8f9f14cc8aa8afd166e2c6c7718d2702be05ec59384c7086a3ba43e78b3b0ece182c8b64ee38a662c6c8aa8afd166e2c34581c4c307ee1494617456fa242335a299d1150dca1bb4299915514422cc458390ed139a10d45818a1d03f215bc4fdc71b06a227ea2b7c6e50dda273450e81f9166243e42ca856f02ea08347454b0396623d9c7714533a36a440c8aa86ed16061bb42da853323be131480a51dfa3be2bea8eccafb163247648f4c3f7098639e673c90aaa36b455451050158dda40546a88ae29e8f0dec7a34a21996228825d2cbcd1712236c5d25123804646d2693c2e90242448a658ccdf0d32134c0bd86b7177a0bbc2c98d27196202dc0e748f983ee23e28eec06323ba376a8b8c2f715d91fc63f889a09aef35dc8b887bca3cf0fcc5c14f4782420c52771c2e9160e2c945a691e7086a131c2b781211dc60c543e6837b0f2a3d1c54251dfa3be2ba28f3cb0716622d3458b853311b527ee2a2919f18b60fac08581968d5b1aac35689faa3630da48d850c98b6a1862687c1f904fe0b541844b9783f209fc8938d2e94432e5c34a84cd14412ef63688d0f15d92e5e0bd8c4d0ad22ef45cb4a2182f60e843ce8a2121921bdc5de837b1909479613f91278eca1f9254ed1271539478e0fc8efea17f086c85f45ed843617b2510ca2115d9465e00c802302553d868cb85028c2f3d8430b51e189ce44846ab4d4182f63502231c43508c531a60fc8306943f0fcc50f4b0396aa14cc5788b03128e12940318c690f2e10ba8efc4a507e2476449f853d0bae018c8eec7e30ef210ba46dc43507ee41dc60d87bd02be1d9c46d83a0a3b7048427d831900a20f7420650158a5e444a4f7d0150ba216cc4f751d9938207d449f51d78f921f6a8ead1210bb1467600c80232339474e57e86e717114746023812aa39f044c46250c98ace378486480c3039d473629e8b5ca3970e9441051c989aa3bc28e3c1030285471624a8452a387135434b51c1823a082418c51ab88a2006c8cec12b10ed438617081f321c142e643b804b03414226199839a9e9f06d4642c3a1190a0e72510c01900462882222c113088932c61e28f4e96df12542284a4783ba46aa3abc7570f7921de43b81a0946f0064013840a94631a6c2dd8cb0944b0d94482837513ed288e299853716dd14fe29f8ba4944304ac891453b8a762894523852f146d14ee51190b90a762882511ca230a6a28c25dec0bb23392e5e24a859c96c301fc1cf4529a3660e6a28fcb610a3e14fc2948b9a96c32e5c5b08bbc972f42245cb4b618a4614d45b051bf80fe007c576515186e20da48a84bbd96de14845de51bd8d421a9c3518aaaa247448c8d651bb943a0dd448c439f873a0e7c04091b2a0371a6c80d51b980fe02041cf51b7816602ec0e751b582ee2bb22cbc0b90b2d46ce17a82f70051297603f8a5ca3630d5c1b6891ca35f1a9c3528a76a2a3454454151ad834203640e751ab856609a28d4c37d0d95469e1ed8450a34b1a6c36882f50b821a5a893c4c10cea449c27c51a38c661faa8d0c5c10b763ef28cfc4cb0a8a13ca8cec0c103863d3a8cdc69b0c723d0a89ec4c722792fae35c82ef07360e7438c817302ee3d725c9cbeb07ee2e4a84cc6d100520bd484c519987b611528cbc7950f99441e8838b4aa3271b448c94bb38ae62eca8b6c6e722da2cd247dc1f911f52f2e5e586e517b54656012801b0249464635e85c70d2d2bb61d0839d057a09a20bfc6a7101e0c020bac17f232211541ed83e7004e114c06180c502ea1a74368808322f213e40cc86d70c6e09a457648f983f223e28c9c2ef1e8145e60619178a32305d434e918f8c6a3d0a5ddc57917754636349839a9ddf3bbc361518b87e22dc28c3c04f081945ee4f481f31305452658380891399433635d8696832f065c66b417f82ea1a74368884902ea133441c91490aca05fc8bc8451004e006c8665179817207228bace59061145ce34e8f42a2d71af484c516380a2013427c43e98c660fa2125d0bd0495455636891538c6a1faa8a5c6371e8544de34c86d105de1ae434b51158d3618cc7a1511387e63cb473cce790fc52ede2618bb6a1e307e40fb88f096671ba43758b3282eb05d47984aa39546453264ecc9d13e92d561fb83f316a943861aa830091cb2fb43738b408917122c47250d380a2103a6cac3f718d135461fb8c2fa30e))) (q (q (ReplayFast.packedGroup 6 0xd64174803302420c6434e918f05ee401c7b082e902421b0418c879d02f6133c27584550dc61bac7fa8b2f12962bd45838063086a0fc46d642f780661a748c786d105d204841ac82e90066048417b869d231e0c647b0853319b6048417483190f3a05ec34e918f1e8e057c0f784cf09d611547fa8b2f06de1b9c4fa8b9516fa264421a8bbe86df2c8c5828b4f15e615e41b742f78da214cc34e918f05d2048418a869d05ee0d6627a868723b50bde2a4838480cf15e4033417f898625aa019c033095a0ba4177817f095a0bbc174868105be00cc2da88df0dd6463c17b88d911b613141ac89a514e607e469348db938229e457d81f918e9236650889f7141613143538ee685ef1a048c782f6895b00cc3608ff500661bac01984ad0dc62732256c03311be12b446c86c10dc62cbc89881f911c215ba256c6eb0d3e463c25686c10dc62cbc46d8b06895b14cc25686e3164a3da458348dfa30200ca46cccad11b11ace15b83c482ff1bac50c89c9150207e486f82e102fd0d662da83588d5b0b848f1409190121b0a033c4c71e8900ce01980670d02463c17782e905ee338c8988091165e2abc0fc856f0b170fdc8a6409193e22e445eb8aad16960fdc048406785de0ba4299806706fa3bd2033c6ad0b160bdc35988df00ce2d5483b87bd0e96273e30589ee91bf162c35682f705d22a1c35984c505de0b7c6a88c2f23620fcc8f189ce8d6743f417782df23623bfc8f181f711e91ab61748be50b160bdc17482ef05be16d446f8a87098a1acc356867707ee287a359ca2b147a28041fb86b285ef0ba417b86950a6605ec62685690b1246aa46fc2e921f5162e340918e860b1b9c4ea417382260c12048d1891a8641da019c173012200cc7fa8173012200cc46f8533095a162c59788db0dce2c1246fc173012200cc86b44ad8b0e337a019c5330b42063436886990fd6151c33186590ff210242d7858d0b0e45b422981990336237c87e8b551dc23af47018e2f1dbe3b7424380d5006611740468d090959237e29985470da21fac34c87f922da066c0cc815f0b5e161c2c684530ada102433188df164208344eb84c511b6156c61787cd07e625343c88e13139d275e5a88e031dbe27cc76e845d13ad2c8629985470da21a643fc85af0b1a071c3058ef519220c643e9839b03ba2c8246fc5330a8e1b443f586990ff245b40cd85af0b1a071c03781c50cc63bd48df80c7170608341be83b907361c6446f840913e6253c0fa8e7d1b0a08fc7384b838a66151c36886990ff2071c0e291bf0b5e163477a80c722da06643058c9106321f4c1cd82631643083c585c01b08352b8e58586e7174102460b991551fea0244557c9cb14ab1b9c4fa40918122435c31a86d11a562cbc89881f90ade0fcc4fdcb7d0dce2bca2b7c56f20ed27ce79c8e868abb1a7c8c74173972e05cc2ae458b97b6236c5ca455da1ae15745978ff511b645322aecff502f60e842ae8c8511b2162c86b48d982f64674576458b82f60e741d082bd15da00643ce91bf0d3e0c4c19b8bbd098214cc0bd88770216094427187bd0ece308421890cb0b1230da2aec5330186162c6f090ca86df0fc42ae4173a2da057c0bd836f02e6019c87e89f315c613142bc855b0f9a1eec83b83f711b127ce5c989f314aa41dc0fc87bd0f821d2c3b985d70ce645fa0b9c36f22da05ec0b9815f22460504204911300ce27ec5aa90770f6e1f245578bc515c71b9c5904aaf898e156c2bc8b4d155e04dc1ae8e430d92394a4fdcb99175d0dbe8b6817b13f62a1c1b7910111b646d45c2436fa2da057c2638b830af20dbc46d855b0f9a1eec83b83f30dce2b8a1b7c579098e156c3e686e70f2226fc1b78a0c950f2a1c8bd8bb8950f43b45c389e31742290c1fb84c303f239e24fdd16d02f605cc0af91230282444c5ce90ed13f62a1c46d91b58dce2be2543c6e7161127ee2bc84c713f6236c54349fb8af21b9c26389fb14e945ee3738b18a1db43b437391d8a1db1b9c5854b9da2da05ec8bd8b83173a236c5c24b83a2da057c2638b8311b643b2889c6b917d60ee41bd83130696182c7c250ed898e444c5ab4b8393ba2e0c87691b51dd145ee5c38bb913c62e841fb84c309c21ef43a590ab03ea25ea8b6c79d073a2bb47a7919d06f60c4a5cbd1551fea14cc368916d0c6a34ac656917b010a2cbc25c91310dce272c59181f90af22e5c0af855b236b1f343c88d2e972f0e841288b96a317449c1404cad8c6a32b4299516d8a661b444fa86351a56295c0fc8cad22f618d43688d2b231e066c8b6517b8c6a12dc23b8175092a30328b6ca571762448c3ce8aed003204ac0898c48995b05ec656839d0742071c2c4858b197d457e69e87ae97332e6454b8579098e27ea876c1f512d13da62618d50950f156c3e687bb20ee0fcc4fd8a86977f0b345df4b5187ee0fcc5a844b9898a131c5cd44b1897212c40634e8b83ba3da2048c6d102f6134c745809115da0e8435f869f03d12e965d28300a12f07e48af8cd6a1031aec34b85c58b8a425a1acc6a706b140be8c8802881230244745501587f613e27b0c4f90b2701442068591804e083a048d12302f6134c66f839d15da15a42c9859107720064013845101223332745c17b1d16337a419c833169d3b8e8a88ebb9ee6286a745c5931909157666b84350fb61f242ae45338a66) (ReplayFast.packedGroup 6 0x288a5dec6cd1f4240ca5dbc61304ad2ed6863802a97470d2c1a381bf02812e7634d8b930d362ab48e4436b9b463adc11f8e9e815302a41e386330d360dac59c8ba30dae1a3c8e08b9d038e02842398baf88621be25d1c9d9078e18cc34d8b9f8dae0e1c2c04b9d896e31ea5cdc2c1045d2e661628656972f126420d417182e206cc08447d78fae27d2558cae1074e2ac25c9c2e71e69294e226881e8f6b1ed41a2461b86ea0d7c495436b8152181c319869b01360dac36b86cd0d161b3c2f38455051e28a44d88668897312e45db8b9e86d7026c0548607078e18cc34d85bf0bce0814144828f0c361b5c36784a1070e16041b58b911452185436c86130dc6294a5c8cf9b08a502a688a860701512e0e77889e71705298635e84bf0d2d273e4e78a609707045c18a4b7d943a418c5624b6387b2279a5a6cac504a62d325aac92b126a0e9c4a5492d925a40b448e49e193c2360473b8e6e94a7441c5294b519d723a0c1398eac964307cc8314b0986962bce08186968faf2fcc1298ae081530f1c054804b0fae036c050846b1b660b1a556c6bf1eb12a1e313865104cd2a0608b80288faf02a4319869b0fae0f6c23589590172431c36b4a6d870a0c4a4f3c2eb05da00a24e9c3ff14d912fe17884be8faf02a43eb8633150219a23ebc04b0fad14be4e989e70a5e276a288c5110a121a5a540c6330d3628a61b886d6910718cc34d888293b30dac37189d894331b9c4e549e194522782054c5e5015112fe1798028891f123c25f492d87560ebc496440b858608ba1b8cf77005502a604d86330d36186c05483db08261152054c61b009602a41e3807d0c661a6c20583ff0dae1b6453683870b0227641b88f73143129b60908a3c94c32b0c1d78a828817186c025809b078e18cc34d840b004e298414a826f0dae0af40154a619b661b5a52ac31b06320b9c1c24a23944647345d14a41837e0f0a51ecf1906320bac0144a2b9502190453f4a199e262862514c245046e362a512c121063502a6319861b0152197414a40a98c661a6c05480c3092e3f8c1b7c02b0dad0d661ac836e93e31afc26b82f30d2d14fe26385791edd14c64f885310a7d288604d847690671a541a3436b94420dac4198a5694432d3c1b88a1c86d70dac8dd49f387520eac53049f196fa2ec42978be28a6314d42988b7093df0da448c49e19d2639dc6cb49d99d763dcc1b68948925327641ae83731251276654183611291274655a83af14e9273e1d583a914d925ae8d8890506ba241a46fc6b911bd238607d80fd0d2d237e179834691b71a8c5e1481393ee0ebc50146ad86e2289230dc69b0ab718c444143818a6e2daa1b7c36f16290d6629c838084c7004428e853306b20bbc8df855b0c6a12dc2d781c705ee066c1d08aed073a098c4098f570cd1156e1778cac870314b4584417582ea14dc2928b6286df14945914359802214742998635096e463c2d78681038a32b4642819b05ef11dc60684431e290b7e29c854113a105d65cd852b16b900ce81b83008023004401982ef06de0d62019c0110d820bdc019869d231e27bc1ac855b0dc61bac7fa8b2f139a2c1c0ba81f9086a3a243ce861b05be0e041b88ed48c37057c34e918f160e2c940cc84c709f63ba41f58a2082eb47140ba455b86b200cc34e8533231e004436085430dc61bac7fa8b25160e2bd42da83710d4a3bbc790436f8d820dc437186eb1fea2a1435689cc86b3004436082f722610b7e34e85331c66132c1ac42138b6a3c820b0c2510c35004617b80330d3a27648c780110d2a0b7c34482f505de13d4279810b023e0fac8d4821307023b8c74088db227e3b540b0836f13e207e4529436f886a290484b89e082c305ec2b4401180661a7429980111c66132c0b083598d7e06645de4161806614cc00889f31c650046019869d0a66463c4f7912313b20bdc0e2814102c23fd489883590ab6004427a896b0982057c1b740118a6607142d0818d0712067c0cc879d073a2bb472f8de91c6e0ee40138011095a115439a8e8d1d121cc4067845d1e0d156e299869d231e27cc1c08ee309ea13ec7408169899e014420641618a662764019869d231e27bc89181c50282071c36886d705ee06341c4860b145213d427d896b09821a1c26783eb12b2057c36591a908aa1fe432c866300c22fac2d7820d072e0ccc2b6816117ca273c3ed87c90f86156c5da8f6f17a5058646f88e102d2184c0b08eaa9453182c0cc8aed1403009c20e49ef8a6613340bd8aed004e27ba4f9c1c5033232124ecc2f700661a7429985430a92463c4ec89f322620d6451482ef12d605ec7fa815f140128a629989d905de00cc34e918f13e625ac2a482f70a8605ec7fa913106b2057c51484f907d62e9433a836e94533fd4898835909820dbe597836f16fa2e541f88a1f94423ba24f9c9d9006606644f94a0190660dbe59786e706dd27ce27682ef0d3a2bb45de8027214d27be41c8c830ad1276617b85330066152489783591fea3b8c77f82e115061b9c558435986b207e452a461b8862186a4ebc0b7016a0f124e4c1f903ee24024b5caed003221da0b4cdb91d4e3b047588e07005e07540b448e19b6a3afc7578e05005e075c0b448df9cea3a243098e8e91b727640fc8a2891b30f6420e44ad896a12f46664359a1e2286a17bc2e90066048434e86d1231e)) (q (ReplayFast.packedGroup 6 0x9ea405c0830102202a8aac4f1081d31ae040807f18d5450e63f89b108ed0be6013802505f144fe31b87eaa0bb100482e8c50902302040418810a1a318ec20390d0a25f0a6406d809e9e131bdc617804d220d0a0614091270bad32be3718b248ac315847844a45995e199c64f422383aa08ec11149e58dc625a24cec911148a07d44ce47fd80a21ff420748fb91f627940f9897ca24719cc18041599ef2055c0ac86990d3e0e1c60750e9884e10a468e4221854208825eec46f182114ee0ee8f068873445421c452f8d3e1a6434e853b0d3614bc0fc8ba921d22f7288fc69b0d3a1f5288ac6790cfe06dc0d9851a978f1b9c5e342d781aa0b5a889c6bd069d0e4617182530721441e1308265041d17b635885eca203142c377509d8ad242742b147f380321fca87ec047014943ee1758312a1db100427949d393a600a215cc49d05710cae10d82e50655437e52a8386a1bb1b4c14a8bbc8ccb1a74209403f807e1992865cbb507b600aa854ce330a86425e02784f29eab3cf42618f54871b0ebc172838c9bd3170c6f4506184f20334797505f896e11ca82cc64d17fd20ce343883294ff2d2455f83af14fd415e06580649d7b1ac410d8ebca067123420f4a4b81ce16ba4ffc01b00d524064c3891703f224024d4c1f303ea292a4c9c99313fe07cc4d4499383ee07d44c9502d81e205aa7fbc1e904cd3f4e0f182d29f7f15540c24fb183120eca7cac025002e18bc316840c871f0b941c742d7854a3e5416b4fad890609e4658472d8e5a1c4a7c1c6310fd53dde0f182bb0459293e07b8a4f027d32b607f8cac8843124c1f0842088db11b44b285e69dc318b47704f738c6e0a527b0c0f702853d7e16182329eb306fc0a24f4f88fe12aa7a3c11109d13d160908f6c9e73459c274472b8e561f023ebc69f0fad3cd61738f469e273b942794f0780a22f4a777c0d509553ba60ce8184864b014c1924ee79ee208c2771c5fb0b3107ae135826703d61882770c5bd0c453b7e1938ec69dbb03440324ed58d2a0e72760c61f08a11bee17186fa9d7f322c2f74ebd85ca0e9c1954ebb8d3a1a5c27683189d7330b4130918c985b18c461642d7854a0b5a1dbc1a7076d37a63158de89d6f026c5fb4eb18c7a4372757c61f223d314631c8c509d5b033482c4eab81ee379a753cf31005533a60138ce89d1f08ec7fb480f901e41ca746c04f1e76049a743c10f20e539de15b914285730ae46794cdf80fa020c23c4bbf82762d865cb851a955b04ec1a549d3897e2ab246ac07f010202ec05e884f16c1199606b80a0858f2bbc3208af0840f1b9c43540a98d261a141a4403b815200ec10382c7040a18cc14d86070d3631fc33242c7815200ec10382051dfa445466f8bbf080e274a103c03b015218cc1638207080211ec1c384bb1cee337c7d888d513b2160246ac40111a939de20086d111a9081e4ec9115007602a4319869b1d0e337c10383871ced3a2678185809d0f00ec16380a907fe18cc34d85e505361b5c4418ad50d9e11546d942c793b20b1a741c64d0ca609ba332c4770cca39e67e9802a858f00ec05483871cf23a0c1038f030b020b1a741c6330d360a6c16d8e8180de417a73cc387007602a4319869b222a2efc1038e779e06417a3c1c0b70f0539d60d88f7e8257013c0954ab195622d3a739ce970476366a229c45300552efe66f86330532020434d85db177e415c36b4e5f8b822efa729c02902ee0e7a66fc63305320a6c2f382d90b8216f41374b838d7e470a46dd0a911b528a614c829b05b209ba1b7c209170500ee054836f06a2337c59c86330d363d0c36b86cd0d1e1b3c8e0831506263c0c08b8201079600ec015848b14522f4c23d4e3786f20d9448e4e139e9e42ba66fc9d906df181c1b747d785ce32d21b7c36f0a3a02a4319869b0fae2ce436b84b70d9a1b3c17bc2f70b5d1f5e3eb80a90c661a6c7a186d70d9a1a3c36791c114523c0c01583cb0077269c01d857a8faf337c34d86331e86384c44187d699bf0dbc644c6e30dd6150457a4b7d8ca2337c334427b84a609ea50cc58719112356319869b0ff211ea1b7c6070d3618cc59c8f430152220c1b784b708f611dc1fe9061218e34ac50c88d486df220c34d86331e8602a436b86cf14520dbc0158fcd134e3ec46a148d596fa1f5e5a789f51322295c57087d7059a07cc46a8b209c27220c34d86331e8628663718a191fea44c43738b47158625242dc86411c0f094c5908f5f0c31350e2bd803b079528a622990b517210dbe319869b0dae1a2c2f38f4314520dbc36b8d430cd12df63758b4916fa1a8c4074e0387fe37c626784f89bd31934311436f934e0dba6f2c6bb1eb137860da8fcd039d36d603f808107412efe3198bbe9aa33b0c76786df1da12f1631985e7009e2f126a1cf831779349e6f28ea91be209e47394bd381062f4a5e2c633178a45824d1c3ab0752268a5dec57b00562ef421942dd816602f416e4b7d943a252c4e681f316f9338e2698f3487d30fa42284cdf85660ae43114cdb8566099a666c253071932b60dc814099070cdc1ce4c7b859a093a63ac0c11f7d269e7e689a680773eb401d82750941200601b8800989b07741364c2f85d20c52606c0631b612fae31985bd0cba188a5ebc3ef170d2f4e1ed8028978b0f6c2f34bbf8032009c8b04a23857a09ba298c5310dc6) (q (ReplayFast.packedGroup 6 0xedc6e2865d1ba9034e0698648801f17a464d8dcf031e370402b81a3018632ac20d8c7f07b2373403d8c19001d32ae0c78dc1055a32aa64dcc9b196f351405a806e995706d46e44c9b876e321e32d8dd4986b03443338dc491df07a4137474181a219267bc8d44831f3de40c78dd5076e35120c7c74103b6078c6e181e5031e06c40da8dbd074637241c5865d1b8636fc6e2829304e623ba0c7cf791a8a0edc6ea818f0c911d0606082d28c9336fc1228c34876f321c02981b3036206dc0da8dbb1b7a374c6e483b71b82192415886df00ee068c061871f02ce1d0468d4c87891230f46e981c119a530f624484871ba644046e643b780aa0edc324c0d101a630f46e243b7836a372415881b71ba61b7c24481b11b7a01dc0d180c10b3e1c7c84887410c9217a41198d15063a0edc6e14c6d9eee01e46e14c5381a60c9261ec6671b9d02be07280ae987311fc1e9843c986b19746e247f59baa120c06a85e9053a031427e87f51b7601540d582271b820aec2ff8dc31a1a1c9c32286490c261b7c6e68dd31976142c61a4227835601541938009203e3fe4805800d044d0026004800b1c911fd620a87f4986b161c6378dd10c1614c23a4c2270e923e5a5dbc06b1a892bce0808af295bb04fc6dd4ab19b76053c6e34aab99922aa623f84831b9a37542fa842094ff0f7465c4a69853a0a7c15082a51b8637047e98dd494cf034c0324a1b87a601846e5471780f241122b8c2a100ae15c483c903903a6076439382711b86191464987170c220e4c57647f58562120c20c841b09fa146428785e91ba6374436f81af0c9233e439287f4939f0c4c7b689b9809a049a4d6ca7f15ba0e9c55549ab95522d0c1d38ada934b268c53e83af1579268e1d583a914cd266653f83ab075229a24b2c50d0a0e1a5a44dc89b134a26b41d789cc9137268c4d583a71371145e28985171ee1225e4e78ab0909f29ec1d78aba8ea716cc2f74745a2ee1b8c37489e88e472c5446181151435185e25f8c5c896704f4255c6bf0a351046208889b0226225a208c10f022226620fec4c70c2d07ee60c8e2c81df03bc718845f1b9d03be230845b1b9902660398a5a812b02547bc91c0812b1a6434f8387012a0a1425986990d3a1a7c16d82d923a2314c4ec809919b201f402980af036611f416881c9096a06340cd8d03190e213c06980ef23a502560fe80d303f618dc04a802f0d321a7c16d8271070e276461a841101161c343828065047633042fd896488231a7c34c89d9070e1a740c681c90252314c0a481b318d907f634c869f070e27643338d0283f7025434d869904e2199c32e860f0bd2104461e8d3703f617ec66541fb819600bc34d869d0d3e08ec0ea8fcb0e8a40ec391821d011607ec0fe8459031a043c1f8840902523162208c69909661a7434f842508520e1c4ec8bb71a0a04ac2a78c530a1e02660a48c6c812b1a6c34c8637012a026461c849f0822109432e87530c1d104604a8c351872025404c82831a721a6c34f916109660b6c16c8271082212ac2308bb78d321a7c5db44ab81a61a6434e869f043a1c4c1c389d9030e12aa208c0d30d361a6434e869f00a2104422c821d0e260e1c4ec812b0957314c3988149095631b423e80ae9873026425986990d3a1a7c1c389d9030e314c6818157029234148e68c6c986b1a6434f838713b230d25dbc38713b2340204cc6990d3e0e1c4ec8ca2812b0a3c61c8095084a46fc654409598722edc14782850d361a7431b8099012a026c32e87d5193632a204ccc39176e0a3c142863719ba02640258ca90cba326e64d867d0c4632dc72d8483195629be1e98a6e99bb30e424f8bb7051e0a1464d807900a61a6c34e82db05b218dc04f84590cba1f5465b847309060aac249800f0346305a537c45b14de184c3d78d3d087930e614782c914892ede14782c901a629123a9c67d04e20a0c8dd86231a3a11ec66e8d23055630e42fd8e5b0e12331c68c875303b22eda537c45b1e9d12ce34c869f070e1a7c34c89d923ae472400b801d05b642943798a6f01a6032c6818c350966067c04f4a6f803a429437991d723921a7c34d90bb194600bc16d8271004a005c23e869b0d3a1a7c0948a6f039e063461a85a1096a022c68187130e6212bc212840f1a0142968e4869f0d3642ec651802f23ae03dc636801d004619e4340869d05b209c40618129031a33dc0cf834919fa30d411680cb01163304386823b064e402c85251d7a3921a7c34c89d9070e314c3338d0301a6014c075801d05b60b640a48c6d01fe02bc0d98c8708fa07240c681a1050a336442791d3936e33f28e6c1b32091314e34c869f070e276462951c9802e0b6c03591c0a387342425549659a2a259414c51c18d321a7c1c389d9181d34e6013801b1a7146fe025911ea3771a6c34e840900a211dc1ed840e9873127c23d8c391cb6087422e8d1898970e840dd839a9153233c08988a8915b044c08888ac8ab31314625855894cb0ea41d58a64a36b1bb4372894aa35704140c1519d8dce260a8c6c22f069d2b4654c8acf074e2c5a54dcad115360e9c5925189920e43c44a1517f944e1b9c5044b71a2fe2bd43768b70a2ff1b9c3728aeaa2f70064013840ea2db132c8664a5d82422972271c4c30a46138a8b3c6390802337a8b0c015003e084230bc4350c2e156216acb2105aa) (ReplayFast.packedGroup 6 0x73a0d1c2ab02de3de46a281a31b7606b419f8dd283470e8c6e78273034637042b08f791a8a143c28c8dd11ba610a42d180030f620b4a0b7c3a31b9e09cc2b081a31b820a847bc8d45047e1d04058800f04b2370c0b78dcb0062109423e83250e0201ec0058fd71b9a087c249831d197e17f20b7c2591b8602041d18dcf04e615840d18dc105423de46a2874100a6003c1ec816f203e01ec6e68493197e031c6e482bf034e1fd437741a780f63734249859882df09646e180810746373c2b0800f02de106c65f80c70832372415f87f482df402c1398f791a8a15840d18dc1047e1d0424d84931baa373403d816f083a17a416185711b9105be7bc8d4500a615843a082730346370415084931b9a01ec8358fd1047e031412c8dc3001e13f416b8dc9078a3f8c18e8389072e087c6de800d034e05ba16bc5610346370415087411ef2351402982730926373403d871f0e6612646e9849b1baa1b7c2c185a105a109661d18dcf04e615840d18dc105423de46a2823f0e82014c007807903b21c5c686901f0bd21d6c393870508fa372c1ec8c7f1f6e106c6e68dd5018a184c16b82590c8e0ea43f08dc888fb00c42128a66858709cc2b081a31b820a847bc8d45047e1d04058800f0e7e0c742be42739ef235141398cd3001e30f46ea82c31ba612042428dcf1b9a3ff43298c7e858730f46ea82bb8a160a4e2fa8cec84e702c400781410a32374c2408489190e373a099c31d0162003c0998adc834709cc6e781a30576370c1618dd5018a15843a08f791a8a3b8c2fd8dcb18fe11f46e6427383460aec6e182c31baa15847bc8d45184e30942fd871d136231fc1f28dcd0c52184c13990b31706423419e8ab084e7370c1648f791a8a36fc149824504e51816173837b062909ce13988fe8347068c6e7800f091a031c01086018bf626c20d1c5fb034617ec007849b1ea117f66e4857d864e2b722b0c4ff1b89145e1598ff289ff309c612889888fb121c2128a6e88833dc411742ab81620aaa0d1c1a3092110fe0728dc480070a84058800f0e0a402c0018cd3063a04fa169c741095d089663f89b107ca198431042238b7a179a0c7c3d9204d059624a856081d70c743ff40d3893a342a058c0d3016236ec09980b11b76034c0c78dc1064e372437a8d4502ca03ac2f4831d05a6003c1e282b7057a37146e18741047e1c5a0c7c5fb01d50596324847d01d6034c18e80b11b76009400b801d0046003c6138c2519a630f46ea81650c0217f46e083271b920b1406383bd22222aaa075c0250836034c18e80b11b76009401180c5017208d46e08327064637246e387d30839034e0588dbb05a603ac012818f08fa1264249848d1ba637346e781ad00f6034c7fc84fd083a063c24c8dd3016236ec23e81ad091a373c06980eb05a6124c6e6807b1ff213fc6e884fd00aa41e437e80b9002e17a40358d45029e371c2fd86c91b82153c7c78225044613446e1823f1b7e13e48048dc4831f063c1d2cdcf0747309c61287f8831f009420c818f1ba63de41d18d44831f034c012841b0bd2106426b84fd016236ec16980eb184e30940d684811ff201dc0048dbd1b8204141db4003847e063c001821e874702c419fc50b19a5069e24c84931ba6155c6e640b1816203140d340b18162069e0818101004a309c6128f2481630e8c19f8dc1087e0e946e181d908fa02e40d38dc900ae03fc6de807705a603ac24c84930936374c6e68dd50352155c309871f016202b41c4879f14363514120823f1b8e219c6e243a3867e370421f83a51b8603fc6de81030932124c24d8dd30ad637346ea81a90aae184c1d18976887f034c6e78f79186a35121d2c0ff1b7a10fc0d483a4887f124c07f8dbd00ee0b4c23e833f1b82015c2cf8fe5093603ac0118dcd074609bc1c48f9907490e8e6e6847d00ee0b4c02b871f015a184440f83a30aae0e9624c8dd2874711f40128017088210fc1e98459081a372a0d3c1a7020604040128c27184a29ac7db41a7803a003c0d380c901a6031c2468dce834f375407f8dbd034e0cfc6e0805700ee0b4c1d183a50b3e1c9428b84fd01fe36f40d380250a32143c6e98dd10dbe33e44d88dce8a2f009420e43a5820203fc24484871ba6373479984208747003c1d186bb0d7a05121d1c5e91baa03fc6de81a7074a0cfc6e0805700ee040c08082d301d6009400b8023184e309434b85c30b76145c6e183a303b20e2c2be87a704b209c43098dcd0c0a167c38b8fe502de083c2aa8dbf1e2a07d46e986df15b5181608080ff004a12242418dd31b9e3ccc779457d80ee0b4c075875920523f94835816f090e15547988dcc8a2f0e74137433f867e04040818c27184a0d0c34b80230bfe08ba1dbc5ff0c0a1a5a19fc02304590b4e1db829d004608b41db82d31baa0ac46e4833f066636ec6e3814f0c910b4e1db829d00460b4a1dbcdc1055a37241508dc5003a33dc6e082af09363752155c00f0281068e5008c27184a145c6e981e503ce25946e881e3004e006420d8dd51b860aac03c80d30172124c6e686290c262edc2d1848300a610a45b68ad316f62d9c257857d0dfd063e11f8edc801f32dc0078c9b1b9e030c2128dcb0b3217d41db8dd4801f326c6e7800f090206dc6e9400f9936373c069800f031e37040d18f79036206d46a28dbd1b9201dc15690d9047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b265dc35b1d7932e636890dc916706dc4594cb789063bba131c5cf04c500462e780109963116c61c4b6d8cfa2db2655c2891d15326e7ce8d42992b18d482f4c878d9a3e0a639c02d20ad235601088d491b71b0446d4583833e160a2fec1990bf931b63159058988f132c8544bdd81ba2f7261ec02119d12c261798b08950f18ac5434c358c6e28a2613c4831961019e35580668fe30bec3f84bbd8da22ef246ac01511a92e4e34f8b9296fb1b3c6714a358c562df246dc6a111b505d651a8174984b16fc8d04c1985e24642608c3d91be120ae377909508ed189e3108627093620aa1a1c0d918210cf60268f6a846b0094013833d027e050c060841504690cf619e834314092fee06690348c3f0afc30f8c28976f1a1c8584711835e1b7c3884b9d8a9216ba5b6c6850d261a2c2b84b67823e04642e24b598a8a21e256ec63714c52b6e554853286571ac419541ed845207b2558c2e506592aae31e8a62955318f47a14131826a04c47e44a6f87ee43cc535cd350f7929a611b906094cf081452a4a358a8214b429c8b588f3f13c43cf4a21809e455250dc4cd1ad61b3c34e8e330a86161c50c8ad3215203e41ed87ab10aa2fec177916b18fd25de2dd90cc92bb03940e7495385f228124a7c739061125361a4834b0582110245bc37b123d22a618986890d95226634687ea912716cc39e4305860a26ea43cc4cb18b613cc02783d90819219e1738b9c90b318bc7a142238c5a088a412c74d04991fd60fc87dd0eda448c2e947e7841a084431b90848fc3043c08988b680670b8c01945f78bee3d7a3d3cdaf08ba36b238bcdd71c9d1bfe37f871712b91e7e027912b081d1d661b9836114e11d0650284188e7f006401181268e6b02dc42c4717929e1bfc1f789528e03013c40a46ff929a253a37ec8a90222043c51a46f581b2028a35dc11521b5180e24286028ca7013402481a08ca303f4892464f85ce1f5c8174649988608140b7464781f206122fec0f92209160e06c857d808e027a2b8ca05083915860fb91748a7731cc18c45238d3e279c5da869689ff27cc53b443f804e099c13682bf11250e260fb8389061110ee0118017041d100e8c585d287af1b3443c43bd8ca2193a1d2c9e706310e8e20184f8871b0b9c1898c5d040604ec01443899cae175219fc1f71dfd0ce63608b2e864f18f414d42d785ae232c0878a2e85af044408988a485a70b4c7088e4502aa35d2169c2d31ac2053c71342d3829605246d042c38d0e1a541a442ab8d364042139c0c1045d09666db8db90dbe36aa116c075053e09d481c421f899643b20d3c11503473fbc274416f8c76179a0b5c2530719059e29190f28267057c61540eb8a5a1b0a058c20302460c62056c63d144100be24081af0f19003e1628fe0801b11ac8cc400b81f23ba2002c481019e11742ab816b0e6a3f94056870f087600140464009888e18bc5ff4003800605bc0728a691b89000e00483a50902374c0018f791a8a0cfc55440098012370400680031b7605bc05b8f791a8a003c0a78dc70666311c1de8c6306f900260588dbf03aa059c00487011fae087c006816f01923de46a280530266002c3c64009816236fc0ea8f791a8a00bc0b3800d000636ec0b780c90172309c612806519a6053c6e38cc901ca11f46e28dcb0346304c1ec859909fa141c2f48f251fba331400440b182ce05bc7bc8d45016233240d3870108fa372c07586fd045a01e403d8dc30a763732116cf791a8a05bc0018dbb199211f46e58cd301923e4c43a8dd281d7059c0b780031b763de46a28cc9034e1c0423e8dcb00a208b40a78dc719a603ac10f422d9ef2351423e8dcb02de02cc05881d307b200a20d3c00d1ef235140018dbb02ce05bc0648053184e30947eb800b0f1a04cc0d2821f07ae36f40e98dc319260a2c36b400b80f201dc0058dc31b7a325410f41a382de000c6dd8cc9035a374c7bc8d45084a10a46e588751ba1059e0b78f791a8a08fc21f400d82de10fc0b38f791a8a0034122823f045a36fc0ed8dc0801b05bc0648f791a8a014c0018dbb1b9206ac0d3901f20163fec3c68701017209646e581a31b820c9c39f82730bd200347c584fd0fcd068e0018dbb1b9206ac7bc8d4500a605bc06481a70f1a1c0412c81a2834f059c6e480031b7605bc05b80b100f201ec0058dc31b9a069c6df81dd1e0e372c11682590e023f5c1398f891b8109ce193821e845b05bc05b8f791a8a08fc1168dc084b305bc7bc8d4508fa33220d3c167000636ec6e48f791a8a09140d38dc1064e20920d3cc6d02cf37240b381a71b81068e0d18dca83c713f460941a7834e01e46e181e302de02dc24841a7800636ec0d5816f019202dc7bc8d4500a61e3438083a509fe068c6e28dcb08fa09147d38dbe834705bc05c8ee282cf0c740018dbb1b9206ac0b780c901723de46a28cc901ca371411f81670346304c6e541a3806211f421283250e02002c7eb821e82cf3de46a2816f000636ec66982171b920324058800f09fa1afc0b38227069e36f42f482ef1efe142c793400382de0394155850f1ba23de46a2800308520e92001c2ab0a32374c2878dd11ef235146e281a31b8205bc06480030f620e8c6e784810b4612ba0d1cf791a8a003c058813f0672371c155850f02b637420b7c16f1ef2351400781a31b7606b46e98cd30b52) (ReplayFast.packedGroup 6 0x13e27e9c1111115341e53185431a0d3f263718b0686af28541ab88be9d6f1cd460b4e3d941e0d5c45c4dcf84ba3f6a0b8c143028a04040b84c5198a2459c7ee905c8ba33c642e8816f0d2602c26e6c3e309e505f600e817c9b5f16ec7e94dad81aa36b2280c6ab0a01134652e84d09a6f1b346e6435786ae38f20ddc1bb1b9d2e0e25b8e849167039c4594a6980ee2e0a1c9c3931b5d016e369829b00b60a62098c0550261273e1508a68845b1b4488840cd819a08b2327c69f0c9d192617389ce855b0a9469b4227855a089a002c1a9000910e607384388ba33bf4324436f86de2c4a0b0cc6f02c23ada1f6c3ed0b6e1742685c6e31fb1125629c8d0a88a31bbc01543a38d2a0c341d1412d9f921144061812d09292a2e1f98a8aa0131a7c2658e33188e046c8404bfb80ea2fea553c0bd154d2d8e34f8b632101390634f8c6b2131323e34a83a3a02a0bac79983a313cd2ac61d78ab097770804716417982f22862147c28f191d05ae0b58b16976739040a88d9a935b160453146f397662eea294c6f30506312a0bec025002e14a41cf825b02fa031a4ccc999135906060c09170969b2d344e64b1386260c6c08e89e68c372a044f3831486c7186c4a58363150905ae0b589be8e231224388416b956a05ac58949b986260c5421d89b89c5b0bac71650058dd63ff63718a848eaf1d5c2324ffba00e1602268c1211c0635a427a84d11de13fde1ff82eb1e65037606e915c9fe7271459f816b15793fbe47081269fc3135c5df4fdd8b7e17047994fd98dd645248864fd78996150c25946239f1e00aa205cd150816188a5dfc6bf177d3f4e2df8d429c371b4470d4fd18dd6439a7e5c6ed12892f261bc83771285083e013801b041d0b0e161844097772eec5e44495a13e12547e441eb83d618927e4c4cd21393e9e47c890e9f331a7436784cd0d2d3e3e6d98c9a8083010427c4f8b8d3a3b945304f898032080c18c8f83808e30d21dcc3b90776031a61ec01b18793dae3718f5f8dd6252a799c1231e6506f62ce81bd0ad13b0614a8ec1052d3d6604a8c7499f3311c67c4f51a12e13d27a7cc470a8633e62068cf89e7b15045b24d198d9a3462799c11b00513c9e656834e9e430a8c0174f0d81ee0d2a785cb0917453bfe26a908096bb03e4093483996ba20e257ec4c515fa41ca777cee313f53ba62a18cf89dc71b8c77147ab8f56105463f4ee38dd62bd276ec2971e3a3b06024821083d307a41364ebda2360d3a745c69d1c3614740b44e778d3a0f5a6ffc2e120051d1e3ed8747219137f61298c2086170c2c53f44cf89f2371426884cf040607fc0144d4f85c6478a22fc45f1a9e117422d8dfc9a9f3b242308dfe8f4f1e9c6a7845b08c2353222fce011da6117c7654e759cea0682479c8f3121105a60908d6909f605a427a4e55824230ba727c1f9006523ce0fc88f285f30be43a04e4995e60d3a718c27911e538b639f83189c470614323843b18c5100e04484028fd31fbc3f44e1b94b20f5c0084e11908e0da48274e0d8c7a34aa42ccaa910b2098a13dc27b215537c634f83d69bbf0cd47ac40919b2a02421c7c163071d376613d8d2e98df18f404d829884f709ec3f24b7382163db20cac089032902960528f0d0092088a5aec5a918dd162e5ae858b16e5375e19486969bab0fdc5724dd3836206640e44dd187f613ca6e7c3971f812a0608e8a809a9703dc0a04af395e605023d3c7a71a9537363178d2a9b8b371418c4dcb824237146194d69824235a46194c05846e30126e4c6351a55356670d8d59047638626e3c5251e7935a634a84f49acf35a411b8d669b8b1a5427c473d8e961cf26e1c09b064d370609084f90d2a0c526bfc23d1afd36fe35a86ca9b7b18dc6954dbb8b66222c2ea4db9848a363a38ac4cd0e2936de34b83991fed2b1e0288ac69b5f0af447744e38222138a4cec45d043923ee47d899c9a1301fc86a427b8eca09ea5c1c07500f6377a553c0bb18d60f0a4e9c47f08ba12a4684808e8faf3b9427c44db9706274a1bac4db09b200a21afc35f154e249c1ba8a7c86bf0d7c4c3835b16810d7e1b1835f12850f9e1f387d68e2f375c38b8dd908c239526d6c483095d292e525851a9aeb06dc2d74d618a8e16ba6aec4bd0cd10a9e278812884af0764153825697172e2c6cd814b1ab92e2e0a4814f1c452dfe7068e4102aa35c224bc4971d811f2e03b87ca872b06ec1ca91aa96a72d4c5bf83f3171535162d981f70ba92eee5dd8bde9a872e5c7854d398fe224640fa81f7134134de24191089a6b401c18d4403859a07d42014cbb88ee422c239473983ee1ce465d4d2d8b663c8265dc367202d0e3e1c78d2d1975087e2a2821e9a470df438d4d1d9d5a40148114d1b87b22e5a68cc4bf0052172c7a04ce9819e33a22c7c23f0dfd12ce2c784b291a739dc1e148ad915a234c0878a38821304ec0844d0d84a237a2525c1b31495342e2a08ae49a0702f425f8d028fab01442f287d49a071afc7ec861699d311746744cf9899613ca674c47f00d1292e52581c899c717c42cc4cdd9fde3d8a1c7c3a7071d336687186e70dda2b62669c69312990cfe171833e99970fcc0d34913922628541b6894299930ab41548e909357433c50c491386e60da448949a5934a26aa477c6890d021a3c34a88ee8a03131c2bc850095b7216456d4cc58d3a)) (q (ReplayFast.packedGroup 6 0x1b8c3758b2f1fea10d4583443f8042103c66f4329865210fc0144a658c5e39c2427cee921ad0e9e1d38a65109d35c67d18d5c99c3132c6e88f3318b530fe63f8c3f172e338464c464795da191c5f8c0c104d2312a5d9c781190a06fc1ce4b8b98520e6c62583c493e713c45c247d998fe1f6431041eb98fe07ac01389f2970b31542c84b819aea07225bfc1231e25138e20384e2968f16b40a944d989b239d2552cb8b16fd136605080b51efd11360bd84d9089a15a254dc0c52275174e2d985eb1916174a225c5c9087f10fc22543a795b22cec1d38aa493e7172454344ff953613fc1d789f3156d2be65a386e717e12b46897829494bf2be45c08ba893a32b444e883a90756297a5c0c3ef07e62e3257cc3f107e62e020adc83d04a6215a0a9c15b02a62eca546cb85151a0eac57c42ff8d9a0bfa0adce4d1b56053c763415382a6056c6b84e958d2a3fdc27941eb88363edc63f80c503d539c63668a62950f18ac54386208e9f1d3c5e8487b8936124c314444b889621ea736c61d0741391e8038fff063138f61e3831b20da0a6a589cb1303fe080c30d4cf98a863ba41ec8cf89c77258c2b9896090970fcc6ce41fb909607ea71ac66708f538ae1878a048bff0b9c34f8fef03a217fa701d01d0aa60e8c18c4de589e23a326aac5f112c91e9e2de862d0c4d07ee36685c303f51c5e32f902083f7379477f802881df1c5c3d3814901de07ec7154cc58d9a170c6624cb9944632e24edcd53046e355216fc2df0a6e276a700c025081d375631985e68faf183401d42098402179410487d6849b018c12645c18c6617042f34dc5958e020c1ed8a6c8bef3ddc2fb8ee09b7317942c94a6d93ce29b2192c3251d3e054471c432582b6053c71d40cb98a60c940658e0095172a2c5474d359a6a40346c2823f1cf934d674a8db91ce1341e0278fee8b23013c207436b8d3e1fe2191c5e50b210c861b58241864208f41208d988643363c1248e94863f0c8418f8edf1c8d0c7e191831f1c990c861908ea48b2316442074c55804a006c0934c2185d2318c576804f16b92eee2fc8740839702dc06081ca948f0a0c5234b338492091c1208e6c95ab23843244ac7809e014418d4a9d9ffe34d2536cf330629222e1f9888b1e5907461898315009a07422ffc5ff069528961f991d521e91d363a6824e9437310c25f8f409433325422bd17908ad1fee6ba87fa938738cc7748a190332286a17bc4b705ed171665a85c514c124e633884e6917f020403e82988a773d8c83b810b07d614ea2f6c5b90c8217b2426c53501211cde1f88dd48d5b2bdc83b8afa8cdf380c6e28407147912561e38ad505350e960ff83a486df0e84625864686cb1bac24a409f99121bac04f42db877e33fa0b3c16705b5027e04f903e860f07dc183409f813e40121afc3010cde1b0a136c9e7062505ae2dd8cc482cf370452e83ff06dd027e375809f0c0e1b041c2809f02d60d7c3568f6b02ce1b041c28365177608c439b826d0dc62d345a4821b1d21059e360838506ca059c04f473797760ba437b8c2f15da08245ae46ad9dfa08145338fe90dee0c4c7fb884c89c70ffc4f3435f82d6027c1b286c1070a1bac35386c310121db41af88a302ce04a4506811118aa40820b3c63302cd0d7e31981671539065611880191e0505ae360803b013d058610d8a16813f1a9c360838502c2027c1af86c310121dfc271816b032a1bac35641958d4e1b0c404873705d21bdc617855d0f3a042c0af86eb117e27140ca8afe909b29547168f83109923be3678dbc82cf298c0b38fd889c71bac27147ef847e3aca056d01917a602b2271c6a70d82027c1af86c310121ee43bf8161070a05ac27186ad9fe62d0a271c2db161e2e241748c2f0f3a042c0bd8f6316510b6e5128121158e37020b5c1610d82027c1af83850c6e34ac3478581200e29b204fc6eb013e058435386c1070a0d9436188090fba1fbc6978d5703de0fac37b86e902d60b6c2718c95086230843718b4c85b71a9c1b286c310121f7469786e902d6355c1f58ee905b60d5e3778c9485b73b8c805821303ea26f20b5c9c303ea250204fc16102d61a9c360838506ca1b0c40487dd1a5e07bc52a83130dee1a3c1758c35008e0b6c706809e85b718dc05b82db11de0a520b5c6eb02c21a9c360838506ca1b0c1ab88090fba1dfc0b544e389c607d44df80911379138e49d8091127105ae69781ef144a0044360816b1e5a3bba1abc6c10d4e18dc36188090fba34bc0f78a6d0d1e34aa0b0c6eb02c1059e036858082c31a9c35686c310121db43ee86c1070a05841ab816709c62a745068f2d1411138e35386c310121f743b68fdd0c6e341c59941678d4e1ab436188090eda058471e87b902ce138c54ec7e11c69138e45184e31419059e35386ad0d8620243ee8d5707d616d436091310eda0b8454e41618d4e1ab436188090fba1db47ee81670d820e143568fd10d4e1b0c40487dd0eda3f7431b87ef0b6a34bc6ab81ef07d605845998d070dfe07dc7718f2d1419402e49c8213126d3f767ee8943138a438450a4fdd9a5e3f6e878918903ea26520b3c6a70d5a1b0c40487ef0f721db43ee86c1070a3f4431b85b51a5e355c0f783eb02c23f640b381f71c6a044c49d4b338dd21b045248b33128207dc8be4167941e282c0b38a0c9fb3298c34685811ffe) (ReplayFast.packedGroup 6 0x135c0844a61810201f414b40e381c611ea52acd030786030c20d46318c6e247c0ff8f6d0d3e3f5c2a18ee914c633842c18dc5229600ac7e28f9c87cf1b3431883e717fd0e3635f82e7062607fc7b68c5503a20e3450dcf87069502b608b80ac90730fcc1f88af6887f005421f46578182030c32b4447888e1b0425b8b38888f1b0404f8223226a388451385c318da28d42238c36812f025c877475b867a1136013912886c720e40bd844d1a82047c8d98e6c84471b8c1b182230d3e286c04f43799692252c69989cc84af1d6c12b422386f2027c5328ee30d82435c29a8222944f173c3074a1b85fe0de22fbc3f30bed0dbe6178f0905d20dba0fec57903f92866371837693cf0fdc27349d38dd63f224d5c1f504fd23be0448f10909b170c53043799ed60de43758fc90dd61b8c7fe86a715ea027c31586cd14c6213458b48db87e22d6a3d3c1131c211ac62d986b0874b20443d3435580320e92183c355060d1fc60128fe08cdb3f1c336416f8b8e05ba3c7c6cf0d9a3cc403947118aba3a2a37ace231f811a8e82d8db685630ac4388416989a205a2336c2b714b50b5e0c682d68c5b044c0cb45d18d3a156a2e0c3f707e22d7a29dc2a5031514e60fb8dfe8a5b1fc4513450582762532271c2ef1e4e0e72264c0cf13a504c67b78505099204c2232c52d1e790fa626386fa86e31b8c58b42238d8244c486b822322190d0e0628f7485e308a41a741ed8d221a2c66941e789960ffc5df840707fe286a052c0a50d3618cc1b840a5814a0394441869b0c66104c03091991b6640820b7c2f103d902960f380a50c760a6c34d86d70d1605ba137c4cb18b63d441a140a5910602941f486330d3609bc1b843e98c663e6c1f4440b9c66311c2658543068746545df812482df0d0c0b743718bce1a2c36b426f80da2ef4810425f82be42e2111c1150cda446436140e181c20a6a096c2af21350296360803b014a3bf4096869302de138c1b2822307fa279a111c12d05ce029477e869302de138c04f868f0d36181c34a86891dce18ec111830d178a38f440f865d0dc63bfa111c0a506360d4447786e30c0e1b0409682e7237a1b0c40487b9014a3bf4349816f09c618ec1b8853b165d04b6096855d014a04b437a86c104be147411186070626115c18c8e8d02ea05bc35f8daf11de0cd4232425f8dc6029431d869b08261b0430380a506260d4418c826f10121ee40968223021618ec12f90d684df1b0c3518ce684bf13a429d8bd716d5088e18c863b1dfa02c42e88dd104ba2b42096c0a50632181c360812d18a2088c7c4809f18aa049c07e840b04bd04b605283190c76088c7c4826f004e1cfc2e0812d1ffe466429c426f84de30d229cca631b66160c14d4223814a0c6411186e30a72097a1b8c6eb162d097e05283190c0e18ec34d862d1f12097c7168c3504de0dc40b7868b10910dc61e38bdd08d621241b88db30cd109be568857d016e09ba12fc0a50c761a6c2e884f11ffe4132111c223009e18ec77e8c5104be3742316c2230d9a029418c863b0d36298c4248e8c88cb3af41ce440b8a3a2efc0ba40a5814a079e360803a814b181c0f380a508161a6c1738c6308ca088c73886330825119637b8c630e7e1b44173869b08ca308222bcd152111102e37186c10816115c31c869b044637542df80a503ce0b9c3168b391706286404e8017135518b618c8fff0c59115e34d840b0446375434586850d2207a40f386e30d821bac8a790d71dc6342c5838b4d07de04446f990fd1c3d102e371840b00da079c05282e70d821a6c48f83191d1a31540278127003a03f43168bbf08ae380a316c5390d82153c32f884888af1014319869b096e02742ed847716fa115a205c6e300da02947b581e70d8214e452a862d0b7a1b3434d8d070e7e1afc2058beb0a9e34d229cc5410a722d7a232c04f1a0e2d7464141e78dc6079c631812318d63c646218dd503ce1b4480d41e78c0e0ddc23286c103ce3ba459c41e7814a0b9c1bb84650632048c08d8dd505ce1a1462181e701762a9c7ae437786ee0de44a544658c0e029403683ff11063144173846511b631fc3c748db8bb63d023c7c02b134e2ef2232c3eb08ca04b43608a5488cb322446d86c310121e3c66f86eb1a16119458346f58dee1b041c240a58d820294628809f04460fac371914f200a435c77183630d4e14d436188090f723d1a2fbc53520ed029605286eb0dc63f447b58d0b06c627340fa86f5070a378a052c6e306c61bac371809f1ed6401468580a50c0e17dc5a4821b070a37aa5f5ccdb17d539ce7398e7e9dff0d8c4f08f5e9dc31b9c4c84ea98c5634aa6ebc6cd1bad39d61668ea88c9f372c73a804909b117361ee85cc86eb0dd432741e783ce310c05e822e8be717cc7f741fb8c6207ea077c0ef1719341e2de8d0704453b7e34f87ec8963305c2584597816a165a71bc3771c6d3b1e63f8fb70c492fa65c68bcf086a2fa23a3c7471a5d173678e85cc9b97194c43b4959814225646e5428f80920a3a6e5c0491b953afe04484351e351ac6358821b1d7e34ca3bbc7770fba404a0bfc4c502fd29b611890b321f5297e058831303fe29b2258c4b108ed279e31c869313ce10142f3458b94be162a738c73f0c8d097e12f8ad09c9b00a432880f70a3537461ff8f329aeb011c093409d813a036c6b84cdf8d82))) (q (q (ReplayFast.packedGroup 6 0x6441a3813d03f61b441e18fcd134e0b1405041fb8d7a145419e4131815a139417e815505ce0d440988f6d123e080c31881d118aa31746818fb5123e080c7b686bd0bfd04c605684e505fa055417385cf06a226e435e82e71c6640246238cc513863ffc48f805f1e620d1c7c88f8e815b139435e82fd02aa02f450c85cf06a20dbc0fd8f45123e3db408b811d042e07bc0ff810b06ea12e40988369045612dc056422b8b4a13a2098c971131a259c4bc8525026215ba0fdc4e50d7a0554173835107ce3db40fd822b071a07441a48fb506a2055417386bd1eda247c101853f03f50e360aa83e706a2247c10182e709ca3db40fd9007045208ac05e8a1905fa1a7c52f811b1dca30f472e83751f62128c1fd838d07b216141f888c687f70fec64a8b8308864004860906687cf055417385cf06a20f9c4dc45a58f9e0e3229fc69f0be50f9e272815505ce173c1a88f6d123e07ec091805e86df139435e82fd02aa0b9c34f85cf06a21b342e18f0b045608a41b78f6d042e2a041f38655186d0dbe27286cd06a2055434f82e70d7a170c78582290456173c1b78ad51ed90dbe34f86cd0b861a5c1a88ee51f3202c41b782671bd10286833806b014113a61b98b1489cb02f451344a785ce0d4418a44a39dc225221c6c37316090da61b98b4a85fb02f459c41fb8d7a2bda050c0a1193505fe3158f4282ab02f44ec413187e6255205ec131017a02ec00e86b906a205541738c6b236e3bd40a083c30691055609880bb003a1ae434c835102aa0bf477a81410d9614742a4817f1c42182c0f6880b03f50bf68db813082ff0db442141558262208c1b4882882631ae42e7835102623bd4365854902aa182c10c415582fe1b3c89f815502620d4435c86cb0a92128c25383f30a3a284c6ed87e30ef2018c21541fb86e60db447d8be51ed2282a0aac3510b9e1ae40988ef50d96152430582190a3a07ec2e985a507e6404c3f187790f1223e426184e502aa10aa0bfc3510d7204c436585491dea173c305821902fe0bf41c684a786e628221c6c4e90a3a0fcc27087b70f860e3444c836d11f614fc253464b83ee07d44cb42fd86a2173c35c81311dea1b2c2a4860b0432128c0bf421985ce08647b6827303fe247a0bfc35102623bd435c860b0c9605fc365851d071a174c2d285ef07e616cc45e84e105fa1edc48687c30a7d192e1a886b90d9615240fd44e9898a130c1b68a3a89470db448a438d871a0db41b98a10871b24fc1b4890e83f725b448541318c1624241a8891102623db448f81ff03f6128c325820303de042c17386b90d3209cc328838d022e1b2c6eb851d06e613a4575464b86e62c32251c1fb06a204c448489111eda247c0ff820303de042c17386b90d32128c32886370c161b2c1c6851d022e43ac6eb910306e613a43258d7715d113a644583f31b762d12251c3510d72153436541fb86a204c4484891111fe247c0ff820303de3db408582e70d721a644a8896307e614dc27487bd0e96335c4c084a30ca207ec6eb8117071923fe1a8891102623db448f81ff0406042c17389090d721a6447f86510d96182c28e838d022e375c4b786e512ae222c4c7496f8dca25a247fcf6d123e07fc17386b911fd16962d2894492db0da449d489f913e404a48ac37314192426098835112220b9c7b68a5f004e0b9c35c871b11ff182c13944a786e6129a47cc8f9121923ee1b98a0e91f30da449e48bd8d521aac4b745ef8bde22661b68373143917be4f7894a8ba724dc1b489088b4b0da448a44a786da285a251c95112c628944b643f592760fcc49b437997ca07dc47f42af9f4e23e40fa899a84330b9c10b8b5f062e10ec060cba31f0e3e141a480c10281085e173891f1eda047408b805f174504c647d86b906a22444365860b042e04c415783730a9a14742e78aeb161a2cd410c83f3191a3f4c45e42af842e0d441b9871b0d721b2c28e860b15d62cd458d8b3b00c6323435785d30fb61f8c32087c30ef22cdc29f842b0d9a18ac59383eb113104c6488835102620b9c2e786b90d9615344dc821985ce1ae448f8f6d023a017c287834a82631bb45b888fb1222085c1a8871b0d721b2c28e860b0dca018c8a0837916922c943ed87e30b661abc3e187430ef2174c215842d0bde0fd425384a30b4a0abc10c8130842f0d4435c86cb0a3a182c2e791b512a225fc2d98c8d0fb61f8c3a18789042e258c1f98b68842f182c4bf82e70d721c6c4b686af0bde085c5d1811b08760c5a5b4cb7309d1226644c8c66922324441b690f6922346d44884a1386e60db44ca491192220dcc1b68a12922324441b4894094130db450448fb86a207bc48f88fa91330b9c35c86cb0d321534139811b11323dc45d148fb8b9e23ea5afc73f04e709cc5cd8f0d174509ce1a4834704e6352a47dca650dda23ea5aed15308112cce71d896891ff2f940fc88fe85871ae434c82c3068908e611c8b331afe35f211cc2430472091c6c443418a120d025add19518212ab61798aac969b1a4434a8f0a8cef1f7464642fd898a19dc83b82fd0f7a1d2c2ea49e78a6e403a3e7c7cf13cd20ae5e38b2288f31bbc4158478962f17246a14ac9972a0fdc5d845c18b82479a46dc5cf16a60fdc46d48c7918e2da40b18ac895ef064407b8ba295a31bbc6364a658b9e3f6a426c6cd10990dd636783748213) (ReplayFast.packedGroup 6 0xa9414f8e971d463a440188deb042a3f3c40085550aae06340dd8e608063035c6c58ea3019a039c74e818f1d3200c422d847d07a632c41fc82450e8d03fe06680e71d3a0324254845d08b637ac74c80db1d260a9414b40af805e0d32032c0cd01ce3a7406484ae805f039c74e8ea10902033406480b900ea00bc71c8055035a1e3438f87ad0e6612a422c846108ba3a6474d844f0aaa078c2bf402f81ce3a747508481019a032405c80b70166037c0578d8b1d26014c016802f1d360f8412b87cb1cc203fc03287df0e0e11843988e991b5a0a5e0c78ea281ff362c059850501fe33046618781195a1afc28785151d3e0cf40ab8e1c84af03340738e9d01921eb42548dad08c23a8c10ac18f1d3100be6c5802d00a63a4c03a80e71d3a120406680c9016e117426484a90fbe09c413a87ad0a0a3a443e5802f19d639841cb8e96819b039c74e80cd1d3e10a414240cd81ce02e406685f501be0852066c0b91982330c12b82971d3216641ec8c1319c617a46aa85f90a1e141c71c80df019a0e4e0728e92819b03341a6c0d91bd503360738e9d1d460a941648ea1035a015424180c90172330466180751f260ac43938e970c8a18441c98e911e0a033467d85f30a090a5e0738e9d084a0a1606f8d8a84af039c74e80b910ea142c74c8419084a006c7818d8a849701b474c42159b163a7421285991d3106861258d32826706841288132825b223c087890a806b12fc1a6400d8d9e1b3400680350bca0a247988bf6806b1b44366800d21ca1f5c367868f0d161a0c34684590c7609c43d283fd092a3ec4219843700ae085414d83cb1b6600d42338eaf0f32190c36c81a90259085623782852306409c36c400d8d163ac436786cd0fae18ec12b8299194e0854006807284af18ec2f282970bca1b3c3eb845904e21fa47d586dd1dee00ac2c28fb10942185433d865b1fd60f4c30183c1086e1e8c30982568fd318ec2f2904308e50a5e71a82968f9f1b4488e8f80899f0484267445387ae114c36b47bf8f1224e23d2c69b0bce1b4c34b46578cae35c40e4474f8bca1022095c4f102551d0600c88ae8e23240438889a91392267a388c987135227aa379c6d12086139235ec1c3197d19467b38f3504e63952325c37b04e519261d7832a85ab0b3416a44e385de115c271463196ca1b9c57342d583e60b52178c6950d0e0bc230cc37d0d720e1a30bc015236117ce34b8f1d020a3c1a11bc2a1046e41522e9c0151c6e24a2110c1d5139e08dc11045bf94ca462450a81f3138916965858f028a7f1a3c18c450584722782114c6d1183208a46e744e98da21c42253c64b11e501f603e808308ed05fe34e817e877b1a7c7a14097894e1bcc5e04043808614fc28284e90075010e27480430c6a12dc04b803b2141010e274803b214201342d28081038e071402182bf077a30a22d2c1dd1926372a021d0a10086006c2df85a90ba6197c2d286d50c56194c6268c290732031420d85f91e4a144c3a045d3a142014402685bf0b5213ec2d581c5038e006c00b84e902ea161c2c6891b176a19a436a86530c9e0e642898f248b7f14148508049009a01442748719189a308c630865302be16fc28e85ad002217cc27c8c470d0e138c04f89290ba517ce28e8fd10b162fa45e78c1b1751174e04f87ff08be2e322dfc6d10b5e19842d2cd2b041914fe2998c4c8a0b37c410644e98c1a0834850801b1be230a4062860b083513961df802a89b307e442942f985f2106223fc47f22be3f3a23fc47f08b61e9225ccb8f151e0eac57f44a78de61d3a221c1571d1e054470444219ba6384a202c92d16a90b76376894a84e70e1430582730d1e391c36883bf175e00aa139c3fb070a1b2434f8a5922a609cc17682e9061a1fe416e43fba2f2107a1fac63706150e366e4840886eb24dc373895686df005c700436987ea250a185c3c701c201ba16ecc99083e107410185af0186006c26c91ac84e71b1c2b842178d3e0c2a100c41f083a02e44ff415b802e0bcc40a40bd85e63d2202fc6871699010603580610081005605e805f010600ac059807d002a01ac7c740c185ba0204417886b1112215c41e80c1075239d2060c15b1109017e10b805f06a21a6c3df891e817b02f4303805e817b017c1a8821701823db413986d1123e183410080bd007619246e88b7f0a860732139c21706a2017c060891f1eda0134100836910cd017e060805f06a20dbc77a910e822f3f8c7e2829681830304303805f0182182c1b740c1842e0b9c1a88273123e3db408b80c10d7200ec1ba427387f609cc62a841c84e7085c1c6840507f60d4410082e704e61a0c7074405842e0d4448f43fb894e085a1f3c6b905ce3db41398201123d0e3610b837580be0d4410c836f9792261c1b98b4084330b9c35c82191eda046c060891e821312fc01484db031204221b4c69b0d221a2c2df86bf097e14140144349827608ac681822e85fb1a448688ee484571afc5564217842e18344ec410985e6042210bc05f1225081e2a18f7b1dd1080e64c8421083a0f8c2b141fb8d7221120aac7e90c3104c67a98f62823b124c31340bd802e009409d8a550c2d02b61fe8405097d017e02f8a19017a081c44440a1a1ae3fd43e7914c80bf0bf40aa85cf06a21394056813100be1054589405f9eda047408b891f0d7a0b9c34f820f00be)) (q (ReplayFast.packedGroup 6 0x1022016c5db11c1001e094812501fa13ca002c0051d3a330466187f8800b00141e380051982330c00382551c39001e6c580071d3205240ab8e391d3e06cc2878cad1cc233040a28cc300be109437788190c623a6c24c8ea10ad6155c5b5857508fd001e0028cc11986001c70e814902ae38e40458e9e800f1f1c2c140059982330c0188e99000e38e400280bb018606d40168d8b064a052470e804f09e20f6460985911e52106c28385bb0a462384095402d8062092a002c00700623a640178005064a01846c5400580623a6401b80071c7201546f580cf005e3304661806d1b16052470e804f0cda3a5c0e4895d1ba606342d48e610dae3a840788481000a26dc74d8e9107b618741598287073e09aa003c02f0366001c7558cad0fa1001e0d9802f000e04fc7dc80171c3a143c74f815700d6362a003c0311d32001c70e802f00c2362c0ab850f1d3d001e0d9803700623a646f5802f198201841ec803500fe02040418e611d223a6c5608d8b005a001c14b4035809e19b401a403780623a641ec8037005e00c474c80611b1601a474f81571c3a0c9475588550d7e03dc2148deb019e013c0c68deb1b1600b46608cc300ca1644206812109de1164046870d0e0a31cc28291610eb501a60188e991982330c0348e39011706cc1ec80d30a1e10740a2805f1e4501a601b802f00623a640308d8b029238740cc8e61034a13c46f58d8b00a63a4c03a818f0faa3a8c73785051f5901967498deb0bca17847378505053638c201bc02f00623a640308d8b006e3c3c1924037805e00c474c80611b1600dc28285e513e638740a48f0f1c7100de01780f51d4212040188e9900c2362c0298e931bd6033c03a818f1d460a940e685a1006e309c5fd818b04e239bc22c8db8806f06a40d68e61189e38e2018c02f006210940378d8a806337ac23083eb093e330401b80310cda0192018c03108c2033c034827123862a42034c03108c2033c13b818d23862002032ce9700fe020404191b91cc23a4423a838b10a100de0328d8b1bd63a4c034879300ca362c7498deb00d211841f5849f006e020c23a887080d3118438687a10f6208747568cb704e209d47378ea31d22077430f82bf04d23a6c3088c38806f3a4c6c58461006e0fac03a8cc119861c14639850500d23874026808b011e215475586bf01b614542878f1d1c9a38ac7e1408f80a633046618e39064a023c1568ea3204e0a4c1e884d507ca259428683f9061e173c3ad408f835a04d4750850b0c61022e70e8053004a03dc07c8e391cc2069415690271d4501a66608cc302ae052474f8e3901a6143c6f3802502063c8c20e4065805e01ba02cc72902b900c624184811d460ae4750400b80fe3e340ce800b07722ff42be402f805e387406f8d8b006205240ab8e3901a63a7a017c0b5016e02e460b8deb01be362c016802f015e3a8401886890d2a03340738e9d0166330466180fb0bfa39840d4805900ca077c187833d07a2084410585cf0bca09c474c846115221cb41fc4065816a02dc05c8c171bd601d406f8d8b005a039474980e71d3a02bc7508481019a03242828e6f18e6032c13c8703054a0a7c81d8ea31d22267404780651d3501660728e93016a02dc05c8c171bd6037c6c580cd01ce3a74026804f0a0a39bc74c8c7304f22de4548402f815e00c434a85550aca0d341c98031005e063408280b503060e647488079072a3a5c66480af1d4206bc1648275050a039c74e80af1d42120401886930d121a5406680c91982330c02c8053005a314c67480690a0a3a6c23085f31d3100be0738e9d015e3a842408031019a032406c8deb00ea037c0728d8b1d26014c016802f0b463a7c05580d31c7204048168e6101ae03fc0458e971e421c22080c02d00a601d43978fe50e0a1c3c2cf8c730596022a07fc0df1b1600c41ca819902923872069c1010a1e379a055c0af1d42039c74e85a31d3e00c40d481ad035e398471c8e9706763282017c0d91bd602bc06980ab005d034e06480e71d3a03340578ea1090203646f5816501a63a6407f857e82cb1c943d984ae81ff02e40f140d388c239ec40040af81fe00c43498689016a330466180df1b1602bc74c8af31c720c940a485a920623872057c0af1cc202d405b80b9182e37ac0738e9d08c201d406f8d8b00a602cc6798e9301fe00c43498689019a33046618af31c720c940d282ad01a63a8a057c0b5016e02e460b8deb01ce3a7423080b319e63a4c06f8d8b01fe00c406b821d0e1202bc3c585a90b2e05942aa81ba815f3a7c057832481af00c434986890d2a02dc660827104ea035a0ddcfcf1d3503fe06f8d8b01b7142c28c832481af1a8c74840af82ae1e0470e82ef159900c601880df1b1602bc74f80b5064a055c70e85191a9502be01880b91982330c2858bbb193100c60738e9d017233046618ea10062168c74f80931776107a049c50d0a0e3342032c45908c2125c1ed8e988063039c74e8ea1090202bc0188e9b07c203fc6f580d701b6362c74982a5053e01947518e910f62125c382809308d6187c74c850508f903fe75080e71d3a120407f87130e62019207fcea1015e0a140188e9b01ce3a74240839307c20334152829f00ca3a8c74887b1092e1c1422c8c7305960872018c0e71d3a120407f87b10f5e1c143c98d3d20760e4c0738e9d0546) (q (ReplayFast.packedGroup 6 0x3441508f2f046d007600b801d0046005407d816b13e613c46f280ad02520c447fd416b81f61fc400b911f042205ac1e3822b217618241c342118622401c115416b81f604a41088017003a009426b911f0fe221341798e5b081a05ac80386228423005c0118401042103ee26b8025002e007401186bf1e0603ec2c88a210d3a046c726826f109a126415386d10da61e3c5da90c714463b045de42a78d3a046c13784d705e63c8a115c4d705e600541158581076d03ee00b8f0309ae04ec17980250d7e005434d80fb1a0608ac2c0809d088103ee34d80171e0604ec01286bf064e04a4153826f1b5e03ea193c0171e06135c1798025003a008c35f8f331e760c9c72687f1093228c48638331801a1e3c5de432786f6012480e40ad8d3602b42ef84da864b144462e412d946610440fa812c8647018c2958d6286433ddc8618294863f1bbc7798474845b0fbc4f340fb8e82105c2658125003a03ec470822d198a07ac3c78cb91769012e204840f00960c9a187c4370fd5030606088b102262282156c5e305590c360378f0301722c2a185c06d1ffe13ea0aec53702b90c1e2e185f5089e188217bcf790cbd0b565ad84188597012430742c98dce2c7a160c68d219613ca15fc6e308c905361608443057e05346b342c19ab2276c122823f1c2d0afe2218d6c806303e456681990061081610283128573401c7ff8c568343086c0d042b385d239c463142ad8c6e0832151c015077d0a7e52e84ce852f1adc34f830d07ba454c8c3428f866a1f4c6ef40cf819e066c8bc42878b660c1c0fb8e5883430b340fa81a0850b29b40024007800e13ea13ac1a5059d09ae37388ac84af045412ac1f706120e243df87708497081445b42498d9e3f7c75342478a6e440a096c12d0222044c446402d809e4654092802d230d090e2c1862284831a1c265864b0d9506c61bd8218819f06c4067423d8d9e1f3a10ec36705a908562e18b1683cb1a140f240a392b2028a0e4c69d0391082e00a875880c3039c0304209803e0d520f6c01522a1002632a800883d70f8424990c70f51079633e81ec83c70cc422b41df8c5607aa0e4c6cf187d06f60288322837718d417b41b99ece2b74139816683531b9c538419591562dd20c6d00707e9062e6998c8b0bd9061617181f920c61dbc3b587672096382c36d8ccc830718f46e18d750535038e1e3806f00da038a0c0c1f7059a1fd43a6417187e207dc81b830682cb0dec35c82e7002a1a7c03685810e02335418b415595761b9c56c40dd83ee19da067c19b1d6d02a63f088a2814b043c46b408fa1ea448469640738d52190405240579fea453421a8b2e8093220c319869b011e183402b86d700760034024405d8b72381a02bc69b0c66015c039808f200e017444186330d36104c24540738c1a023c01d80dc80bb188c36b40578c66015c33486070c1a059202bc08f0b42220c2f29007148e1974319860708da0a3c81086cf00e63f1c82985850c860ec425083cb086e471423090c500ba01e406780570315023e306808e814b16e40aa85ea811f02941c3808f0c661a6c3368413007645e413b8d2b001a114a052c08f0d3603942e986331d01023e01d863302e219a478085ad096a357434d8735039234240da81b3030212dc0528f010c0e18cc85780a9070a0b9c0478e5f045e128c69a834f0d7e05d2047cfd7011d02a6052818305ce02a41a28c5d0bce08bc0478a368307225c5a341818ba62e7a0b8c60702cb220c319803b0cad05163f78d9a827f100430741358046060204ec69b12ed012625b86350bca181c7428049013904ce4c9890511da07e449341278b7e041637381019a7226244f681f3149903fe7e5897e81eb0e1c1a340db9892056465940d99ec2471c27c40d79ec2471c0b840d3802a29d41b98920819b005454283731255032e37b8c2f0f3a03e401840c18222043c4fc40b3a2a6468c20440af9dd20d5a047c0af011e31ac4088efd0165023e04780c10cde3c640918c431baa01b42788716819342d463a891a818302bc10282e7019236d406040c981920c4410440c98c66005480389ac81832044059caa7018102be1bd860907cd023e28e84d10c0e0fea045c09b026631ba021c043011e0d4404584050165022e7ff865f011609042e980ab8cc61faa021c08f06a2208437b8c2f215e31ac0ee804d01f200a40558517148e0a0c05a91070086061432e8a5281570d4461780ab1ffe21546cc814f1c7d02ae1a8808f011602ac06480af01be0c82064c351185e0f24059cfff10aa054a055c0ab047a0f34057c351185e023c857808b1296247418f81b9106a1b8c68b894881570d4461786f7009a023c857808b1d4a0f2405580af011e022c1a8831f123a01ac19040af86a206e468b8834815738dc4a48a830642293c18f408f86a2275c1df808d185e0ba4210408da36225ac1b0837313ed022e04582c1036a0f12045c3510ba6022c454808b06a2174c047808d1eee02ac5a88f73015d02ae046840501563ddc0f2839a815f23ac476835311e102ae1a885d31b7e08c2045c5d306a2022a046c5d306a2023c0468249048e022c73e408f9b7e430a046c351011a36fc0ca408d86a236641218d85011736fc8594069a00e0c2a032c49d173101862d5848e806f06f42ca4035891a3c92018c129024e013437b402f8bc2) (ReplayFast.packedGroup 6 0x10c40248c95038e3d520a5c19306a23bd40cd80cd0af2130c355895b0ab21f343ca814b0a05072e00a86f2838f0fbc54541c38c1600541a88a6c808700540c983511dea066c3658687038613d429580428387064c1a886cb0d123bd40cd801501a614840218314833b06f4706874e832703343728192833700541b98a76832700541b98a7a83131b9c03d4173802a0dcc1b08a7880e301ec372807082d714dc8e740b1811a05ca047c74b228d022e0588ee480f72dac89c860b12f6018c0c989e30c1a2f444bd8bd50d32023c0458aa106c2086c0b28a4316620a140c6807b04e62e8435b86c90996197c7738d8e82cb086c06e81f71049022e3068bd112f6059452181f702ca290c0c989e3031218345e8897b17aa022c3b7874b1a8a34b469783f3170e2f645d086cd1555022e00a906315ae2cc404591731741059600a819313c618345e8816b06f6059415c884b1741064e3068bd112f62f540fa8d330fca1d440c98aa1002a093c1668b3083270d8485f41898c6e278c5ea860d17a225ec0478d330fc61de431a8b8707e210aa064c113222d023e4bd838100c6150429e852b17422f6c5e68bb9011e01245e8408f9dea0d445988ee91c6625ec43e85cf16b2023c1bd800d148606044f1408f89961a741be83a3052e07ac078407b92f62cbc0c481ef03ea03244f1807b116e2dac1f984df0b9e064c5c3840903362ee4305808f17a9066e5b58547031a0e0460641938de638320c4cb2f12f6137c2e780c916d60fcc0c48b6b06e6018c3648a9d0b022d746ce41898c1632445ea8aa10b66086c1ad85d50fca1d4412640c99486022e4bd808b16d60fcc0898254811700541a98aa080f71bb45e640798516428203bc085230901d6085808a807f4794855402f8396301a001c0030dd6000c371886e8007000c01f802f0006209c03d88370092182c43088650386449c699400380f608dc00186e71061000e03a8079059a09f400187630e7601dc03a81928007000c40d86e7103901ee0178003031244fa001c003005f21a437388868007000c01740738d72138a01fd14110bd00be8a0885f0dce21fa001c003190e44fc03d807500f21b44367883b005e30c410c8c3a805f414441d400380ea01e4001883b20b6414461840038fd618d40ce82110006151c3258c2f06360c5434a82ed0c9e16a437785628007067410887eb00ee01e40b4826f005e000c01f819b047a0a347328e63084e35e2001c7eb033a1a6403a80790006071c7bc8295053e0324121860b05122194418807310590a7e03d8075052a187470281571a990a5603a80791a8e055c6fb423d80ee01ec7358d7b02ae38520cec7eb0d323de48a9823d033a0a54144866304850a5641886e7104d0a261eb807b00ea01e472d8df51a9a1c6411f8dec848701ec03a80791bf6090c6f7426f90b61b9c439423da2a61fac03b807500f208f46ee8a690487187472d423da2a6160a11bc6e7107d0866896823c8313062441d42118eba1faa0e1c07500f226aa0d8c2190d72324400a82b90b02247c0d882e70d3e0c941a08a1a8363247c7b6804d002a1ae415c85810d2244fc76f416b801a06c209fc0150d860d7c3358e5882131a742a985311a0903ce31a9064811b005404640f18da21392070cadd00ca003436886cd0ba60e1404f889705b501f636686d11e621392032c00d09961a7403286d10d1e0efc0f5802a80d73b7414a406595560aac5ac405b821613d200ec0151ff5003602d801d15561a7400e80e1099632d40068f4f00c90076367801d0ba2132c20a84171e622ed403584f9200e26bc311406b899600748b186d3001a1034035807d0cce2982035c4cb003a458c006840d0ba21b3c798868b01c21a740358a5f03fe01b4311831101360422035c4cb003a458c006840d176a17443678f310002005418e84fd00d642b4078879f0a1e401c1ea86f9079e160433d80ed00f60ccc0d684850c4610dc6d9828908de36442bd8fed1ff103c626585d10d7e005427a851b02763ffc115406b899600748b186d30a8612cc71984b1024a0adc15e8f16803b0074719806582d62ce202dc00d02d6183a00ec637003a0064023805b14c50076531813f00d6007477485d1063a13f436884330b0a0f5401e805500ca009c1e88a291f4a20ec1d98f9701e21c8437881d503ae10dc7f384a080cb1b3c0e182111e2a00ac85680651b6603ca108c3d5002a16043678fb70cf63cc40d6802b059e36cc2bd41c387aa00542c086cf063a13f42f48f3100560ccc4ef84371b660ecc0ea857b05421d2200ec8bf001a038426584f109560f642b68499172e103400e86cf0f1e2ed43cc8295057a42b40e184b0803b132c34e8f410b8a2d9c00e413f917e00340b580e10ba21afc00a84cb0d3a04ec108804f00d608ac1ee85c5027e1032115c6cf1e6216043b4802a8423084408f806b053e05ac1c380151359084677481cc801b0aac34590d102d60384115800d1e06090c108422b801a1b3c2e883e108a9084600a858118ca0e1a0b5c5d10a8a467c0b5840107fe0844367871b0c12466401583351ef908460b5863b233e151407084cb1e8202742ef88bf03cd05ae6b9854509963d448cf85d102d6049489f86cf10f2026c7988e78824b0074092416b8a8a324207dc4150c1d03863478adc80d70f1c070806a815b))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc0aa811303450276371810081271b8c567408b8dc61bac3748b3b002a024c37586e30115024e37586e301260d940248b43002a00347198ee9139a042c1f5903d00122872049c6eb0dc601245a186c10125022e0458b2481270024898915b027d022e35280ea803b005400e8ca48007000c29d407980060ac2028c0030de100d6001859e8027000c009402b83ee0dd200fcc470249002600f837b0011007e004860d0c1606c2004c00913f60024771400f8b020daa005c60d0199002600f800b001e01b400483d9214e0b9c34f802b006a01445538a7f0052013c18c4051801e0f6417390a70012002c00f807900a2066a03cc3d90012429c1738078806b0f6400490a705ce00d403ccc13018a0d0c248834e806b00241ec90a705ce00d4028c0c50686105c8c6403587b20024036802b0d3e338c4f8402ba14e0b9c00a86cd0b0209241a783430836106427e814a803f003c00483d9214e0b9c34f801f006a04ec0818c130dde1a5c1a1802a806b01b400a80510a2a2e4c366822a803f003c00f85f111b1007e287800f001604ec09e8ce30d1600241ec90a705ce1a7c05f80c50686105c78f8a7f045e013c64890df0f69002e00783d9214e0b9c34f8019003e008c005868b0b8e310c0f0841d18fe106c4d888150fe630cc05c800d0c6a32ea005c02300da0f6485382e70d3e0054005803500a21454115869680a3304c0618140806b002c011801f003200241ec90a705ce1a7c01a8051146e103c778891f06f6153c5be89651e620cc2028c87500460f6434f8f9909d613c47988697062a00ac7dd8db30af63fc41a182cf058a411a01ac01f00120f64173803500a2307c09084f5182623641a182f080a345e439a81cd083610647d982c1201100d60058023003e00641ec90a7146e103c7788c91006a01440c1820880a30f6400f80230032103c7788a370c72002c004891f21be3e4423c9143082e05bc7d0819a806b247c31c82e70d3e19b41a782490dad002e00c83d905ce002c20d8419198a41ea005c01f0172030c24983a50c4e18bc3f94009801600242e5805104ca21ea004c00b18d61b441ec90a70d3e00d400b8f9500f21f644f88f8b182600243fb40799f2a005c1ec85c30b7a3b1c1b791071e31002e36883d9214e0b9c34f800b00f200d45f88aed026a041c07c81770d2e181418a90df0bbe1bd203cc00b0da20f64173869f00320144246808b00f210740b9919316fa0dec20781bd00760aca045c023003231ac2e38c4303c222dc30740798c0e463c3f9405180321b441ec869f0836106460c84cb20f5002e1ec90a70d3e002c05c841b083201440ff822880a3003436882e70d3e00d4045809d02b5002e1ec90a70016030c1dd914502fa097401a400b87b2024c63586d1214e0b9c03c800b062a437c533820900a2085c1b78aab0819002e17383a110420f64635869f009e03e431b802903fe08a414c800b0839024e63582e706f618141258b1314be2e1203cc3d918d61b4485382e70d3e097412d80c7006a005c045869700f20dec302861b14be07442ff81e480f30f64853869f05ce1b44635825d006a022c34b80791e662a042ed8b8480f3005c36883d90d3e0c5486f8a67195601e42e6840d082e11e2045cc6b0da20b9c34f808b01fa056c3028a66806b31ac36882e70d3e00a453f8ac7009e22dc86f400f806a009434f83e500360b9c010802707c2003c01584db07c6171420f80c30172281435c860f0092073a007c03507ca0f8c1f0801b004a008401382e70d3e0054781800f1d12281426d85c50d7233b420f8343185e183c102881f0076191c0e480ca801f0f84012802105ce1a7c19b8335140a1b441ea8fbb1b663f341a183b30af6069400782ce806b06fc01a900700de3ffc6318fcc806b070c0df82e70d3e00d405c8fcd083610643688d54806b070c01a81bf066a2a9c0c9837b214e0b9c34f80930da20eec1dc8493038e10742a785510be23c8c3038c6d1d762b7405784ed0f3a028c38a84e91fa203ba0e3c6d10d3e105c28389650c1e17748d2804918c63ccc2a94093838606fc1a18035066a0b9c34f81c7012610620e3c6cd0d9e1be41ea8f310e16188c2bd9051204e09d41d941c3837e064c0e186d11f9a01bc32185850846197a0e1c035037e0cd485382e70d3e070c0e38d130a35071e0e18513032606fc0e386370c5616bc0e685331bc1071e0c981bf204e1a7c3368668838700d40c9837b100a16bc59c41bfa14e0b9c34f81bf0dde106420e802b018617ec2f88e48837f00d41bd819b082e183c01d91788337106c5da82e70d3e3c8c28a85fb2225064e01a848d13623c0477984fd02960daa0c8cf6b0945052e2f4831d0da21b3486386f904922ed43858623086e0cd42bd83d5054241441d981a50e920b3c0e981d91d06128201ac14b0c0226c477980151e02160434f82e70322145401a414b9ef2429c173869f002a16040a5817382e6409c173860f0836081431990b682e7429c173869f0c16324420e850f0a0e25320a5cf230be217ec5848833032206fc28a814081a742cc190404386c2010a066c0491671010e105808d0086174a055c549048213ca021cf790386010c11c81cb0155010e0c983511dea182c021820302e5010e0c980430a9203341a88ef50336072c0ce80d30a3a005435585790296) (ReplayFast.packedGroup 6 0x1e60fb80b08097012c5974061808607d463d404b80c201ec025807d00f2025c0158063031222ec03483f30a6e044479c40978012010c49f835d124901f60048061012e01f40e68037801209cc77480371c65025e305871b07f5025600486f31a5501e603d86e7127d018619c860d00922f2a025c6e7165100de14b864a805f3de40174035884600aa017c0350d361a6434f802b005e47042138499009600dc0e08519153e106438e8133004e009400d8cc718060afc0a3823f1952245c4c3831d03f202b201bc02f00564704213869b0d3a00dc02584b708120544638404b812a1b54334818f21d100de0a5802f805e00dc60e402f806a1a6c34e802f006e347c1ec8a9f0b2231dc0a48c5e806f00d404a86d50a1601e42d3815a805f00ac01a80950d321a742128061005e33d428585a70a9500be015842500c200d404a869b0d3a1b5434f804b087e12dc03c803718fe11a444e85e90bf63104667822119661f9c329802e806f00d4015842500c2012c25b8079006e146463b84fd0cb634fc15284bb08b2034434d86991a520f4c3078487006a12642f485fb1bf2333c309822719ca1af46884037806a12dc24c867f0dde00da03cc6990d3a142c2a54061806a025436a8669057634c2025c061006b04d40ba8109005603f40b781550d361a7402585a1096e12f42048035084e058433c86810d321a7c33f851b222a056462c828f01ee3ee407480f4806b196c06880530cf219fc69f82a5091201e427e851b051e34440d786df136600d203cc69b0d3a102468f871d0b1e333a025c155091a04d40ba8109005603f40b7869b0d3a19fc025865b00f20f842b1814b1a3e036c38e8097199e0fcc11f8b3281b704d40aa816f02ea196c07e8109091a01e434d869901f501e633c86990d3a19fc20c841b0a3617a429880d100a61a6469f80791a220cd41c2404b826a05d40aa80950d361a7436a840908de3be41ec909508b210fc2c890d3009604bc06d81071882347414e8438826b05d40158155093e025434d869d19ea04cc20483d90faa291425b804b020d04be2fd813a821305bc0aa810918f204bc09a8d3a825f00ac0b781550d361a7421381771a410426015869b0cf21a6434e867f025e41fc69d851b084e05cc28f40fd82aa05bc07e810882ef102425b824682131a6c34c869d0056042425b85ad081234142138d0082eb41fc0aa4173896e1024690416f8cf219fc0b78173183a146c0b041738a3a055424f869b0d321a7434f802b20fa12dc20480fd182a303c2c58383011640ac216416f82aa1a6434e816f183a16b42a9416f812a302c34c869d0daa1a7c0ac8bf901ee47440c38bf50536300413c82df0055058634c869d02e9056e149866882ab025436a86690d361a642fa860e82971a6434e8530827f10a4015413d8dce01a209dc13b027a300411f8c96827b0914602413b812a302c64f823b197904d634c869d0a1e153a099c0951816109c67741078056150429740fd8d3e023204ac0fd012a3d6434f869906fe276434d820d194616fc09986b302020eac67e40fd8cf21a0434c869f01fa0adc15a80f481fb02547ab409d813a1c42069c897077e0e1467e8cff14b100ae08380d3005604ea069c02b020e2dda015ceef0c1a06540158375008600242f480fd1dde04d457a8a890342086c4ea80d3031a0c3a09ac19500560dd402180090bd21b9c538821b027a32343ed87750c9204d209ec375001203f477781ef03ea26ec1fa80d3061d00ae0ca80fd1dde1a648bf813d0dce00ac1ba8043228e1f943b990631e862aca015c02b22fd04f68bf8af5032a03f4777869906ea1ce47a18aca805700ac0ca413581fa0ef455940fd8c6e04f407e8135060903f607e800903522a2209ec10716ee04ee3738aee826b0dd40218eef0c1a065431581a115e203f41ba8eef0012041c306819515ea29c40c58aee820f182c77740fda2fe3bbc36980fd026a2bd4083801506a62a22083c107026a2bd43698eef22a618ac5ab89d516f63bbc1ba821d159616d417d852d0d32100c697818111921f9470d877302ae0c2209ac8a705f6041c2e78eef0d320dd410684a7008618ac5b886e715e226ec0c28ab3026a065c08788b51c363de4305865902ae0b1c6c341358c562bc42da84590b9e3bbc1f5873716b21524318860b19020b1c0fe8ae8820f3bbc369913e81fb468c0ca40f9809239447a08ee907be3d3a052c0a521ed012e869804a81df26440fa8bec81d70b744c140c78dce25a2057c0af120d02ce1648bc281331a546424069a20624ec0248b0f00d22c5404c81f70196283204cc069162a026453a808b10121f740248b0f018e3234588409980d22c5407580b30c6e012458780c716220c7404f86cd1a5614e4506406992761a64059863700922c3c0638b1115ca018c03480ef001229d410d8c7f013203c401383d91c1a08c441c8d8c81df02cc31b806912762b940318049161e031c34c8a0d03ee012463f8099089a0f64077409998fe106c4d88fb7018a026433440ef992a03ba059c0b301d7010c49d40b380922c3c4df80eb141a07e48c08b15018e2c4449d820d1a661f94572877316422ad4368806322a602cc7bc80ef9072360a075c049137e2c3c0638b11127600243588a74819700246f8809e818f182c1b88b14815f05844fb40a3a206)) (q (ReplayFast.packedGroup 6 0xaa41da843d1a7a1e120d0c193088e022c404876d0126418c0fb877f002601d40d0800d1122064c223808b10121db474341a1888e022c404876d0326024c83181f70f7200ac00385f713c9024e049810b088e064c0458809204a07dc37189348127111c0458809032605743ee81a303ee068404984f91dda004a0d1c447011620240ae87dd1a5e1b8c56f41a187d6355c4994093888e022c40487b90056001c2fb8092833717dc8c0419583ee3daa0c9c0cb2125062e2e8801280bf1a3402f41898ac6001a0c3d09f000d027e35283e8802745bc0658013013e00543fa9092813f004c360809f0d9a18ac2e98d2b21261fd48b740139012022c00941858c56025a0c1c6e717cd05f61f7802a82f3148401541778c6e05820b8c62b00e1034e2ae800901a5018e031802a82d700ac116816b0f7a19cc39e414b85d230bc0188e1281bb3b3c76485571ccd02ce0fc830880e7037487c814b00e6283c0048a77127a182c059821b0c960a12039c17100e6182c0a54175800e05ce367811e82e318340a54075a0c641cc0f78074829b3f54003414b995e2c8a039c07312790376021893c80e72c740fb8043016601cc591900305c229dc04580dd101101ce0598b1d03ee010c17d817100d215240b9810b09f613d41f584c10d0e35147d786cb0fca29dc036877320c62adc08788b9226601cc0f18335029604ec156814c82e72c740fb8043129e02ca0b8c0b300d716cc02181130ac100be017806a82df00bc4a9416d805e0be202fc02f00bd02f601780bc82cb00bc2b84161805e104a0aec02f05fd056e0178fee82b300bc0f44155805e1fb20a5c02f0cd905260178af2827700bc70d4137805e296209ac02f046904ce017894c825f00bc424411f805e3baa086c02f11c10426017914a820f00bc60c40fb805e296a07bc02f1f3d03660178a0481af00bc3fc40ad805e3c9204bc02f0dad0246017869680f700bc56d407995c2295c5f689f51a9e2fca038c02f1e85004e00586eb002500e62e0802a80273f4489a802b0446027c360807100f201ec1c285d3088e024405685410dc61b0c04b886d150a2c1c5628a1d1012201c59282e107e2203c0b880330fba1dd4196813707da404c01c810d03e20eb4197906f002502b6017855b02cd025e0708c4702f2025a048cd6b06c6199203dca1900563f44034853500f2111c0488fc880f31a843538a8480e300ac7e8800700e201a429a85f70f1220343718377150a1a9c36140719fa244d40158223013e1b0403d8121023e04642e9844700ca150404b91af0d8620243b6807907e21b042e991af0d8620243ee8070812f00bc7748f4f0fe62f4c2e48e1b150d0196017806480f7032c0158fd1005e44d471991af013e1b042ad85d30a82111c36188090fba1db403c83f100e101e65398a0b18d226f2038ca650bb101962ad809e805b00bc2ad4007965e18340178097165e0624594807b00e229e4015800700ca01a41f98537015a2bec20484a5164e386c55c83bf075e3b6c07b8547138201e401640ad805e00ac0c4806907e601ec0388a79231e18d455c83bf05ca0ebc0568a11011a05aa056cd2b01c60ec2016c02b0a6e06240168a1080cb06245948189127e01c4597800700ca02b409081b90c961a3c18a40ad831200ac031804300e229e45978a1102ca182c595409783122ca40388a79127e02b40328b19026e035c1f5807901b2025a06bc071031229e4015893f015a019458c81370a56001c8ee89c1031a2b7406b83d4815b00bc0158063031201a41f98537085e1e5c3ee87b91b2a355c35682ff1659025e046802b00c60df47bc8d6e80f306240158b2f000e025c325893f153a3704031884b00d101960c48b2f000e3d9c032919f1ae628444e083eb0216023481e407183120024508802b165e24fc0568b270a7a01c403c806880e300ac0c480ad164e14f403880fb0012284442e8015165e041c8cf80e11ae615141f5806d1382042c32f903d03ce2ca2083cb2f0d9203f620e88d91b9902b607d8b2f015a03f464c9033173903f605680fb040d02b65978189127e00ac0048a1100d214dc03c4071831224fc015806301f600245088015165e01c459381fb1dea01a408980ad22561072038c5a100e103ee3058b2e81ef00bc52c914b077e3de41d840e9805e2162068c3f1005502c601783d6809700241394045805e463a016c1f90161001e0158b2f008a062403880f7009603ec003852b1632007c691400780961d0442e80d101d20234185893f00c6368c30c802d09e6001c0268d8503ee07cc59482fd138100b6017865f00961d040168c09080236140fb8b2881f701c407b80e9021e03447198b1906160c8c49f40f7809604a4074810f01a203dc03180f50a6e2b8a07bc60d009604a4074810f01a202344b089750a6e0fcc0588ccb1c5e0abc49780db081103d67bc8d6280f301e43068b2881a3012c04680710a8e152409480e901a21b248bc816d01ea356c8418f0281eb304c67840e9809603a451d88a5121e018c07b8a2f01ea1cac77d40f7809603a48bc82d481d3012c07b80e913f903de038804b114a023448780630092182c51f840b145e0b5c1f985371e71007e00f919e81eb023451782d702b903a603885470d6e012c18e91a881b700bc55440d1821e044c46540ada10e356a03ec3f30055) (q (ReplayFast.packedGroup 6 0x3fd406a81c90b660d64537403f84a600fa06acc6d08621d5c0b440cb8dce02fe0528191193a058c55180892082066c16686ed0326012400980ef038e23bc140875f0ce2015c0e087bb02f21382052c19101960294551819b193a41040ca82cd019a004c0778df104f63fd205dc1c91a1a3fd2052c1c300ae070437381bf1672435c6f880491fea004c1ac817723d10246276819904560622041c6d10b0207640e58015080a0ec2040c1eb03e21eac0c4402185d2008201bc2e90f3a00dc5f88fbe80af015c01dc21316710036006817100920734006803a80ff391476b81511ffe368201bc02305ea3cdc0ee8c4b1f7d00866258fbf074100360068d230042151400686b71ae6132c8cf83d9014a1662010d19f0a8a003435b8d73082e1054265811b0246008472083bf21962d8c03f80830176234428d81e1006e3bd2010c5450c12020401084f70b32101c1ff85e5017e28f2010c0810c12087c35b8545001a132c091811b044e309404882eb1d2a00847de40a581863ee45b040819a460036006860d019a0036004800c803f03bc64e400d803e003443186e711010036006801f221d0036006868b0d2603e2006c00d02e208348cf806d014a013c2658081024e10ca040c6bf031d007e2658171233e029400f85b10d7e024c2da80d5030e02045f2418f81220f6425f4187803e19cc052810b002a05c400686bf099616c404983030ede1d2c2da919f07d6074c040c1870102020c0c7862883a70de42ec401f82e2467c1f580a50216003400a801f03a640f47d4401f803e43da0c3c119009e003468c844b16b1007e0b8854510f205c42a280a5003e467c7eb80e90c6a3cfc25b88d30fd61634865417180ae004a059cc8d0391029600a84cb1c6635cc27c801307d605c41218187042e16c452481f90bae1f943b980b3014a1b94116424382e235cc26584f907d638cc02d818683f72e947fa41878026005487b8e4f19b105c66b98e33001a1d120b4c06906b205f427040cb8076016e02d8109016214ca02dc0710196016c058818680b701c406580130212016c0b880110a3a091c29281692081016e03880cb0026062c30b824103f22a8c08480b102763fd428e805b2082071c316405b81623fd40688197174a042c02d867509f6097c50f418780260424008851d048605ec0c381fb0d2a0ba400381ff16de006c895887683f705ec6da839d07420af40e28c37095a07ec2d74243837e090c123c01300ae0702121cff5086a004c120913d0f9a1e440bb80d119ad061e04f818703fe13cc0fd91a68197042431780ca848304240e1423f9daa001a115c22b1da508f60bd8202823b030c05c80bf023908e60fc8e59016508de3318096846b1b84309827e845b062c087816284573b642ab8e6884531b9c47142278d9a396c078405b813e016a111c5b5038605dc0df8ebf229d088600981f72261057e0af81fe843b1b9c03942198166395c26c41b7836e41a210bc6bf0125084e0248012805710ac0154211884a00aa105c53700550826295802a840f149c01542058aaa1372003c565000d080e2b3800683ff15a400341fd8892001a0fdc589000d07c62c3800682f705ec00341eb89a6001a092c6cf000d0356027812480bb010c02e400381aa000a0f4c043067d079e021832a83c7010c12741e18b3a34942cd41d980861602001c4830005074e1b6838883030db40c04145808605120e8c0431ce5073e1d58922837731f46fe40e1928a285c59e8abf067e2d1203bc1f922b202ca02bcb390b9e02c47fa81d3000e03840df805700ee33e486b407783a201dc66b87e30f0e118c24f81d90fb61f2459c81cf12b503860588ff503a6001c0ec81d100ee2ce401581bb01c2435c29b856e81c303847c88e3283b3074403b8b390a3a150c2b790d683a702c4367812f1672396c56941d1967200ac1f583f3109d05862eb87c10ce6459203bcb3900ee1b343158161025e0c1c165407783de05dc0e18077226207dc0c840778c6e058400380e121ae131401583f31fea4784085853f0632318c09782eb037e015c03b8c34839f15b42d741b59be23fd20bbc1f50321045e0fb815c81cf039c16c8fc701f5039e08481b50c6e05dc00381d101ce412445981cf1e7e04dc0168b91022e41447bc879a83a318dc46941cb8da20a8c2c0418d831a197c04b40758eda1dfc03a401380262392069c01301a501e6009807881df004c07740a58026029202bc01300ad07260098af8838f004c56441c380262aba050c01301410706009882a837f004c8a641bd8026225a0dcc0130e4506c6009886a835f004c56141a980262c120d2c013140d068e0098a828343004c4e5419b80262d3a0cac01315c1064e0098be28317004c52b41738026230a0b1c01311d1057600989488197004c131919b11c9027e266800681271b441778090811718ac1de40658046005c012834880271b0459c80491fa2004c045801500c9022e0098065019605740ca809f011620243ee809317ca084c015409f8316027a0aec093011620243ee80d10bb1024e04989d2813f004c032808b10121ee4015809f0336001a04fc1770025024e022809302e6004a049c15d0326111c04588090efa1dfc3b68807063a11640098007012601d40d0809f098e16d42db86e30dd6239c0b18f4b185641c42af8577035e) (ReplayFast.packedGroup 6 0x292a03cc01300d20d4400a800f1dea01e2042c287175901e65498353145901de46c90331c4a08447134043808601f412a4075826e0832033c57303d5015e2b6857318fe0622015c11301920162007c0090056003c372804305b900ae0078043003e250400f919c801f004c305804900563de46cd800f00ae007c119800500ea3b0c108806680eb007c02d40679d8a199c0a280fe809b2364819804d1d85003e01580490bd23de46cd801f001e3b141088ec300b70b442cc400f9ef2003a02bc01f0f0501361088ec48057002401540378c12004a015c0130c1a004c010802b0c162662015cf79010600844d28405008600ac00689d100fa018c1c68d9c805717a401089a5080a007c01588d9083e3704795402b89fe1abc1d382070b66274403e84c309c21ef43a587550ec21754015823b0ea5007e009801f001200dc77a80211ef213fc2028083008608240318da30a92274400589a500fa06746ce401f8012007c024c021077d007e01b8009003e021c0418236803f00dc00f8f790106013200fc01300923de400f4049802600dc77a843b028601248038aa4809300dc7ad81db0092010c0028fff028901260098037041e3bd421d8143009215245108f79010604bc37f8da91d86053c72540499ffe054a01bc0130c16004c77a80370a9235a41fd403780263de400486f71dea00dc4e884050086018c46c8d9d00fa18344d2403780263de404180090dee0efc77a803700b6042c02b83130fd61a5434482eb14da07440cc819f0b52001c6f88c35077e01240ac86631a4d012647b890311ea0124476405b862e0bb40a18aa480af004c7bc808300121bdc1df873f18aa357c11881d104da011c89f8735077e09dc1338d271f5100de45480128053004c0e880291eca430c15a80270d6a081407b40298086366c73f82451d650086009860b0026008436482e906261b440148037009b178c04b40378026008436882e90d920c4c6de80b1041e14cc77a841c8053004c17480210d920c4c617804d0d8a1b4401480370212055201bc69109da056a014c01305d21b2418985e30779008617480091766004c36882e90052012c36380d90c162d8426b81eb004201c431b862b0cc200dc2898d610a650086084801300521b1c025800d0da20ba406c860b16c207ac26b80b101ae144c6b0841b0a6603147168269004100a6009805705d21b44189800b00b6345c8a980290b25016e00980090296194405581cc80af3ffc8038c628077182c00940298026012c00fc083227d004e06680292262004c00f81bf01a200ec2e98029017d00ee02d910b00ad00a602d803b001a0bec0048085077e174c02590870051016e01d800d0212016c00482e9171202c41078b8b018a106202dd1310026090402d801f229e01d40df405780ae18dc04a85d302ba428c00f81a90026034402b8109014a06ba02bc05700b606bc01d801f0ba6004c0d080cb214607e417181a9002602c406881fa80af0684009801f035200ec006807303361aac0b9808900ee05740fa80d100ae3fd42da8cd704463c6c3f284310eca019c13f856d04a2094c05091cb035d01de00f801303520684851817300eb022406881f90ba6043c6878219032e02ea00fcb39003e039c01d800d08a22b7200fc03b001a007c17d85d30012012c31a855d01c602141df80299b36018c0c8401f838600a47fa85d3003e004c03a8173013a428a03ac6e700523fd42e9801f0026062c64e822d00ed00a60e191310116004c2e9801f039216cc11c810f229d007e00f803b001a44c452e8121191e012c18a401f9672016c30b8075013600a400f90630ede1d2c059808b05f601e2014c6e70051026e02d910b005101d601d800d0c7a026c23c402980b600ec0068073033606bc30b802900ea1f14104850102e900a630b805b035e0b8c0cd803b001a01cc0d88013034207e418082090ede1dac3a5877520961f0c55885010346049404f8c4501a60fac27c81190166041c19480291fea07f40af8390816702cc00940d3835e393c0d040cb82ce003402540bf80260644052c2210065028666b87db0fca205c3b28234813b043c03b408b896e19342e18a351eae03ca042c1bd0012062c85183a90349019e04f818880af39dc01d40498a4a04c4033403b810a022c01d80690336428c04e81af00ae070459c84c30d56012400980a50f6e1f0482586fb0ee616cc2da81c91fea37a41288803014206f2052c0571b8e0702050c049002602740d7803b2146005408b9062813b01a4084805700e6130c0d0803b2146022c59c80490026016c0fc81b922ae0584273408b810a01a459c804900fa004a042cb3921ae021401d91310076012404e80570f4e0702042d0d7021200ec898910b05c607b402b8445038100fe3bb81e6807700ec2e990d701623fd459c80490026034c0df80571606070201dc03f0076070c0c886e716720b34024855d002603bc8858dd9036900ee01d815d034200fc0fa808b035e02947fa80a1010a2ce431a84b708f611dc1f584310376335a052cd37007d02860d0815d03ea01a404581af04a609fc3af879100fa335a045c55d007f064405280bf019a004c09e80cb034205cc0fa80570382130c01f8111014100fe0c880a5019a004c05f813d019606a40d0817300ae070404584c303ea02241fb81af007e)))) (q (q (ReplayFast.packedGroup 6 0xc01a805f0a122eda002c023006a006427e8003002a002c013850f0a0e142c0f280d10052007400280b9002601bc2c040058006005418e800f0122106c00d83d11e0636746b78da51ab600f402a81ad01da04e4390805103aa075c0028d151b2500760018015003a360400985a48053000c00781ef089a0074009841a804f006400180650016008c01a800d002a003c036812b08121ff48bd85811ab611646c08027025a01ec3c180951f663d5c11782671a92365c2828d9b19923472013c003002a01b42c081368047018c011402585de004a011c00101ae000401a80190062084402d8003002a142c767850f0a0e003405d8033026600a4177809e8027000c0628343002500663c18a01045e0064001822f00be00d42a68027004a173c05d8037017a05fc01140378282030c20f4019800602ec0514017800602ec0378f03016e02d400c8017045e05045d180e70689009e00180150d1a160406f8040804b002c8874003806a000c01d850f083a107c01280c3028d000e01d8003004e034a014c06700ad009e7bc800b0106003c03a80031ef2009c0418505026e31d44ae4027846608c406280270835000e01d800f011a000c0668201083e2a6c0268d9a8007003c01a80a5000604a40668029012e0c3403b8d5a805322b406083ab000f02a4088806880073de4023800300e200d405285e1008a1022001c04711aa01c40038035001e0234066804f00621bbc2d4823d0052000c20c841f003600dc2fd844d0a0a18d4148845f09722a340318035014a36746d285790071000e066800f011a1bbc01885810b42031424d80fb00a636746b78d971b3e369c02a81ab08b6000a029c0350b5200c42d080530422390c75a80dd1da206ac067845f000500a6007808d00522a6c6cd82111d8500a601a800f011a160405280cd0832107c0128037089a17ec0148cf70a09013e023866100e1011e00380470076033446c4047806a003c04683bf0b02029406680bf02de05b420e80c5006e17ec07d8005028a036c0318d9c800f02ac0188007006a003c0468581008e10146cd8aa5042201fc7614047800e00cc01a800f011a029406688d50132465c8958e53009e011c059841d0932126c18f80370dfe354204cc007006a00cc007808d019a2a942d48e29019615e404c40cb839e01ca003c033006a003c04680cd0b522a6c00380b31c5215e410e40b3806a0294066800f22561062055c5ad006b003c0468f790156032c01a40ab816602aa01ac035206600c2073c2ef078500d646c80e7006a04fc6ce40e79d9a08446d140a386960d141778fb2813f002400a809f0145038e00f88ce81b7274403e89a481ab01a403e817d15fd034e01986e70dca2502009c2c30025034689b8012819b3bd400940cb9a2e004a064c5470025031e3638012817f1b1400940bb8d72004a059c6b5002502c6364801281571b2c00940a58a92004a050c6e70065027600f88cc813305ec11f4007877e16a40bd8007038a026204bc00f0119008e00982f300461ae4117834b1482237a04ac471012d024620f841b001a44aa018c09d0dde00c203fc12b0f3e004c36285db021900c6009800f011a02547bc82d300fe02442a485a9006208ac1014091813a003c04680951ef20b4c03f854d039a0b442768091033206dc0ff409d801e023404a8f7905a601fc6d08063001a00c404e850b0a0e3b64003857300650276009800f1ef202541698ef5001a0b44895809d0c12106a04ec013001a3bd4881800f011a3de404a82d300fe3684031879f1d9601f44be40958026003c0468095001a3bd404e8ed7013f082c881409d8a1e0256009800f011a06cc7bc8da1195a3aac0a08e270206055c76b80950a9246b40e64095801e02342a685a9000e1bbc115404b8096003a047c76f17de018c0f1403381d6002c4c48033011e24642f78094811f004c0058989011e00cc4af800f0012034432580210092003420289690812082c76d408f802600cc4af85470a9225cc4b4817d1b8e1ef43a5808f0c1a2622047c0131126023a019c0130c1a00ca04dcc7f08e500ce04d89190066262204dc09d12d218d4009800f0c96151c04d409d8026003c006864a8137004c7bc820b0cbe1faa047c60b131500ce0198895013625a417d808d00fa082c0474033813625a408982fb011a03a449a807d15fa049417d808d01d2047c49a8d39013a00344b4807d0065027649a82e305f6023469c83010ede1d2c48191e3191a263c568898a8137004c0068973041203ac2a4830b0cbe04ba04ac94b12be02544b4809b01171bb4045409b802615243058084812b03440b5408f85f6069c35d893501b634e2045c0130c1a2f7c04590f71676260c031818113d2042466c81e9005a2f82045c013001e00247bc80210092260c32583a700c6003488186c90113082c6d54085801a03f202cc6e71025007e09e89690026016409e8a99003e28e4306860b010a2eaa00fc013003e13f4325800e80b301a406380130c1a002400a801f00d22374135813d147207dc812820900c6016203cc6e71755007e00f801300d21b9c3068baa803f01a40638079220601a487f8013003e0dec03480870dce004c0348a990c1600845d6838f159d01e6009910300f204f451c8969115a07dc184860b0ede023c5d640878026151c35b81eb03e2) (ReplayFast.packedGroup 5 0x601e800100161b9c4a140018dce00bc006803d0026000400585bf14fa005c08980190ee21e248878847041601cc7b180c901010006005803d002616fc006802f14fa044c00c87710f12271400085e904163d8c0a68abd00ba077c59f403d800600f403486e70006004c01e804900d2011c4ee8063030101260018968808f000c034873902122b3a01ec01300fa082c44f401380261b9c01e803280230614008403d801645a4001803b007a28e4528807d0b66011c1058a6b000628e483b802a808f000c01e8a3900fa004c4d08063008b376c85e8060807b1b9c009c01300162852009c03b142e287400185b300d201f40098a650bb21f6c3a186a9000217aa015c125026d004e001863700d2003c105818c801b04f4001c00f00760212000c5e90c7e00ac022800d000200f463f800f0c56089402386210c4a19a434886930b92085400180ad0506030c0098fb90631003631f85e90c8200ac022800b001900f63738a2a801b31fc078800f010a004c0068ea9152d00360078013061a003401e804900fa082c6d88d1b04b100360258021009210140068dab0416248201eca7d00960084024800d134600f454a40458c7e011402685e9009e0bbc001c62b0d9a000c11280d90cd242d420d404f809a01142f481de809b00b40224047883e2db408e4045801e190483a80450bd20212022c00b00122f943738b3f00d601a2020c17d0416044c013402b8c821b9c015800f0016012c7bc831d009200840208df1128d01060068069063a17a410d804501b6018c1058db10082363a022c00d007a01a201bc0630416003c6d5402b8dce00dc3208be50c7e002c50a8841063a1aa42f48907015e1ac44ca802b00b2280c0f3877b0ec21d4a020d17b046100f60318088806f0bec017c31d002500ae31586cd1d7230b4130802b15361a4434986850a5200ba015d08f1d7230b413086b30d26312a002c005005500d600280e08063001412a4029800a095a013c005118900960028cdc8047001481e401d800a41ca00dc00520c5000e0638002803300141844017866a000a00ac0090091004e1be8002801f02c40014007801e0284138800b041a003c0038129059a018c0828e19014e354a007c1cd000a04a40038069001e09c4009820b001616fc1b490da802704a40038069001e07cc00283090ee21e24034820b1ec6021c6b28072801f000c4838063041602c407a400784d6001a002c3510007000c00a8005019a00ec00b8581083e10745b68013026a003a009c003002a0014066803b002e160405d841f004a0592007c003017600140078093019a030c1a181490689001601d8004801f)) (q (ReplayFast.packedGroup 4 0x4c1058113004a0494015801100460b8c01340238002004c01189b4804b004c089820b007200140008025008604ec498403980022f9c373800c8007000c06d403580060352019c003007100c600188da805f000c5a9402d80062742014c0030811007e0018068803b000c5d3401b80062eb200cc0031531005e0018baa800f000c5674005800600140038409002604a400c801f00fa000c00f81150416005a00cc00d000200ec1144005800602740008013000a00ec4c24007800e0004006803b0305001e00680190006000401d80e300fa18d400984b7001e026c3fe86fd17021fec003803101ca0a6c47e40198dce022a006c03b001a007400180010026003401481f7003201a40748abf00361dbc3a5807d1bb600d401689c6805300ec00089448033000c034820b001a0064006803b003b000c034807d0002004c4a280291181006600c813b0076000c034800100262afc17180408033000401d8b00801b000401d8b3c8003000c009803d00020034034800b1686044c3548137000601a436886cd024a2af459f84c5003a16e437d876a802f003c717400d8016000401e8003026e003c17b820b00f100161058004800300f400580011e99001603180048003000c0038003007a004c0008033001627b45d58b430202044c166808f0031) (q (ReplayFast.packedGroup 3 0x3de400484050006082c03180130052004409740058076001400380a1001600040108009003201f400b800c8033000400a80211ef200244d28036802f018c10580451136047c008c00f05ed001e000801500423de4004802d07623722002c0050022002c05080010042002401686e7002e00640038033007d004600080211ef2002400580290022101400180630416004e0078db080230284006c001002a3de401b4005814200040048021133200547bc80050016018c00e8029006236a2002c001001200844cc80151ef2002c014800500c636a2002c17d005d0006005803b001a000400286e70035001601c807d000a) (ReplayFast.packedGroup 1 0x5000200547bc801f00060ec4005820b025e00a401a800f1db5000e00580010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32192 : (runProg 6 (evenMask 217) (s32192,get4 s32192 0) p32192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h96 h99 h100 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s32192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5326 u127 127),Z899,Z899⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R u99 Z2656 99),Z6996,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4692 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5439 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7527,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5071 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5603 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2210 u35 35),Z6538,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3351⟩,⟨⟨Z644,(R Z5174 u84 84),Z644,Z644⟩,⟨(R (R Z1443 u76 76) u96 96),Z5715,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2425,Z6796,Z2425,Z2425⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4127 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5353 u100 100),Z940,Z940⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6020,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2766,Z7114,Z2766,Z2766⟩⟩,⟨⟨Z296,Z4937,Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z5487 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z6360,Z2031,Z2031⟩,⟨(R u57 Z3019 57),Z7594,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z485,(R Z5092 u84 84),Z485,Z485⟩,⟨Z1347,(R Z5621 u96 96),Z1347,Z1347⟩,⟨Z2244,Z6618,Z2244,Z2244⟩,Z3424⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5207 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),(R Z5767 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z6843,Z2454,Z2454⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4264 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,Z5395,Z978,Z978⟩,⟨Z1897,Z6086,Z1897,Z1897⟩,⟨Z2836,Z7248,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4986 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5517 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z3071,Z7729,Z3071,Z3071⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5120 u84 84) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1386,(R Z5641 u96 96),Z1386,Z1386⟩,⟨(R u12 Z2262 12),Z6700,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3489⟩,⟨⟨(R u71 Z749 71),(R Z5239 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5806 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6888,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩⟩,⟨⟨⟨Z160,(R Z4447 u96 96),Z160,Z160⟩,⟨Z1058,Z5422,Z1058,Z1058⟩,⟨Z1937,Z6168,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7322,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5046 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5586 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6472,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z7814,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z606,(R Z5149 u84 84),Z606,Z606⟩,⟨(R u12 Z1402 12),(R Z5673 u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2336,Z6743,Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5849 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2598 116),Z6947,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R (R Z5340 u96 96) u100 100),Z910,Z910⟩,⟨(R Z1759 u100 100),Z5984,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2694 116),Z7040,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z267,(R Z4732 u127 127),Z267,Z267⟩,⟨Z1108,(R (R Z5453 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6256,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7553,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R Z5076 u84 84) u100 100),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5608 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2219,Z6568,Z2219,Z2219⟩,Z3372⟩,⟨⟨Z650,(R (R Z5182 u84 84) u127 127),Z650,Z650⟩,⟨Z1447,(R Z5737 u127 127),Z1447,Z1447⟩,⟨Z2429,Z6807,Z2429,Z2429⟩,Z3610⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4140 u84 84) u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z958,Z5371,Z958,Z958⟩,⟨Z1836,Z6036,Z1836,Z1836⟩,⟨Z2771,Z7134,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z308 7),Z4947,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5498 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z7634,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5100 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1361,(R Z5626 u96 96),Z1361,Z1361⟩,⟨(R u12 Z2249 12),Z6658,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3433⟩,⟨⟨(R u7 Z720 7),Z5216,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,⟨(R u80 Z2487 80),Z6848,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4313,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z987,(R Z5402 u127 127),Z987,Z987⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨(R Z2850 u56 56),Z7254,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z334,(R (R Z5001 u100 100) u127 127),Z334,Z334⟩,⟨Z1182,(R Z5530 u100 100),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6428,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3117 116),Z7742,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5125 u84 84) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1390,(R (R Z5646 u96 96) u127 127),Z1390,Z1390⟩,⟨Z2280,Z6721,Z2280,Z2280⟩,Z3503⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z5243 u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1611,Z5817,Z1611,Z1611⟩,⟨(R u121 Z2550 121),Z6892,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z4463 u96 96),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1072,Z5426,Z1072,Z1072⟩,⟨Z1954,Z6188,Z1954,Z1954⟩,⟨(R (R u120 Z2928 120) u128 128),Z7357,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5056 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R (R Z5590 u96 96) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6484,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z620,(R (R Z5156 u84 84) u127 127),Z620,Z620⟩,⟨(R u12 Z1406 12),(R Z5685 u100 100),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2346 u110 110),Z6751,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3546⟩,⟨⟨(R u65 Z854 65),(R Z5297 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u84 84),(R Z5344 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨Z2719,Z7048,Z2719,Z2719⟩⟩,⟨⟨Z288,(R Z4912 u84 84),Z288,Z288⟩,⟨Z1118,(R Z5463 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6280,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7568,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5081 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1328,(R Z5612 u96 96),Z1328,Z1328⟩,⟨Z2225,Z6586,Z2225,Z2225⟩,Z3378⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5192 u84 84) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5748,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2438,Z6818,Z2438,Z2438⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4187 u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5375,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z7158,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4956,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5508 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6384,Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z7684,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5110 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1369,(R (R Z5631 u96 96) u127 127),Z1369,Z1369⟩,⟨Z2254,Z6674,Z2254,Z2254⟩,Z3446⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5224,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1574,(R Z5788 u127 127),Z1574,Z1574⟩,⟨Z2507,Z6859,Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5411 u127 127),Z1023,Z1023⟩,⟨Z1920,Z6128,Z1920,Z1920⟩,⟨(R u120 Z2855 120),Z7267,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z340 7),Z5017,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1199,(R Z5558 u127 127),Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z6436,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7747,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5131 u84 84) u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1394,(R Z5655 u100 100),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u100 100),Z6727,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3515⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),(R Z5248 u100 100),(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1659,(R Z5827 u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4472 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R (R Z5431 u96 96) u100 100),Z1076,Z1076⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7497,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5060 u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5594 u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6512,Z2177,Z2177⟩,Z3319⟩,⟨⟨Z626,(R Z5163 u84 84),Z626,Z626⟩,⟨(R u12 Z1410 12),(R (R Z5692 u100 100) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2403,Z6755,Z2403,Z2403⟩,Z3569⟩,⟨⟨Z873,Z5308,Z873,Z873⟩,⟨Z1724,(R Z5868 u127 127),Z1724,Z1724⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6973,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R Z5348 u96 96),Z921,Z921⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6008,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4926,Z292,Z292⟩,⟨(R Z1127 u94 94),(R Z5472 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6352,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7589,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R (R Z5087 u84 84) u127 127),Z473,Z473⟩,⟨(R Z1339 u94 94),(R Z5617 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u99 Z2233 99),Z6606,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3385⟩,⟨⟨(R u80 Z679 80),Z5198,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1490,Z5757,Z1490,Z1490⟩,⟨(R Z2450 u127 127),Z6835,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4211,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,(R Z5381 u127 127),Z972,Z972⟩,⟨Z1888,Z6070,Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z7217,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4982 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5513 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6400,Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z7701,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R (R Z5116 u84 84) u96 96),Z519,Z519⟩,⟨Z1375,(R Z5636 u96 96),Z1375,Z1375⟩,⟨(R u12 Z2258 12),Z6688,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3454⟩,⟨⟨(R u71 Z742 71),(R Z5234 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,(R Z5795 u127 127),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6880,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z4420 u127 127),Z141,Z141⟩,⟨Z1049,(R Z5418 u96 96),Z1049,Z1049⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7289,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5041 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1212 120),(R Z5571 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6454,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3219 64),Z7760,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z562 12),(R Z5138 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1398,(R Z5663 u100 100),Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5834 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6911,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4636,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5435 u96 96),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z6222,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),Z7513,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5065 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R Z5599 u96 96),Z1282,Z1282⟩,⟨(R Z2187 u110 110),Z6524,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3323⟩,⟨⟨Z632,(R Z5170 u84 84),Z632,Z632⟩,⟨(R u12 Z1414 12),(R Z5703 u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2413,Z6767,Z2413,Z2413⟩,Z3575⟩,⟨⟨Z882,Z5317,Z882,Z882⟩,⟨Z1735,Z5958,Z1735,Z1735⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6983,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R Z5327 u96 96),Z907,Z907⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨(R u99 Z2658 99),Z7012,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5441 u96 96),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7535,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5072 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5604 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2212,Z6550,Z2212,Z2212⟩,Z3352⟩,⟨⟨Z646,(R (R Z5177 u84 84) u127 127),Z646,Z646⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5716 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2426,Z6798,Z2426,Z2426⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4128 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z5356 u100 100),Z941,Z941⟩,⟨Z1829,Z6028,Z1829,Z1829⟩,⟨Z2767,Z7128,Z2767,Z2767⟩⟩,⟨⟨Z297,(R Z4939 u96 96),Z297,Z297⟩,⟨(R u7 Z1137 7),Z5492,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z6362,Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z7596,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,(R Z5093 u84 84),Z486,Z486⟩,⟨Z1349,(R Z5623 u96 96),Z1349,Z1349⟩,⟨Z2245,Z6626,Z2245,Z2245⟩,Z3425⟩,⟨⟨Z705,Z5208,Z705,Z705⟩,⟨Z1499,Z5772,Z1499,Z1499⟩,⟨Z2459,Z6844,Z2459,Z2459⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,(R Z5396 u127 127),Z981,Z981⟩,⟨Z1898,Z6092,Z1898,Z1898⟩,⟨Z2839,Z7249,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4989 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5519 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6412,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7733,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5121 u84 84) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1387,(R (R Z5642 u96 96) u127 127),Z1387,Z1387⟩,⟨Z2269,Z6708,Z2269,Z2269⟩,Z3498⟩,⟨⟨(R u71 Z751 71),(R Z5240 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5810 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4448 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1060,Z5423,Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),Z6172,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7335,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5050 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5587 u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6476,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z609,(R Z5150 u84 84),Z609,Z609⟩,⟨Z1403,(R Z5678 u100 100),Z1403,Z1403⟩,⟨(R Z2342 u110 110),Z6744,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3533⟩,⟨⟨(R u65 Z849 65),(R Z5291 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5852 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2599 116),Z6949,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u84 84),(R Z5341 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1760 u100 100),Z5986,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7041,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z268,(R Z4904 u84 84),Z268,Z268⟩,⟨Z1109,Z5454,Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z6260,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z7554,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R Z5078 u84 84),Z440,Z440⟩,⟨Z1316,(R Z5609 u96 96),Z1316,Z1316⟩,⟨(R u99 Z2220 99),Z6572,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3373⟩,⟨⟨Z651,(R (R Z5186 u84 84) u127 127),Z651,Z651⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨Z2431,Z6808,Z2431,Z2431⟩,Z3611⟩⟩,⟨⟨⟨Z35,(R Z4167 u84 84),Z35,Z35⟩,⟨Z961,(R Z5372 u127 127),Z961,Z961⟩,⟨(R (R Z1842 u35 35) u52 52),Z6040,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7146,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4950,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5502 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6378,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3030 57),Z7639,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5101 u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1363,(R Z5627 u96 96),Z1363,Z1363⟩,⟨(R u12 Z2251 12),Z6660,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3439⟩,⟨⟨(R u7 Z722 7),(R Z5221 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R Z5778 u127 127),Z1560,Z1560⟩,⟨(R u80 Z2489 80),Z6852,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u52 52),Z5406,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1903,Z6116,Z1903,Z1903⟩,⟨Z2851,Z7257,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),Z5013,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1183,(R (R Z5531 u100 100) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2112 121),Z6430,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),Z7743,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1391,(R Z5648 u96 96),Z1391,Z1391⟩,⟨(R Z2289 u100 100),Z6723,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3505⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5245 u96 96),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u64 Z1615 64),Z5821,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2551 121),Z6893,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4464 u96 96),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1073,Z5427,Z1073,Z1073⟩,⟨Z1957,Z6192,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7384,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z5057 u84 84),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5591 u96 96) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z6492,Z2164,Z2164⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z621,(R Z5157 u84 84),Z621,Z621⟩,⟨Z1407,(R (R Z5686 u100 100) u127 127),Z1407,Z1407⟩,⟨Z2347,Z6752,Z2347,Z2347⟩,Z3563⟩,⟨⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5859 u127 127),Z1712,Z1712⟩,⟨(R (R Z2634 u35 35) u52 52),Z6961,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z5345 u96 96),Z915,Z915⟩,⟨(R Z1764 u100 100),Z5996,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z7052,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4915 u84 84),Z289,Z289⟩,⟨(R Z1123 u94 94),Z5464,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6284,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2962 121),Z7578,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5082 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1336 u94 94),(R Z5613 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u99 Z2226 99),Z6588,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3380⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5193,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1484,(R Z5749 u127 127),Z1484,Z1484⟩,⟨Z2440,Z6819,Z2440,Z2440⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4191,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5376,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1876,Z6060,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7159,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4965 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5509 u96 96) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2059 120),Z6386,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3034 57),Z7688,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5111 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1372,(R Z5632 u96 96),Z1372,Z1372⟩,⟨(R u12 Z2255 12),Z6676,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3447⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5227,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1577,Z5790,Z1577,Z1577⟩,⟨(R u57 Z2509 57),Z6869,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5413,Z1032,Z1032⟩,⟨Z1921,Z6130,Z1921,Z1921⟩,⟨(R u120 Z2858 120),Z7268,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5020 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,Z5561,Z1203,Z1203⟩,⟨(R u121 Z2121 121),Z6440,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),Z7754,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5132 u84 84) u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1395,(R Z5658 u100 100),Z1395,Z1395⟩,⟨(R (R Z2294 u76 76) u100 100),Z6734,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3517⟩,⟨⟨Z811,(R Z5256 u100 100),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5828,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6898,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3755⟩⟩,⟨⟨⟨Z194,(R (R Z4511 u100 100) u127 127),Z194,Z194⟩,⟨Z1077,(R Z5432 u96 96),Z1077,Z1077⟩,⟨(R Z1971 u110 110),Z6212,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2946 57),Z7503,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5061 u84 84) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R Z5596 u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u110 110),Z6516,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3320⟩,⟨⟨Z628,(R (R Z5164 u84 84) u127 127),Z628,Z628⟩,⟨(R u12 Z1411 12),(R Z5696 u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2404,Z6758,Z2404,Z2404⟩,Z3570⟩,⟨⟨Z875,(R Z5309 u127 127),Z875,Z875⟩,⟨Z1726,(R Z5871 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6974,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5350 u96 96),Z926,Z926⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6012,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7096,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4927,Z293,Z293⟩,⟨(R Z1128 u94 94),(R Z5480 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6354,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7591,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R Z5088 u84 84),Z476,Z476⟩,⟨(R Z1340 u94 94),(R Z5618 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,Z6608,Z2238,Z2238⟩,Z3386⟩,⟨⟨(R u80 Z680 80),Z5200,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1495 u94 94),Z5759,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2451 u127 127),Z6839,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5382,Z973,Z973⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z7223,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4983 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5514 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2072 120),Z6404,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3058 121),Z7706,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R (R Z5117 u84 84) u96 96),Z535,Z535⟩,⟨Z1379,(R (R Z5637 u96 96) u127 127),Z1379,Z1379⟩,⟨Z2259,Z6690,Z2259,Z2259⟩,Z3456⟩,⟨⟨(R u71 Z745 71),(R (R Z5235 u96 96) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5796,Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4423 u96 96) u100 100),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1051,(R Z5419 u100 100),Z1051,Z1051⟩,⟨Z1925,Z6148,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7308,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z5042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R Z5576 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3220 64),Z7772,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5140 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1399,(R Z5667 u100 100),Z1399,Z1399⟩,⟨(R (R Z2318 u46 46) u61 61),Z6738,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5837 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),Z6912,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4645 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5436 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),Z6224,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2950 121),Z7516,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5066 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5600 u96 96),Z1288,Z1288⟩,⟨(R Z2188 u110 110),Z6532,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3325⟩,⟨⟨Z635,(R (R Z5171 u84 84) u127 127),Z635,Z635⟩,⟨Z1424,(R (R Z5704 u100 100) u127 127),Z1424,Z1424⟩,⟨Z2415,Z6773,Z2415,Z2415⟩,Z3577⟩,⟨⟨Z885,Z5318,Z885,Z885⟩,⟨Z1743,Z5960,Z1743,Z1743⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6986,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z5336,Z908,Z908⟩,⟨Z1757,Z5978,Z1757,Z1757⟩,⟨(R u99 Z2659 99),Z7023,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z247,Z4716,Z247,Z247⟩,⟨Z1105,(R (R Z5442 u96 96) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6252,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7540,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5073 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R Z5606 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2214 u35 35),Z6554,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3353⟩,⟨⟨Z647,(R Z5178 u84 84),Z647,Z647⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5724 u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2427,Z6802,Z2427,Z2427⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5361 u100 100),Z942,Z942⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨Z2769,Z7129,Z2769,Z2769⟩⟩,⟨⟨Z298,Z4944,Z298,Z298⟩,⟨(R u7 Z1139 7),(R Z5493 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6364,Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z7601,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5094 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1355,(R (R Z5624 u96 96) u127 127),Z1355,Z1355⟩,⟨(R u12 Z2246 12),Z6628,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R Z5209 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5773 u127 127),Z1553,Z1553⟩,⟨(R u64 Z2462 64),Z6845,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4291,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5397,Z982,Z982⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R Z2848 u56 56),Z7252,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4990 u96 96) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5520 u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6416,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3105 116),Z7736,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5122 u84 84) u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1388,(R Z5643 u96 96),Z1388,Z1388⟩,⟨Z2271,Z6713,Z2271,Z2271⟩,Z3500⟩,⟨⟨(R u80 Z788 80),(R Z5241 u96 96),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5813 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩⟩,⟨⟨⟨Z164,(R Z4451 u96 96),Z164,Z164⟩,⟨Z1067,Z5424,Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z6180,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2920 120),Z7339,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5052,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1248 57),(R (R Z5588 u96 96) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),Z6478,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z615,(R Z5151 u84 84),Z615,Z615⟩,⟨(R u12 Z1404 12),(R (R Z5679 u100 100) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2344 u110 110),Z6747,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5853,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2602 116),Z6950,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u84 84),(R Z5342 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1761 u100 100),Z5988,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7044,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z269,(R Z4905 u84 84),Z269,Z269⟩,⟨Z1112,Z5455,Z1112,Z1112⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6272,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2959 121),Z7557,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z443 12),(R Z5079 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1317,(R Z5610 u96 96),Z1317,Z1317⟩,⟨(R u99 Z2223 99),Z6580,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3375⟩,⟨⟨Z652,(R Z5188 u84 84),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5741,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,Z6810,Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4175 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5373,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6048,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u126 Z2803 126),Z7147,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4951 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5504,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),Z6380,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3031 57),Z7656,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5102 u84 84) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1364,(R Z5628 u96 96),Z1364,Z1364⟩,⟨(R u12 Z2252 12),Z6664,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3443⟩,⟨⟨(R u7 Z723 7),(R Z5222 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5782 u127 127),Z1564,Z1564⟩,⟨(R u80 Z2498 80),Z6857,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4319 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u52 52),(R Z5407 u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1914,Z6120,Z1914,Z1914⟩,⟨(R u120 Z2852 120),Z7261,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),Z5015,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,Z5534,Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z6432,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7744,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5127 u84 84) u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1392,(R (R Z5649 u96 96) u127 127),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u100 100),Z6725,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3509⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R Z5246 u96 96) u127 127),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨(R u64 Z1624 64),(R Z5822 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2556,Z6895,Z2556,Z2556⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R Z4465 u96 96) u127 127),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1074,Z5429,Z1074,Z1074⟩,⟨Z1960,Z6194,Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z7490,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5058 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5592 u96 96) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z623,(R Z5158 u84 84),Z623,Z623⟩,⟨(R u12 Z1408 12),(R Z5689 u100 100),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,Z3564⟩,⟨⟨Z859,(R Z5302 u127 127),Z859,Z859⟩,⟨Z1715,(R Z5862 u127 127),Z1715,Z1715⟩,⟨(R Z2635 u52 52),Z6965,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u84 84),(R Z5346 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 Z1805 99),Z5998,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2738,Z7062,Z2738,Z2738⟩⟩,⟨⟨Z290,(R (R Z4920 u84 84) u127 127),Z290,Z290⟩,⟨(R Z1124 u94 94),Z5467,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z6292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z5083 u84 84),Z459,Z459⟩,⟨(R Z1337 u94 94),(R Z5615 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u99 Z2230 99),Z6592,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3382⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5195 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,(R Z5752 u127 127),Z1485,Z1485⟩,⟨(R Z2448 u127 127),Z6825,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4197,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u67 67),Z5377,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1879,Z6062,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7169,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4979 u96 96) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5511 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2064 120),Z6392,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3046 121),Z7689,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5114 u84 84) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1373,(R Z5633 u96 96),Z1373,Z1373⟩,⟨Z2256,Z6680,Z2256,Z2256⟩,Z3449⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5230,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1578,Z5792,Z1578,Z1578⟩,⟨(R u57 Z2512 57),Z6870,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5414 u127 127),Z1044,Z1044⟩,⟨Z1922,Z6132,Z1922,Z1922⟩,⟨Z2863,Z7278,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),(R Z5035 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),Z5562,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),Z6448,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z7755,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5136 u84 84) u100 100),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1396,(R Z5659 u100 100),Z1396,Z1396⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u1 Z814 1),(R (R Z5257 u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),(R Z5831 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6900,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4531,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5433 u96 96),Z1079,Z1079⟩,⟨(R Z1972 u110 110),Z6216,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),Z7508,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5063 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),Z6518,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3321⟩,⟨⟨Z629,(R Z5166 u84 84),Z629,Z629⟩,⟨Z1412,(R (R Z5697 u100 100) u127 127),Z1412,Z1412⟩,⟨Z2407,Z6759,Z2407,Z2407⟩,Z3572⟩,⟨⟨Z877,(R Z5312 u127 127),Z877,Z877⟩,⟨Z1728,Z5954,Z1728,Z1728⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6976,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4119 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5351 u96 96) u127 127),Z932,Z932⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6014,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨Z2755,Z7097,Z2755,Z2755⟩⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨Z1129,Z5481,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6356,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7592,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,(R (R Z5089 u84 84) u96 96),Z483,Z483⟩,⟨Z1341,(R Z5619 u96 96),Z1341,Z1341⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,Z3388⟩,⟨⟨Z683,Z5201,Z683,Z683⟩,⟨(R Z1496 u94 94),(R Z5760 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2452 u127 127),Z6840,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z975,(R Z5389 u127 127),Z975,Z975⟩,⟨Z1894,Z6082,Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z7234,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4984 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5515 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2076 120),Z6406,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3059 121),Z7708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,(R (R Z5118 u84 84) u96 96),Z538,Z538⟩,⟨Z1381,(R Z5638 u96 96),Z1381,Z1381⟩,⟨(R u12 Z2260 12),Z6692,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3458⟩,⟨⟨(R u71 Z746 71),(R Z5236 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),Z5800,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2538 121),Z6885,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4440 u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1054,Z5420,Z1054,Z1054⟩,⟨Z1928,Z6152,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7314,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z5043,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5580 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,Z6462,Z2131,Z2131⟩,⟨(R u64 Z3221 64),Z7804,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z5142 u84 84),(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨(R u12 Z1400 12),(R Z5670 u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6739,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3527⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z6920,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5437 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7518,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5068 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1290,(R Z5601 u96 96),Z1290,Z1290⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,Z3326⟩,⟨⟨Z637,(R Z5172 u84 84),Z637,Z637⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5707 u100 100) u127 127),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2417,Z6793,Z2417,Z2417⟩,Z3589⟩,⟨⟨Z887,Z5319,Z887,Z887⟩,⟨Z1744,Z5964,Z1744,Z1744⟩,⟨(R u99 Z2651 99),Z6993,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z5338,Z909,Z909⟩,⟨Z1758,Z5980,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7033,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z259,(R Z4731 u127 127),Z259,Z259⟩,⟨Z1106,(R Z5443 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6254,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7542,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5075 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5607 u96 96) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2217 99),Z6556,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3359⟩,⟨⟨Z649,(R Z5181 u84 84),Z649,Z649⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5731 u127 127),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2428,Z6805,Z2428,Z2428⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4139 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5362 u100 100) u127 127),Z943,Z943⟩,⟨Z1833,Z6032,Z1833,Z1833⟩,⟨Z2770,Z7132,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z304 7),Z4946,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5497,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z6368,Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z7629,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5096 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R Z5625 u96 96),Z1358,Z1358⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,Z3428⟩,⟨⟨(R u7 Z719 7),Z5214,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5774,Z1554,Z1554⟩,⟨Z2485,Z6847,Z2485,Z2485⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4299,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,Z5401,Z984,Z984⟩,⟨Z1900,Z6108,Z1900,Z1900⟩,⟨(R Z2849 u56 56),Z7253,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5000 u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1177,(R Z5524 u100 100),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3106 116),Z7737,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5123 u84 84) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1389,(R Z5645 u96 96),Z1389,Z1389⟩,⟨Z2274,Z6719,Z2274,Z2274⟩,Z3501⟩,⟨⟨(R u80 Z799 80),(R Z5242 u96 96),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1605 u127 127),(R Z5816 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),Z6891,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4456 u96 96),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1070,Z5425,Z1070,Z1070⟩,⟨Z1951,Z6184,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7354,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5053 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1265 121),(R (R Z5589 u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6480,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z618,(R Z5155 u84 84),Z618,Z618⟩,⟨Z1405,(R Z5683 u100 100),Z1405,Z1405⟩,⟨(R Z2345 u110 110),Z6750,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3545⟩,⟨⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z5856 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6953,Z2611,Z2611⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5343 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1762 u100 100),Z5990,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7047,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z270,(R Z4911 u84 84),Z270,Z270⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6276,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z7563,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5080 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1322,(R Z5611 u96 96),Z1322,Z1322⟩,⟨(R u99 Z2224 99),Z6584,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3376⟩,⟨⟨Z657,(R (R Z5189 u84 84) u127 127),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5742 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,Z6814,Z2434,Z2434⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5374,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1844 u52 52),Z6052,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2806 126),Z7148,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4953 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5505 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z6382,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3032 57),Z7674,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z5107 u84 84),Z493,Z493⟩,⟨Z1365,(R Z5630 u96 96),Z1365,Z1365⟩,⟨Z2253,Z6672,Z2253,Z2253⟩,Z3445⟩,⟨⟨(R u7 Z725 7),(R Z5223 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,(R Z5785 u127 127),Z1566,Z1566⟩,⟨(R (R Z2501 u110 110) u128 128),Z6858,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4367 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u52 52),Z5408,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1919,Z6124,Z1919,Z1919⟩,⟨(R u120 Z2854 120),Z7266,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),Z5016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R Z5550 u127 127),Z1194,Z1194⟩,⟨(R u121 Z2117 121),Z6434,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7745,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5128 u84 84) u100 100),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1393,(R (R Z5652 u96 96) u127 127),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),Z6726,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3512⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R Z5247 u100 100),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5826,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R Z4467 u96 96) u127 127),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1075,(R Z5430 u127 127),Z1075,Z1075⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z7491,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5059 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5593 u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,Z3318⟩,⟨⟨Z625,(R Z5160 u84 84),Z625,Z625⟩,⟨Z1409,(R Z5691 u100 100),Z1409,Z1409⟩,⟨Z2402,Z6754,Z2402,Z2402⟩,Z3568⟩,⟨⟨Z864,Z5303,Z864,Z864⟩,⟨Z1723,Z5864,Z1723,Z1723⟩,⟨(R (R Z2637 u35 35) u52 52),Z6971,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5347 u96 96),Z917,Z917⟩,⟨(R u99 Z1808 99),Z6000,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7082,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4921,Z291,Z291⟩,⟨(R Z1126 u94 94),Z5469,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z6350,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z7588,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,(R Z5086 u84 84),Z472,Z472⟩,⟨Z1338,(R (R Z5616 u96 96) u127 127),Z1338,Z1338⟩,⟨(R u99 Z2232 99),Z6600,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3384⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5196 u100 100),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1487,Z5754,Z1487,Z1487⟩,⟨Z2449,Z6829,Z2449,Z2449⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4203 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5380,Z971,Z971⟩,⟨Z1885,Z6068,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7211,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4981 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5512 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2070 120),Z6398,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3047 121),Z7693,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5115 u84 84) u96 96) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1374,(R Z5634 u96 96),Z1374,Z1374⟩,⟨(R u12 Z2257 12),Z6686,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3452⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5231,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1579,Z5794,Z1579,Z1579⟩,⟨(R u57 Z2515 57),Z6878,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4416,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5417 u127 127),Z1046,Z1046⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z7279,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z5040,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),(R Z5565 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2125 121),Z6452,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7759,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1397 12),(R (R Z5662 u100 100) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2310,Z6736,Z2310,Z2310⟩,Z3521⟩,⟨⟨(R u1 Z817 1),Z5260,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z5833,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6909,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4539,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5434 u96 96),Z1082,Z1082⟩,⟨(R Z1974 u110 110),Z6218,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7512,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5064 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5598 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6520,Z2186,Z2186⟩,Z3322⟩,⟨⟨Z631,(R Z5168 u84 84),Z631,Z631⟩,⟨(R u12 Z1413 12),(R (R Z5701 u100 100) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2412,Z6763,Z2412,Z2412⟩,Z3574⟩,⟨⟨Z879,(R Z5314 u96 96),Z879,Z879⟩,⟨Z1729,Z5956,Z1729,Z1729⟩,⟨(R u116 Z2646 116),Z6978,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5352 u100 100),Z938,Z938⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6016,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2761,Z7110,Z2761,Z2761⟩⟩,⟨⟨Z295,Z4935,Z295,Z295⟩,⟨(R u7 Z1132 7),Z5484,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7593,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,(R Z5091 u84 84),Z484,Z484⟩,⟨Z1346,(R Z5620 u96 96),Z1346,Z1346⟩,⟨Z2243,Z6614,Z2243,Z2243⟩,Z3390⟩,⟨⟨(R u80 Z689 80),Z5206,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1497 u94 94),Z5766,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2453 u127 127),Z6842,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4251 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5391,Z976,Z976⟩,⟨Z1895,Z6084,Z1895,Z1895⟩,⟨Z2825,Z7244,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R Z4985 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5516 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z6408,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3060 121),Z7719,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5119 u84 84) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1384,(R Z5639 u96 96),Z1384,Z1384⟩,⟨(R u12 Z2261 12),Z6698,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3488⟩,⟨⟨(R u71 Z748 71),(R Z5237 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5801 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6887,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4443 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1056,Z5421,Z1056,Z1056⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u120 Z2914 120),Z7316,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5045,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R Z5583 u127 127),Z1235,Z1235⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨Z3231,Z7808,Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z5147 u84 84) u127 127),Z599,Z599⟩,⟨Z1401,(R (R Z5671 u100 100) u127 127),Z1401,Z1401⟩,⟨(R (R Z2320 u46 46) u61 61),Z6742,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R u65 Z845 65),Z5288,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5842 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6926,Z2596,Z2596⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5438 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6240,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7522,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5069 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5602 u96 96),Z1302,Z1302⟩,⟨Z2196,Z6536,Z2196,Z2196⟩,Z3328⟩,⟨⟨Z641,(R Z5173 u84 84),Z641,Z641⟩,⟨(R (R Z1442 u84 84) u96 96),Z5712,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2423,Z6795,Z2423,Z2423⟩,Z3591⟩,⟨⟨Z895,Z5321,Z895,Z895⟩,⟨Z1746,Z5968,Z1746,Z1746⟩,⟨(R u99 Z2655 99),Z6995,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32192 ok32192)
