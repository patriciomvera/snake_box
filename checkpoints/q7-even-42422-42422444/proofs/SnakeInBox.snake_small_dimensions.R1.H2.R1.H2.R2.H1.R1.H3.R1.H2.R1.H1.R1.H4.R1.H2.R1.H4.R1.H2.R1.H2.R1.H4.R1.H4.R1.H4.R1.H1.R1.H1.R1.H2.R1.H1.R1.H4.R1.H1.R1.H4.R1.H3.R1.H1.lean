import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s39808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 936849887495585812) (lf 57349)) (node (lf 14966579355) (lf 1035937874786959432) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 8855301941074556616748) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 9150611997831264501844) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 3359067) (lf 8781397866791225835556) (lf 1155085)) (node (lf 100067236438178) (lf 1117019160754192486) (lf 100067236438178) (lf 100067236438178)) (node (lf 13624688778) (lf 1116992771199696950) (lf 13624688778) (lf 13624688778)) (node (lf 7584129065) (lf 1130522262853320712) (lf 7584129065) (lf 7584129065))) (node (node (lf 12013707411) (lf 85771235721244) (lf 12013707411) (lf 12013707411)) (node (lf 385067) (lf 8855392004271011168284) (lf 385067) (lf 385067)) (node (lf 119311307530437) (lf 1117012562409111610) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057660081) (lf 138001058627616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139145) (lf 1035927976698888203) (lf 14564139145) (lf 14564139145)) (node (lf 1107986675685277846) (lf 981894675969933352) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52233044189211) (lf 8486457146985404858440) (lf 52233044189211) (lf 52233044189211)) (node (lf 909407) (lf 828752500516749320) (lf 909407) (lf 909407)))) (node (node (node (lf 1597573) (lf 3260721) (lf 8191327228716233981974) (lf 1597573)) (node (lf 12953329823) (lf 981901273039798279) (lf 12953329823) (lf 12953329823)) (node (lf 954873085387358340) (lf 954857686116761644) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9445746397716005126304) (lf 9150666042126304673878) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 385041) (lf 3424613) (lf 936849888971980842) (lf 385041)) (node (lf 58827026571307) (lf 1026906483658653724) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 8855446061760190873654) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164705535475786) (lf 1130517865075179532) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1220755) (lf 9328607272) (lf 1220755) (lf 1220755)) (node (lf 35737416605737) (lf 9150666010240467468316) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054551) (lf 900825483691229248) (lf 14967054551) (lf 14967054551)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 117657073008698) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064487979) (lf 1008922871206674472) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 8855464086054305038408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 828744804203675660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 7674638252865355120666) (lf 4630683653)) (node (lf 3422904355) (lf 1080981567642140758) (lf 3422904355) (lf 3422904355)) (node (lf 5436416069) (lf 954863182198292534) (lf 5436416069) (lf 5436416069)) (node (lf 125909316706469) (lf 9150666047623862812768) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 3391859) (lf 7969930285327948841008) (lf 1187857)) (node (lf 26941055131661) (lf 8412535038512355262492) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 1008911876090232890) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177957) (lf 1130534358286712852) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044682629126) (lf 819749699509993516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607889) (lf 963870381587218472) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 8486457142587358347328) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 1130517867491098672) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 900825487919087680) (lf 18143888187405) (lf 18143888187405)) (node (lf 532535) (lf 1035951066443415592) (lf 532535) (lf 532535)) (node (lf 14832853205) (lf 1026940568519524428) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 7674593220167616217120) (lf 9740061023700435124228)) (node (lf 15369281699) (lf 123154631311456) (lf 15369281699) (lf 15369281699)) (node (lf 114912455598217) (lf 8486367065097252634678) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 138002266234954) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 3539325) (lf 7969930296323065118788) (lf 11879456905)) (node (lf 130303739125901) (lf 7822320292945868685340) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 123151745384506) (lf 14698586323) (lf 14698586323)) (node (lf 16108085478) (lf 1130494776270176282) (lf 16108085478) (lf 16108085478))) (node (node (lf 12416376981) (lf 1116987273641295883) (lf 12416376981) (lf 12416376981)) (node (lf 12416491669) (lf 7114014760) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043081) (lf 9150611986836148224064) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708208312) (lf 1130525565817438282) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 990879889489035404) (lf 1035933476740448320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027619828400288) (lf 8043600165833586163756) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162911) (lf 1117024657037197388) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 7969930265536739541004) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 8781623037976501747732) (lf 548869)) (node (lf 35736342749213) (lf 119852807847947) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 900814490588217388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 981902373625217110) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217805837) (lf 3490139) (lf 7969903257133114802212) (lf 42334217805837)) (node (lf 1035927981531652258) (lf 136348770959466) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098313) (lf 1130484879725854732) (lf 8121098313) (lf 8121098313))) (node (node (lf 14161207443) (lf 1008892087766876188) (lf 14161207443) (lf 14161207443)) (node (lf 909359) (lf 8412697168098940895260) (lf 909359) (lf 909359)) (node (lf 121510330671253) (lf 1080987063388209210) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 1130522264463933472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972878684649324680) (lf 1116992771199516683) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 109958276907048) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 8043744296414825070664) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 8781397851398063046664) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7969714100451206758426) (lf 1335443)) (node (lf 12953329821) (lf 1026937269984591883) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276696404100) (lf 9150566939844758159404) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7181475939) (lf 8855464095949909688410) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3391851) (lf 7969903260431649685546) (lf 647179)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 9150611981338590085174) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164155175485482) (lf 1130534357749841932) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295408787) (lf 116557561364520) (lf 14295408787) (lf 14295408787)) (node (lf 35737416572945) (lf 900814488306286632) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967038163) (lf 8486403099391829803072) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403))) (node (node (lf 120407194820755) (lf 125353654517818) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959775259) (lf 1117009263874179112) (lf 3959775259) (lf 3959775259)) (node (lf 1810525) (lf 9150620998433449492552) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 972878684917268506) (lf 11074084997)) (node (lf 12013838499) (lf 1026940568519524363) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 1026920777309962294) (lf 4899512329) (lf 4899512329)) (node (lf 125909249589412) (lf 1117018059967381604) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957261) (lf 3408249) (lf 936856486981271620) (lf 5435957261)) (node (lf 26941055082509) (lf 85767007715356) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1080969471201902650) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 1130494776001740822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 864785695783780396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1035927976698888232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769417) (lf 8265105220901695832128) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 1130534360165761072) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 954868683447631936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 450607) (lf 125351439925288) (lf 450607) (lf 450607)) (node (lf 14832803997) (lf 123152416637004) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 8781415867995595816972) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083120300038) (lf 3375445) (lf 7969786161343779700768) (lf 9740205152083120300038)) (node (lf 15369281669) (lf 1035953265466703883) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 7584145509) (lf 1130484879457419272) (lf 7584145509) (lf 7584145509))) (node (node (lf 14027202705) (lf 3441023) (lf 8781650092559614853200) (lf 14027202705)) (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1008922871206674490) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 1130511268944838682) (lf 1974385) (lf 1974385))) (node (node (lf 14563942551) (lf 100064886734902) (lf 14563942551) (lf 14563942551)) (node (lf 11946721428) (lf 105558217064488) (lf 11946721428) (lf 11946721428)) (node (lf 136904298930389) (lf 1080969471202246720) (lf 136904298930389) (lf 136904298930389)) (node (lf 892989) (lf 1071971068376105040) (lf 892989) (lf 892989))) (node (node (lf 270367) (lf 1080969471201902603) (lf 270367) (lf 270367)) (node (lf 6644342851) (lf 864785690750566444) (lf 6644342851) (lf 6644342851)) (node (lf 123160269373598) (lf 963886875604074580) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 6272586620770541846548) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 828753600967917590) (lf 548875)) (node (lf 53330676293661) (lf 125353654517836) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 963864884029259820) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961569) (lf 8855446079352376918102) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 95118293082253) (lf 3244383) (lf 909828290939273254) (lf 95118293082253)) (node (lf 26940786663433) (lf 819740897712603164) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8265123229802647207990) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196221107966115880) (lf 1130491476795719692) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1220629) (lf 85771235967004) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 990909030104334484) (lf 1080989262411497530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 1130494776941264932) (lf 958563) (lf 958563))) (node (node (lf 50029859676187) (lf 105562444922938) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 119852807847976) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955624935450) (lf 9150548940839411433544) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 936849886690279432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3277119) (lf 828755800259641370) (lf 1089541)) (node (lf 15100813457) (lf 1080980466318344203) (lf 15100813457) (lf 15100813457)) (node (lf 15503909059) (lf 8855473077860397006892) (lf 15503909059) (lf 15503909059)) (node (lf 15369789603) (lf 1117012562409242714) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3539307) (lf 882806693846089776) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 8412490002516081475612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 1080963973644107830) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742797) (lf 1130494775867523092) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220741) (lf 123154631229480) (lf 1220741) (lf 1220741)) (node (lf 91882494649641645491191824) (lf 94565113888808) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577650839) (lf 981890277923455040) (lf 16577650839) (lf 16577650839)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691))) (node (node (lf 981870491076804746) (lf 7114014731) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4094124061) (lf 1080981565829988392) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 981901273039798348) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 6272613637970259607564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 7674755346455666966554) (lf 13221601413)) (node (lf 15235080355) (lf 119853881704459) (lf 15235080355) (lf 15235080355)) (node (lf 5973286921) (lf 1116992771199549494) (lf 5973286921) (lf 5973286921)) (node (lf 6913024039) (lf 9150666050922397696102) (lf 6913024039) (lf 6913024039))) (node (node (lf 3288604689) (lf 3187075) (lf 999913478834339920) (lf 3288604689)) (node (lf 90673421238059478307651596) (lf 1080949679992553500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131956429430928) (lf 981894675969933370) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584211047) (lf 1130514567211335702) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429708439) (lf 963864887586111532) (lf 14429708439) (lf 14429708439)) (node (lf 3959873587) (lf 105557411708968) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481672) (lf 8412697187890150195264) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577781975) (lf 138004682702958) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 981890277923356683) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575905) (lf 1080990361923141672) (lf 4362575905) (lf 4362575905)) (node (lf 6510338139) (lf 125351439925324) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 936849886958714892) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106507) (lf 3359063) (lf 7674728328156437577760) (lf 106507)) (node (lf 56628540153895) (lf 1080989264223535204) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040083011) (lf 8855337975369133785142) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121098343) (lf 1130493675550572552) (lf 8121098343) (lf 8121098343))) (node (node (lf 1812111379) (lf 85771235426332) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1008892084881031196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 1008923970718318650) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210993) (lf 999883787524096026) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805747849) (lf 100064886882358) (lf 10805747849) (lf 10805747849)) (node (lf 3691405335) (lf 1026926274868150312) (lf 3691405335) (lf 3691405335)) (node (lf 16711885013) (lf 1008916274136842312) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 1071978764957499486) (lf 2056429) (lf 2056429))) (node (node (lf 6375596059) (lf 109956263641099) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 94565114003500) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 9150566961834990714964) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 7969687075554907602964) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 131950724382796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853765) (lf 1035922479140929580) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 9150611998930776129622) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 774704907479523466) (lf 3408225) (lf 1071957877524906022) (lf 774704907479523466)) (node (lf 3288670245) (lf 85767007567900) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 8855419040162426601526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076801099) (lf 1130500272888872972) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10182981046450943836164) (lf 1116978478823964700) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822162) (lf 1117019159478976570) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 50031738707987) (lf 9328754746) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039993) (lf 7114162216) (lf 2039993) (lf 2039993)) (node (lf 122610245066907) (lf 8855446071655795523656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 7969930263337716285448) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7969759136447480545306) (lf 4630585349)) (node (lf 1335331) (lf 1008923973604081750) (lf 1335331) (lf 1335331)) (node (lf 15436792008) (lf 9150666019036560490540) (lf 15436792008) (lf 15436792008)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 3408241) (lf 999900284157935664) (lf 1302667)) (node (lf 95668988559498) (lf 819740897981153308) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553310987325458780586000) (lf 105558217064506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194605) (lf 936830094205911060) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295474325) (lf 9329000488) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 864791188308672552) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 105560230428736) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 1130525563669954602) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 136347495383051) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362559543) (lf 1035947767908483112) (lf 4362559543) (lf 4362559543)) (node (lf 6241820749) (lf 116555346772044) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3457357) (lf 8191291202118238208026) (lf 73735)) (node (lf 55528357437477) (lf 1117012562409111559) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 7896071254737473241142) (lf 14564335817) (lf 14564335817)) (node (lf 65428391780391) (lf 137999447662624) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 10805715085) (lf 3416479) (lf 1071978769453793374) (lf 10805715085)) (node (lf 97318390292621) (lf 864776897476165660) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1080973869248479290) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833871) (lf 1130525562327777302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118209782210711) (lf 1035922479140667403) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 119852807700520) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 9150566950839874437184) (lf 14564384981) (lf 14564384981)) (node (lf 1693419988264583256) (lf 1130534361507938372) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 720662262378037388) (lf 1008911878976176192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 1117024657037197352) (lf 106115221553312) (lf 106115221553312)) (node (lf 6376087631) (lf 1080990361923141708) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 7674755338759085572108) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155211) (lf 3178841) (lf 8191327234213792120864) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 126453166194790) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 1008906378532192310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121016361) (lf 138001058430984) (lf 8121016361) (lf 8121016361))) (node (node (lf 3422773267) (lf 85771235573788) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 1116978477548535836) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 1026940568519524410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 1130494776672829472) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14564139157) (lf 981884783653765174) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 1116998268757737512) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 7896161336625625464904) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 7453178234893030866952) (lf 1941725) (lf 1941725))) (node (node (lf 10805829787) (lf 981894679258415176) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8043645201829859950636) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 8855446078252865290324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 972878684514615316) (lf 90117)) (node (lf 14966579351) (lf 1080973871060746312) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 9150449846254446313516) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212065) (lf 8855473099850629562452) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 24740152582149) (lf 3391835) (lf 828755800930730020) (lf 24740152582149)) (node (lf 126455515504802) (lf 131948912394251) (lf 126455515504802) (lf 126455515504802)) (node (lf 14631395466) (lf 8265096208204882935862) (lf 14631395466) (lf 14631395466)) (node (lf 8121000009) (lf 999873891919446024) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161191059) (lf 954848892238331932) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1026943867054456890) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419117745) (lf 1130514567882424352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828750302433935496) (lf 1035927979182309430) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 1008916274136809512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398212635) (lf 954873079279550536) (lf 51133398212635) (lf 51133398212635)) (node (lf 210014640652382) (lf 8781388844198808289288) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1204363) (lf 3309873) (lf 8781623039076013375510) (lf 1204363)) (node (lf 15100813471) (lf 981901273039798283) (lf 15100813471) (lf 15100813471)) (node (lf 1026930679425286276) (lf 9150539918246993887276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397715736690848) (lf 8412724223781565628506) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 647185) (lf 3457381) (lf 972878685991010346) (lf 647185)) (node (lf 32438613270563) (lf 1035913683047612444) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449747535) (lf 9150593966940080570422) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535475754) (lf 1130522263121756172) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14295408787) (lf 105562444922920) (lf 14295408787) (lf 14295408787)) (node (lf 62125695672361) (lf 819749693805658152) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 7822320312737077985344) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 101166210785318) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 119852807700491) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064422427) (lf 1026937269984591912) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 9150611991234194735176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 7969786158045244817434) (lf 4630814725)) (node (lf 6644129827) (lf 1117010363385823243) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 963870381587251254) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497435301) (lf 8855473108646722584676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 3506547) (lf 8191291214212866113584) (lf 1140957193)) (node (lf 59926672416811) (lf 819740901202378780) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353737) (lf 1026926274868150330) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 1130488178931875862) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044239291965458) (lf 94561892663307) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 864788446912544912) (lf 981884780365135912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 8855392024062220468288) (lf 53332287332425) (lf 53332287332425)) (node (lf 974951) (lf 1130522265537675312) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280084) (lf 105558217064459) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3959873583) (lf 1080987063388209192) (lf 3959873583) (lf 3959873583)) (node (lf 14832853149) (lf 1080983764853276748) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 7969759139746015428640) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1080987063388209163) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 864791191127326774) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 138003608412254) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 3359103) (lf 7969930299621600002122) (lf 14026940553)) (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 126450682921018) (lf 14295916739) (lf 14295916739)) (node (lf 16108085422) (lf 1130496975293464602) (lf 16108085422) (lf 16108085422))) (node (node (lf 14563860629) (lf 1116987274916986924) (lf 14563860629) (lf 14563860629)) (node (lf 12349489316) (lf 131948912001064) (lf 12349489316) (lf 12349489316)) (node (lf 14564384969) (lf 1035933474525855808) (lf 14564384969) (lf 14564384969)) (node (lf 140754200232120) (lf 1130534361910591562) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1302559) (lf 105560230330375) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 8043744303011894837332) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195163) (lf 8191291194421656813580) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 5903651740395191353366) (lf 155655)) (node (lf 53328528793629) (lf 119856096297036) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 8855337969871575646252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 9150566962934502342742) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 828755801064947750) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 1117024657037197323) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 8265105215404137693238) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098281) (lf 1130485979237498892) (lf 8121098281) (lf 8121098281))) (node (node (lf 12013756563) (lf 1026906486276390940) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 1117015860944044090) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107209818288) (lf 999887086058979360) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878685320429704) (lf 1116992772475125814) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1515703) (lf 1080973869248479272) (lf 1515703) (lf 1515703)) (node (lf 50033349713947) (lf 8265105225299742343240) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952545) (lf 828759097586614280) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8781370839695903424538) (lf 1597587)) (node (lf 15100813469) (lf 1035944469373550603) (lf 15100813469) (lf 15100813469)) (node (lf 14430052547) (lf 1008900881645305900) (lf 14430052547) (lf 14430052547)) (node (lf 7181492323) (lf 9150612001129799385178) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3441003) (lf 8191264189316566958122) (lf 385055)) (node (lf 90068884478223274941366282) (lf 774704901707366428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1035927976967716918) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1130485979774369812) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 117657073008680) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446953) (lf 94563100622888) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134423) (lf 8855337980866691924032) (lf 14430134423) (lf 14430134423)) (node (lf 2056371) (lf 1130522264866586662) (lf 2056371) (lf 2056371))) (node (node (lf 711654513434574986) (lf 126450682773515) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11584825526706189451290) (lf 1008923970718318632) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321755) (lf 1080973869248757832) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 999900282681540634) (lf 13221568645)) (node (lf 15235063971) (lf 1026940571136852058) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 1035927976698921014) (lf 5973352521) (lf 5973352521)) (node (lf 1062975421309026468) (lf 9150666049822886068324) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 2214731785) (lf 3424633) (lf 936859785516154954) (lf 2214731785)) (node (lf 59926672416805) (lf 981870486714007580) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 1116998268757737530) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211051) (lf 1130496975025029142) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282159251) (lf 900814488306286603) (lf 12282159251) (lf 12282159251)) (node (lf 1080969475564880016) (lf 100062672109608) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691792317210438565960) (lf 8855401031261475225664) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130791) (lf 138002266783818) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 963875879145439243) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417493144888000542) (lf 1080989262411497512) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1008927827197329564) (lf 1080987063388209228) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 828759097855049740) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490069641) (lf 3391829) (lf 936849888300892192) (lf 13490069641)) (node (lf 1026915284114751620) (lf 125351439925259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8265042165009354391606) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121016421) (lf 1130485978969063432) (lf 8121016421) (lf 8121016421))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 9150485866255372320796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1080980466318344250) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 1130514567479771162) (lf 7584211053) (lf 7584211053))) (node (node (lf 12416376969) (lf 864791188308672523) (lf 12416376969) (lf 12416376969)) (node (lf 12349374612) (lf 954868679756480552) (lf 12349374612) (lf 12349374612)) (node (lf 15101272277) (lf 1116998268758081600) (lf 15101272277) (lf 15101272277)) (node (lf 761917) (lf 1130534362313244752) (lf 761917) (lf 761917))) (node (node (lf 6375612447) (lf 1080969473014235200) (lf 6375612447) (lf 6375612447)) (node (lf 1614019) (lf 94563100737580) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 8855401042256591503444) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375389) (lf 828747003763834900) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 6494019608349008805910) (lf 286739)) (node (lf 10625612834976808796176) (lf 126450682920971) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571876035) (lf 981879282807177260) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 9150593984532266614870) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6346382602072256233604) (lf 3277151) (lf 936849888703545382) (lf 6346382602072256233604)) (node (lf 3288670247) (lf 85765799608348) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 8412697182392592056374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030211084363) (lf 1130494775330652172) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 46731190509587) (lf 1080949679992307723) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 8855446047466539712540) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573102740) (lf 1117018059967332410) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958547) (lf 1130496975964553252) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 109955995090955) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 123151745384488) (lf 16711622839) (lf 16711622839)) (node (lf 12765561280206010400794) (lf 8265123239698251857992) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7231889373497756303386) (lf 872488965)) (node (lf 15101075617) (lf 1080980468130512980) (lf 15101075617) (lf 15101075617)) (node (lf 14362935490) (lf 9150620983040286703660) (lf 14362935490) (lf 14362935490)) (node (lf 15504007363) (lf 9150666044325327929434) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 3211631) (lf 909828291610361904) (lf 1187979)) (node (lf 783720904639398026) (lf 8486276978811053899804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 1116992771199942710) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315742765) (lf 1130496974890811412) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295408773) (lf 125353654517800) (lf 14295408773) (lf 14295408773)) (node (lf 91882494649641645491159056) (lf 1080958476085461032) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 1008911876090331200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1126035161941164210) (lf 138001058709546) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981871590588432522) (lf 9329000506) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575917) (lf 1117010363385823272) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1008922871206674508) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 7453205258689818394636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 7969903251635556663322) (lf 11074183301)) (node (lf 12013887651) (lf 119856096428122) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 7379562420672666271798) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 1117024657037197418) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436088337) (lf 3219847) (lf 1071971072872398928) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 1116978477548388380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080987069898621072) (lf 1008916274136809530) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584211023) (lf 936831193717538838) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429905047) (lf 981879286095626284) (lf 14429905047) (lf 14429905047)) (node (lf 1499315) (lf 109955995090984) (lf 1499315) (lf 1499315)) (node (lf 123709622509781) (lf 8486484164185122619456) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 1130514570298343492) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 981890281211904064) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 1117019159478976552) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034719) (lf 1080989262411497548) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277077) (lf 972878683977744396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 221195) (lf 3408215) (lf 7674755349754201849888) (lf 221195)) (node (lf 88858040197222780681601030) (lf 1117018059967332363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 9150485880549023481910) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584145481) (lf 1130494775062216712) (lf 7584145481) (lf 7584145481))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1026906483658948636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 117654858416186) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 1130525562596212762) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942549) (lf 954863185889493046) (lf 14563942549) (lf 14563942549)) (node (lf 3691307031) (lf 1035933474257109032) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930377) (lf 1035937872303718472) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056413) (lf 1130534363252768862) (lf 2056413) (lf 2056413))) (node (node (lf 253975) (lf 954873077803057159) (lf 253975) (lf 253975)) (node (lf 1663171) (lf 1080958476085575724) (lf 1663171) (lf 1663171)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 8781343814799604269076) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1071957876451164182) (lf 1138821)) (node (lf 10805829789) (lf 136347495530507) (lf 10805829789) (lf 10805829789)) (node (lf 125907571875973) (lf 94565114150956) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191888) (lf 8855473100950141190230) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 774704907278172292) (lf 3440993) (lf 828759099868315690) (lf 774704907278172292)) (node (lf 2751766537) (lf 954848888546983964) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 9150566945342316298294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076801067) (lf 101164465954828) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1243039678052057092) (lf 94567328481320) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 26941189365801) (lf 8855473069064303984668) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 131948912394298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 116553870163979) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 131948912148520) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 9150593976835685220424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 8191291192222633558024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8191120065332397817882) (lf 1409392645)) (node (lf 2617548835) (lf 1035945568885194763) (lf 2617548835) (lf 2617548835)) (node (lf 15436792002) (lf 864791188308705334) (lf 15436792002) (lf 15436792002)) (node (lf 7315693637) (lf 8855473106447699329120) (lf 7315693637) (lf 7315693637))) (node (node (lf 1433739) (lf 3457393) (lf 1071957878195994672) (lf 1433739)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 954868679756480570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 1130517865612050452) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295408773) (lf 131950724382760) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 900819985864507432) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1116998268757835840) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 1130534359763107882) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 136348770959418) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362559535) (lf 1080983764853276712) (lf 4362559535) (lf 4362559535)) (node (lf 6241820701) (lf 1080980466318344268) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3490125) (lf 8781587012478017601562) (lf 188423)) (node (lf 10773096719422698307588) (lf 1117012562409111563) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399305) (lf 8043645207327418089526) (lf 14027399305) (lf 14027399305)) (node (lf 16040911075) (lf 137999716098084) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456909) (lf 3441021) (lf 7674755369545411149892) (lf 11879456909)) (node (lf 130304007577771) (lf 8855301932278463594524) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 1117002666804314170) (lf 6107619411) (lf 6107619411)) (node (lf 7449960527) (lf 1130534358420930582) (lf 7449960527) (lf 7449960527))) (node (node (lf 963870386419851410) (lf 1035922481624170540) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388627) (lf 123151745237032) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 9150593972437638709312) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200477912) (lf 1130517869235929162) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 990879889489084564) (lf 1026926274868150283) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140750441873584) (lf 819749694074175532) (lf 140750441873584) (lf 140750441873584)) (node (lf 105784551419033653416149022) (lf 1117019159478976588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1269899) (lf 3211609) (lf 8781623044573571514400) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 1080990361923141643) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1026920777310109750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912811049) (lf 1130511267736879112) (lf 6912811049) (lf 6912811049))) (node (node (lf 5570256915) (lf 864776894657298439) (lf 5570256915) (lf 5570256915)) (node (lf 401455) (lf 8265096193911231774748) (lf 401455) (lf 401455)) (node (lf 102762974726248130400632852) (lf 1035947767908483130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1130496975696117792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416458889) (lf 1008906378532012043) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669479) (lf 109956263641128) (lf 135802102669479) (lf 135802102669479)) (node (lf 9150593986187843240136) (lf 8043735289215570313288) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140754267504860) (lf 8191047997842755108872) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10805829783) (lf 1008916274136809479) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 8265006130714777223212) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517664) (lf 9150593983432754987092) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326241) (lf 7969759133148945661972) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7674755343157132083220) (lf 155653)) (node (lf 999887088878043286) (lf 1117002668079775816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55531042054213) (lf 900814488574951468) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179345) (lf 1117009263874359380) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217707533) (lf 3440987) (lf 828759099465662500) (lf 42334217707533)) (node (lf 126456052375714) (lf 131950724382826) (lf 126456052375714) (lf 126456052375714)) (node (lf 119860392116362) (lf 8412670160794827784246) (lf 119860392116362) (lf 119860392116362)) (node (lf 8120999977) (lf 1130525561388253192) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403111059) (lf 963856091493089308) (lf 10403111059) (lf 10403111059)) (node (lf 385063) (lf 8043744272225569259548) (lf 385063) (lf 385063)) (node (lf 121510599237829) (lf 1035951066443415610) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837136) (lf 936836691275677728) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 972865490509791368) (lf 100064887128118) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986675685179542) (lf 1026930672914726952) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909905995) (lf 8855392028460266979400) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018097) (lf 6494001586253917896712) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3359035) (lf 6272613645666841002010) (lf 1335435)) (node (lf 123708011454623) (lf 981901276328181844) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 8043744281021662281772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746396616225063072) (lf 9150593986731289870426) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 253963) (lf 3309929) (lf 1071957877793341482) (lf 253963)) (node (lf 58827831877675) (lf 85769020833820) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1026920777712959542) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535279146) (lf 999876090942701580) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10537312403) (lf 109960491499560) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605713) (lf 94561892663336) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577667287) (lf 7896107289032050409536) (lf 16577667287) (lf 16577667287)) (node (lf 2023603) (lf 138001058676774) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 119856096297018) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840811) (lf 1035944469373550632) (lf 3959840811) (lf 3959840811)) (node (lf 9224362949183415074970) (lf 1035937872572366920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 909828290133966874) (lf 9463472261)) (node (lf 11208532131) (lf 1117010364661170262) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 981884780365168694) (lf 5973286981) (lf 5973286981)) (node (lf 129757741859012) (lf 9150621013826612281444) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 2214731789) (lf 3252619) (lf 8191327243009885143088) (lf 2214731789)) (node (lf 24741897609229) (lf 9150404801462079504412) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 1035933474257109050) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906676909) (lf 1130491477466808342) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238822162438) (lf 94567328596012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1080969475564880044) (lf 1008906378532012072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 9150539929242110165056) (lf 66526963769429) (lf 66526963769429)) (node (lf 974935) (lf 999895882152001584) (lf 974935) (lf 974935))) (node (node (lf 85837127663781805736280076) (lf 105562445021248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 483383) (lf 1117015860944044072) (lf 483383) (lf 483383)) (node (lf 15101305045) (lf 1117012562409111628) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7674611223571009454092) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605864921497911300) (lf 3260753) (lf 8781415878990712094752) (lf 79791760605864921497911300)) (node (lf 15369347237) (lf 1117015860944044043) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013001) (lf 8855301946572114755638) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 138004682154094) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879587985) (lf 3383707) (lf 8191291228506517274698) (lf 11879587985)) (node (lf 130304007577765) (lf 8265042150715703230492) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 7114162234) (lf 14295916691) (lf 14295916691)) (node (lf 131957436235950) (lf 1130500273828397082) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805764233) (lf 100059450884103) (lf 10805764233) (lf 10805764233)) (node (lf 12349489300) (lf 136347495383080) (lf 12349489300) (lf 12349489300)) (node (lf 16711885015) (lf 8855473088855513284672) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 999913474338046032) (lf 2056411) (lf 2056411))) (node (node (lf 2214846491) (lf 105560230330379) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8412535047308448284716) (lf 5033730115) (lf 5033730115)) (node (lf 123160269373654) (lf 8265105231896812109908) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244315) (lf 8781623033578455236620) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7674539171474529533974) (lf 155659)) (node (lf 35736342732817) (lf 123154631229516) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926681115941660810297348) (lf 9150485875051465343020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490593) (lf 8412724221582542372950) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 828759099599880230) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 1117024658312331376) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 8412679167994082541622) (lf 51132727140421) (lf 51132727140421)) (node (lf 7583899689) (lf 1130488178260787212) (lf 7583899689) (lf 7583899689))) (node (node (lf 14161240211) (lf 1035913683047514123) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8855419025868775440412) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 1035953265466703930) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011731607728) (lf 1130525562998865952) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 972878685320413320) (lf 105557411708935) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 1117002666804314152) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625001034) (lf 963880278534307912) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17248952513) (lf 8781442887394336833544) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597603) (lf 3522875) (lf 828753601236353050) (lf 1597603)) (node (lf 123705863938193) (lf 116555346771979) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794371) (lf 1026915280154820652) (lf 15503794371) (lf 15503794371)) (node (lf 15504023779) (lf 8855473103149164445786) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3457387) (lf 7969930282029413957674) (lf 647199)) (node (lf 90068884532267570048622602) (lf 7084324429206577840156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412365) (lf 8855473083357955145782) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194667) (lf 1130488178797658132) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286293) (lf 119856096297000) (lf 1286293) (lf 1286293)) (node (lf 91880723694654925561987088) (lf 981879282806915112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716439) (lf 9150485886046581620800) (lf 16577716439) (lf 16577716439)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 126453166161978) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575931) (lf 1026938369496236072) (lf 4362575931) (lf 4362575931)) (node (lf 6241869909) (lf 1117002666804592712) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7969687071156861091852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 1071957876719599642) (lf 10000375941)) (node (lf 11476983971) (lf 1035947767908483083) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 100062672142390) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741613220) (lf 1080990361923174502) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 3288473609) (lf 3449251) (lf 972888582535184458) (lf 3288473609)) (node (lf 90671650296583557193433100) (lf 1026906483658801180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123159329702032) (lf 109956263641146) (lf 123159329702032) (lf 123159329702032)) (node (lf 62129856929871) (lf 1130500273559961622) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429642899) (lf 94567328743468) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564863632) (lf 1080963973643681832) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691900403601495457864) (lf 9150548936441364922432) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130775) (lf 138002669437008) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 963875882702389312) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1117018059967332392) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1117015860944044108) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7453277316283856453644) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576452) (lf 3424597) (lf 972878685319921696) (lf 109960827576452)) (node (lf 1368103) (lf 125353654567012) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 8412616117599299239990) (lf 58829174317131) (lf 58829174317131)) (node (lf 6913040457) (lf 1130488177992351752) (lf 6913040457) (lf 6913040457))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 954848888547278876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1117009263874179130) (lf 14698569923) (lf 14698569923)) (node (lf 62129856946257) (lf 936833392740794394) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563860617) (lf 864791193341919286) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 9150666030031676768320) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711431637323710524) (lf 1130525566756962392) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2080595991) (lf 1116998268757737483) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 981879282807029804) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982622) (lf 9150548947436481200212) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473693) (lf 7453178241490100633620) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 828759098526138390) (lf 548883)) (node (lf 10625756950164884652048) (lf 7114162187) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 1008900880974053420) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345441489) (lf 8486529212276024311894) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 702640716170477700) (lf 3318163) (lf 972878685722574886) (lf 702640716170477700)) (node (lf 2751782921) (lf 864776894657396764) (lf 2751782921) (lf 2751782921)) (node (lf 100344237589254090412032012) (lf 8486484158687564480566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61030211084331) (lf 1130496974353940492) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 46731190509573) (lf 1080949681804935196) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 126450951569466) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 1130500274499485732) (lf 958515) (lf 958515))) (node (node (lf 50031738724379) (lf 109960491499578) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 125351037075496) (lf 1581241) (lf 1581241)) (node (lf 12765570287405265141786) (lf 8486511190180933402696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7453250302382673575962) (lf 1409359877)) (node (lf 123708011454609) (lf 1117009263874179083) (lf 123708011454609) (lf 123708011454609)) (node (lf 15436677314) (lf 1080958476085968940) (lf 15436677314) (lf 15436677314)) (node (lf 15504007331) (lf 8486529217773582450784) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3285391) (lf 936849889374634032) (lf 1302673)) (node (lf 95669055742090) (lf 8855211860285916020764) (lf 95669055742090) (lf 95669055742090)) (node (lf 62128917192781) (lf 9150666024534118629430) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 1130500273425743892) (lf 7584194661) (lf 7584194661))) (node (node (lf 1745045) (lf 126450682626059) (lf 1745045) (lf 1745045)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1026926274868248640) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 1130514568553513002) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 131948912001035) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 1008926169741606952) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1026937269984591948) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 7969714092754625363980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 8191264180520473935898) (lf 13221666949)) (node (lf 15235113123) (lf 1080983764853276683) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 864791189114060854) (lf 14564270277) (lf 14564270277)) (node (lf 7986798631) (lf 137997837049864) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219409) (lf 3375485) (lf 999917876880851032) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 8043645193033766928412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 1026930672914726970) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1130517865746268182) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 1008900883859898412) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466531) (lf 116553870164008) (lf 1466531) (lf 1466531)) (node (lf 119311441764553) (lf 981890278997311552) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577650871) (lf 1130522266879852612) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 1008911876090232839) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187618913386528) (lf 131948912394280) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338135) (lf 1117018059967332428) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1071957875780075532) (lf 3162391) (lf 3162391)))) (node (node (node (lf 352267) (lf 3424599) (lf 7969903254934091546656) (lf 352267)) (node (lf 88859811084653856798556166) (lf 1117018061242564708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 954863182198439990) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584145449) (lf 1130496974085505032) (lf 7584145449) (lf 7584145449))) (node (node (lf 3422740499) (lf 819740903416971292) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 1035913683047907356) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 1117010363385823290) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194641) (lf 1130534358689366042) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416360585) (lf 963870385144250422) (lf 12416360585) (lf 12416360585)) (node (lf 7986405415) (lf 105560230330408) (lf 7986405415) (lf 7986405415)) (node (lf 15101272265) (lf 109958276939848) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 8191029983444245594120) (lf 2105581) (lf 2105581))) (node (node (lf 6375596055) (lf 954873077803057163) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 1116987273641410604) (lf 1728707) (lf 1728707)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7969930271034297679894) (lf 1204357)) (node (lf 106113677910173) (lf 136348770959436) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 1080958476085723180) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 9150621006130030886998) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 139275) (lf 3490145) (lf 7453277332776530870314) (lf 139275)) (node (lf 3288670217) (lf 981870486713860124) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114897932) (lf 8412724203990356328502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076604459) (lf 1130514566540247052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1243039678521843716) (lf 100059182333963) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672278) (lf 136347495776314) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13651122103079349665842) (lf 1130534359360454692) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590831888008332066826) (lf 116557561364538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124075) (lf 136347495530536) (lf 4094124075) (lf 4094124075)) (node (lf 120410684874907) (lf 8486529204579442917448) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 7969660049559096819724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8781415875692177211418) (lf 2483134469)) (node (lf 2885984291) (lf 117654858416139) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 900819985864540214) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1080987063388291168) (lf 6778560549) (lf 6778560549))) (node (node (lf 1433759) (lf 3482023) (lf 7674728336952530599984) (lf 1433759)) (node (lf 26941055131685) (lf 819740899189112860) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 963875879145439290) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315693613) (lf 1130522263658627092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 136347495235595) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 100060658843688) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 8265096213702441074752) (lf 53332287348809) (lf 53332287348809)) (node (lf 991351) (lf 138001058758704) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 900825483422728199) (lf 15944730714125) (lf 15944730714125)) (node (lf 532539) (lf 1117012562409111592) (lf 532539) (lf 532539)) (node (lf 6241755165) (lf 1117009263874179148) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 7453232280287582666764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3539277) (lf 8781623041275036631066) (lf 319495)) (node (lf 11611185315) (lf 1117012563684425818) (lf 11611185315) (lf 11611185315)) (node (lf 14564270217) (lf 8265006136212335362102) (lf 14564270217) (lf 14564270217)) (node (lf 15504007335) (lf 138000118751274) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 3473789) (lf 7969903274725300846660) (lf 14026940557)) (node (lf 95119232770189) (lf 9150449837458353291292) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 116553870311482) (lf 5839151171) (lf 5839151171)) (node (lf 110620845065368920025317422) (lf 1130491477735243802) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805764245) (lf 94567328989228) (lf 10805764245) (lf 10805764245)) (node (lf 12416606373) (lf 125351036928040) (lf 12416606373) (lf 12416606373)) (node (lf 136904298930391) (lf 8486529200181396406336) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477880) (lf 1130522267282505802) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 990879889489084556) (lf 1026926277485690944) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750441873568) (lf 7084369473998944649260) (lf 140750441873568) (lf 140750441873568)) (node (lf 123710025195735) (lf 131948912394316) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1400971) (lf 3277145) (lf 6494001601647080685604) (lf 1400971)) (node (lf 127005875298467) (lf 1080990363735162982) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1035927976699068470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098341) (lf 1130514566271811592) (lf 8121098341) (lf 8121098341))) (node (node (lf 10134659219) (lf 864776894657298443) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 119853881704506) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363505) (lf 792721503199559712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563942537) (lf 1008906381418037302) (lf 14563942537) (lf 14563942537)) (node (lf 828762948696850582) (lf 954873077803057192) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 8265096218100487585864) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 6125057697579801018376) (lf 974959) (lf 974959))) (node (node (lf 14966595743) (lf 1026930672914726923) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 8486529211176512684116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178789) (lf 7674638249566820237332) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 7969930269934786052116) (lf 286725)) (node (lf 1318945) (lf 116557561364556) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8486403088396713525292) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 9150666041026793046100) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42333143932933) (lf 3473755) (lf 8781442902787499622436) (lf 42333143932933)) (node (lf 126456052433063) (lf 136347495776267) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778593321) (lf 1130534357481406472) (lf 6778593321) (lf 6778593321))) (node (node (lf 12013723795) (lf 981870490002604060) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 123152416636986) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 1130517866417356832) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 972878685320429716) (lf 1080963975456096310) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1107986125593821334) (lf 1035937872303685672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909905947) (lf 9150539933640156676168) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 828753600028393480) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3391803) (lf 828750302701420570) (lf 1597579)) (node (lf 10805813393) (lf 1008922874092453972) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 8855419034664868462636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859683) (lf 8486529214475047567450) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3359083) (lf 7969876238833885413418) (lf 385035)) (node (lf 32438747488291) (lf 1080949679992406044) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731147) (lf 8855464076158700388406) (lf 7449731147) (lf 7449731147)) (node (lf 13355929156955920744490) (lf 1130525561656688652) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 117108525670547) (lf 9328754728) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 864785690750451752) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384919) (lf 8265042170506912530496) (lf 14564384919) (lf 14564384919)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 123154631229498) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840795) (lf 1080980466318344232) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956382669815962) (lf 8855473093253559795784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 936849887898239002) (lf 10000343173)) (node (lf 11476967587) (lf 1008926172627337306) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1008906378532044854) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741858980) (lf 1080989262411546724) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 3288473613) (lf 3375481) (lf 8781623053369664536624) (lf 3288473613)) (node (lf 59926403964941) (lf 864776894657544220) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178546321) (lf 105560230330426) (lf 132505178546321) (lf 132505178546321)) (node (lf 1957999) (lf 1130493676490096662) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 864785690750451723) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1080961229026328720) (lf 1026920777309929512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865737) (lf 8043744292016778559552) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 1130525564072607792) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663780156267462668) (lf 954868679756480523) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 483359) (lf 1035953265466703912) (lf 483359) (lf 483359)) (node (lf 15101304989) (lf 1026943867054456908) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 7969759128750899150860) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 828759099197227040) (lf 9740205152082650513412)) (node (lf 125905692565637) (lf 1117015862219309152) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211803272) (lf 9150449851752004452406) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720846502) (lf 1130480481410842632) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027071633) (lf 3408255) (lf 8781623070961850581072) (lf 14027071633)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 136347495530554) (lf 14698602707) (lf 14698602707)) (node (lf 16040902830) (lf 138001058578458) (lf 16040902830) (lf 16040902830))) (node (node (lf 12416458903) (lf 100059450884107) (lf 12416458903) (lf 12416458903)) (node (lf 101167016476820) (lf 900825483422728232) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709622493385) (lf 9150620994035402981440) (lf 123709622493385) (lf 123709622493385)) (node (lf 893021) (lf 1130525566220091472) (lf 893021) (lf 893021))) (node (node (lf 2214846487) (lf 105562445267008) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 9150404810258172526636) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708973726) (lf 8412679184486756958292) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277083) (lf 7674521155976508391444) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3260715) (lf 828750302432985110) (lf 286731)) (node (lf 53328528777233) (lf 125351037075467) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681115943860034904068) (lf 954857684640301100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 1008923971389489238) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3211615) (lf 882806693175001126) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 774704900767809564) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162629) (lf 8855401025763917086774) (lf 59928820162629) (lf 59928820162629)) (node (lf 8120770601) (lf 720652914045222924) (lf 8120770601) (lf 8120770601))) (node (node (lf 7748434236364146507923) (lf 1035913685531148316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 9150566931048665137180) (lf 16040468655) (lf 16040468655)) (node (lf 972894631594852500) (lf 125351439925306) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011597390000) (lf 1130534359092019232) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 105557411708939) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 116553870311464) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625000986) (lf 8855401035659521736776) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17248821441) (lf 882806691161735176) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 873787397950750852) (lf 3244351) (lf 6494019610548032061466) (lf 873787397950750852)) (node (lf 123708011454621) (lf 116557561544788) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503909065) (lf 1035922479409578028) (lf 15503909065) (lf 15503909065)) (node (lf 15369789635) (lf 1080983764853407834) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 3506539) (lf 8781587021274110623786) (lf 647215)) (node (lf 90068884532267569981440010) (lf 8043555121041219354652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 9150620988537844842550) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742821) (lf 1130491477332590612) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295474325) (lf 123151745089547) (lf 14295474325) (lf 14295474325)) (node (lf 91882494582086001678942224) (lf 1035922479140667432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967038103) (lf 954868679756578880) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615114) (lf 7114014727) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094124077) (lf 1035945568885194792) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9150666034429723279432) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 8781343810401557757964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 7453367395972985421850) (lf 11074117765)) (node (lf 12013854883) (lf 1035947770391609434) (lf 12013854883) (lf 12013854883)) (node (lf 5436416009) (lf 1080963973643714614) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 1117019159479009382) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3506553) (lf 972891881070067792) (lf 5435957257)) (node (lf 90673421238059478307651620) (lf 85769020981276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422724240) (lf 963880277192015930) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129856929839) (lf 138001058545686) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 954857688331354156) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 8265123235300205346880) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130743) (lf 138003608961118) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 981890277923356679) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575921) (lf 126450951569448) (lf 4362575921) (lf 4362575921)) (node (lf 53332690034775) (lf 1035953265466703948) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3490133) (lf 1071957877122252832) (lf 1138699)) (node (lf 30239321546787) (lf 1080989262411497483) (lf 30239321546787) (lf 30239321546787)) (node (lf 50032947060803) (lf 8486403093894271664182) (lf 50032947060803) (lf 50032947060803)) (node (lf 6913040425) (lf 1130491476527284232) (lf 6913040425) (lf 6913040425))) (node (node (lf 1543675923) (lf 100064886702087) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 981870486714155036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 981902372551442490) (lf 14698569875) (lf 14698569875)) (node (lf 7584211025) (lf 1130517866014703642) (lf 7584211025) (lf 7584211025))) (node (node (lf 14564139159) (lf 900819990360948790) (lf 14564139159) (lf 14564139159)) (node (lf 3691405351) (lf 981890277923356712) (lf 3691405351) (lf 3691405351)) (node (lf 14564368585) (lf 954873077803089992) (lf 14564368585) (lf 14564368585)) (node (lf 2105595) (lf 1130534362850115672) (lf 2105595) (lf 2105595))) (node (node (lf 253979) (lf 1116998270033264704) (lf 253979) (lf 253979)) (node (lf 14161584323) (lf 1026915279751823404) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8265123246295321624660) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7674539170375017906196) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548899) (lf 3506477) (lf 909828289865531414) (lf 548899)) (node (lf 87046201075363972919820304) (lf 9329000524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 1026915279751970860) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 8855464093750886432854) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3342687) (lf 999900283486847014) (lf 774698310208405636)) (node (lf 26940786647049) (lf 900805692213231644) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827885064449117683724) (lf 981884781439172662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930564976683) (lf 792710508083281932) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1243008891726479364) (lf 1116978477548142603) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1071953480082866342) (lf 8855464061865049227292) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232775720983) (lf 1080990361923141690) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 138001058660388) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 5100748811) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 126450682921000) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1008916274808094792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 7674755336560062316552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 7674611231267590848538) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 1117009265149542484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126458200129730) (lf 1116987273641803820) (lf 126458200129730) (lf 126458200129730)) (node (lf 1035953273856082082) (lf 8855464099248444571744) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1433745) (lf 3309935) (lf 972878686393663536) (lf 1433745)) (node (lf 94569476931722) (lf 9150359765465805717532) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192777) (lf 900825483422728250) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 1130514567077117972) (lf 7584194637) (lf 7584194637))) (node (node (lf 10537312389) (lf 126453166161960) (lf 10537312389) (lf 10537312389)) (node (lf 132503030849709) (lf 100059450884136) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1035933474257207360) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 1130517867088445482) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 131950724382778) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094009373) (lf 1026940568519524392) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1035944469373550668) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 7453223273088327909388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 7969930273233320935450) (lf 13221798021)) (node (lf 1351717) (lf 1080983766665396314) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 7822284278442500816950) (lf 13490495625) (lf 13490495625)) (node (lf 61029808365607) (lf 137998105485324) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9731940489) (lf 3391869) (lf 1071975470918910040) (lf 9731940489)) (node (lf 97318390292645) (lf 8412580074508629049372) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1035937872303685690) (lf 5839167571) (lf 5839167571)) (node (lf 7449960551) (lf 1130522263792844822) (lf 7449960551) (lf 7449960551))) (node (node (lf 118209782145171) (lf 1026915282369413164) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466515) (lf 117653516009512) (lf 1466515) (lf 1466515)) (node (lf 136903762043093) (lf 8855419045659984740416) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 1130525565414785092) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 1008911876090232843) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 136347495776296) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 126450951569484) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 7969876222341210996748) (lf 3211543) (lf 3211543)))) (node (node (node (lf 614411) (lf 3490135) (lf 7969930276531855818784) (lf 614411)) (node (lf 88859811120682653817520134) (lf 126450951569419) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979607107) (lf 981884780365316150) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121016393) (lf 1130500272620437512) (lf 8121016393) (lf 8121016393))) (node (node (lf 5570224147) (lf 85765799510027) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 1080949679992700956) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1008926169741606970) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 1130493677161185312) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563844233) (lf 981884780365135879) (lf 14563844233) (lf 14563844233)) (node (lf 7986405399) (lf 1080969471201902632) (lf 7986405399) (lf 7986405399)) (node (lf 16711950553) (lf 1117002666804346952) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 6272586614173472079880) (lf 2105565) (lf 2105565))) (node (node (lf 778271) (lf 963880277192015879) (lf 778271) (lf 778271)) (node (lf 1859779) (lf 864785691555921964) (lf 1859779) (lf 1859779)) (node (lf 53332287299617) (lf 1008922871877861460) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 7969714097152671875092) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 8191291199919214952470) (lf 1335429)) (node (lf 123705863954589) (lf 963886877818667092) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276696404162) (lf 1116987273641558060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9445746397716005191840) (lf 1117010363385987158) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 139271) (lf 3514795) (lf 909828291207708714) (lf 139271)) (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1008906379203444790) (lf 5436465227) (lf 5436465227)) (node (lf 58830516477995) (lf 936825696159399948) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10537312403) (lf 100064886702120) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 1116978477548781596) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564384979) (lf 1117024657037197370) (lf 14564384979) (lf 14564384979)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 117653516009483) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124059) (lf 963886874261880872) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956933029675210) (lf 1026930673317609544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 5682272791614206427148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 828759098794573850) (lf 4630618117)) (node (lf 2886000675) (lf 117657073172566) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 100060658876470) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 1117015860944126048) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95668115996810) (lf 3359091) (lf 8781532981377116962864) (lf 95668115996810)) (node (lf 33538393350187) (lf 8043600157037493141532) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298454544) (lf 981890277923356730) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 1130525562193559572) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632915856606773254) (lf 136348770959400) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030833297) (lf 954863182198259752) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 8412670166292385923136) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 1130514568956166192) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 900825483422728203) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362526767) (lf 1026943867054456872) (lf 4362526767) (lf 4362526767)) (node (lf 15101305051) (lf 1008926169741606988) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 6494019602851450667020) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3178833) (lf 828753601639006240) (lf 1122313)) (node (lf 125905692565667) (lf 1035951066443415563) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013061) (lf 8412580088802280210486) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 138000521404464) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 3506557) (lf 8191264203610218119236) (lf 10805715081)) (node (lf 130303739125925) (lf 900805692481929244) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 119852807847994) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1130493676758532122) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659209) (lf 1080958477897957420) (lf 10134659209) (lf 10134659209)) (node (lf 12013838485) (lf 126450682773544) (lf 12013838485) (lf 12013838485)) (node (lf 15101272279) (lf 8855464081656258527296) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315055288) (lf 999910175803162698) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990878240020267148) (lf 1035933474257109003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441808032) (lf 819749695282135084) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025195679) (lf 136347495776332) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 8781559983183671934988) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1663115) (lf 3342681) (lf 828753601907441700) (lf 1663115)) (node (lf 127005875364007) (lf 1117019159478976523) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860392116362) (lf 1080963973643862070) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584129097) (lf 1130517864806744072) (lf 7584129097) (lf 7584129097))) (node (node (lf 10403094675) (lf 864776899690758172) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 1080983764853276730) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 1130500274231050272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139169) (lf 1026920779927552054) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277862) (lf 963880277192015912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52233044189259) (lf 8412670170690432434248) (lf 52233044189259) (lf 52233044189259)) (node (lf 974943) (lf 6493992579054663139336) (lf 974943) (lf 974943))) (node (node (lf 10671579287) (lf 1035937872303685643) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 864785693569187884) (lf 42336097181763) (lf 42336097181763)) (node (lf 12986944727638820388896) (lf 8855464092651374805076) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195173) (lf 8781442893991406600212) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe541ee5281879a4a0c940528b8de6346a944cbf1077a2ffa943d283198d4a1602e91a904e648547715283878a0ef463152818782313240ec2af101a202c46288d3100620748d492130782193c93fc3330dd21b8293ec07b056e0ad401480bd231549ee224803900c949e60fc91dca34f07fc8d3527780f61d9407f81cf036147b606c91ec8f9f1f3c46987aaa4eb3b8c34e8eeaa24f449c73652738eca1dbc3b8911b24e31c3c371526f85ee0be478f526d894a4912935c2971e21466e05a80b923353a26935926d1d1206dc746526d838206e4756526b9d5e3b740de8e90a4d30344748526786c239a2932cf0303ce3b42919d2331d860794762526383c63bec0f281e71dc6469c7655261827e03cc0778eaca4bf0aac8e9c0b123a6202a92ec8d11011496e25384a324723a747ad925988b6463e022918ea4af1d948aa8f34a4ab23144015253819a031c733525185160a44738524f8fee493646287aca4971d948aa8e7ca46301741489230a47f034491f8ef8a4931a7479352478eca129c922d1551e4d490e11585e8a483016c05891f7029148fe066923d82f639ca91dc0d5016120964728824a4731d948aa523781a2033473752359ac61b448fc523383ce07b476e4cb199621b446555231806a01828d1c8d30f6d44368d1832e917f1c743b6910d117d238e3b6910d11c548be9068f66a45b4834753522b81ba48a60278092a44f486c90f522591a6202a8fad1f51005488e0f281b901620234910c7c111a21ed290fc079008a024a90ec6cb1a29486e3b9816502be076a90cc773008a011c0ef4c318d9630c23d2c0b10f4a1f2a90bc7c50161485611c82b8a42708fc13a521180f21d94241520d8eca4832907d1dd1dfd483629785eca4171d942539209a2aa3cfa8d3c07b234d481e3ec813ea40b4554775520381e61e7a900cbd5054a2d8a8ffc061000a04fa198c3310161208e41184a31cfd47f603f80be8f3f1e7c05851fb918a1f628fccd690dae35925bacb750d962dda8fbc7d923eb23143e2479f8f3e1f1a411c2fd23de39fc05886f306631f2419887a38f46208a8f9c69d1da147c603980751dc547be06a80cd1cfd47b603c81d3233547ae46887d48f2f016c3cb51e980b600dc06591e780c2468605891a10f511f9e45a87e6a3cb30d43688c2ea3c7114c21151e1879a084a8d7c8050f3f1e7c3ed813ea33f1d948cf91a51ed646648d751df83da04fa8eec1cd2391476e46987e2a3b30bcc8ebc247057147563f191d391a61f0a8e8c7f30429473e10991cd8162472e8d087f2a3931d948e3c07b035d46768ce81b900f23aa23cdc0b506851e4e3c987a900c11e5e07980b10f821f0c3e287930f2e1e6c3f987e30fb208540ce85cf028147163ed88b51009470e09f806123831f5446887a8a37f084c08b91bd8fea46ee46987cea373034c7b551b782f63a1a8dac8e72367236445451b1900e02c43d187c8a34f1d948d351afa2363dca8d6c7b90f361f4408b51ab80f6469a8d4c23f04e5469e08281b2a34b0cb48d1c0b11036468646887c0a33f1d9406a832d10361e4c3e080b1093e465a8cec1b5036e06e47608ea92337013404951998eca12948cbd1551ec5465678e9193848a0a0245dc38d0eb91e9e3d388baa323012c88e518f81ae01b28c6c7730e52105c285518b8eca462603d81b2849f093c1288732a30f054c1c15185840e0f828c1c35306c945ce3b685fd22e6235a8c0c74f071a1d7a8bfc74f0f120e443af517d8f0a1d6a8bdc24b005d226e2fd873909ae226c43684faa2f3091c027826aa2ef0e641b251758bf221ac8b9c8d9113145c626f85590b9204bc286516f872a04d41b247598e6a1d628b6c74d0aca45ae3c49169872e1d7a436c8cd10d922064728880a2cf03941a15165899218928b1c51910d221c6472887086730d0419c80bea2c315a43c3875aa2bf19148aec7790a15456e39c853909ae13e28acc01d005610828abc5212279455603f83f30909373e6e791550cd219f46ed51559bc219ac6ec4dcf9baa374c3388dce9b6b2e3c6de86851b69454e3c38762a2a30cbc8a7c80111a2206a8a6c2030a5e179a8a5c4350ea210ca8a4c8b50fb5451e3b688a1119a236a125c24904961cca8a2c74d0bc9450e18780bea283040c278513f8e421cb4299513d83fa179a89dc7890ec544e63a58760a26f127c25e488d91a2223289ac5730ec544ce05e8236a2630384036512f824244b612e802ea2570c3c372447f80fe11fa679c71f0a6633ca894c76f0ee6189230cc6190c261dea304c6090c021dea893ce7d0b123a12892c5330ea24482891c07f07da11fa890c453223f0fac21a511d81c61184036511b83fa182c2f4511988b610d288bc45b0865445622d84d2a22713a4275873106c644461348261005d443e2d784730d6216343b68881221b239446a42b1849a0ac2885c6b108e61a92167c2cf22131db440a88bd11b9441e2d784730b25441626280bea207231c880c8e511c543fe39190fd8f0e0e4c87dc5770ebd384608681ac9bd737ac6fc853b1c2137ae29f85451bd543e639a87410eb143de1da83b718012b6e56d83b3156943d627184e5005d43ce87986b317a943ce1328b328d9b1b3436780b0a1e316ac2e784db0b19124e35b85b5092543be29f854118d543b619386b9059d43ae25984b71b99) (ReplayFast.packedGroup 6 0x3c6c99c91e9267f4cec99ed1551ec14cee05e84a725fe3dca99cc28904020db41368f2d26320a6c78d53378d3a3d82144c26d03f2078c05e80b900b21d9414492791df249b499993351e3e49f415c82bb005200b412381b1090a3c440da8f2700ee4cdc46987b701163a4c9798f2107a60bec14b91a4a66f1f0c3fa80b1077e084a99ac26d266649b493c818f2596078c05e805900ea0c0405887c111a21ea491c8f270d3a3cbc371806100c60a742278f210dfe3ca2999c033006a3a4c93b8eb0a663016401c844900c549b63b2926c851302f4144932f89524bfc8cc532d85360182995c3091e754ca634e929f1e1d4c9e1e98332a64b4b9c98c8f1285130a24973836d03f2078c05e80b900b21d941408029005a06c424281b51e063cd40658075060202c43e088d10fe60f041094289a5ce0db4956818f259607e40f1807705121a7477d830926324c8e789829b23d14c6605e919285130db498c93230512198c8cac36d017a4652144c0bd05121b9c1228f1ca64701dc97392ad03f2078c05e92ff1e1e3cec18091e8a63302f41408287048a198c14d8f1ca55b469c1008ed904da3b24956930b817a4bfe33186e6a42b17d425f426f879a0d2a136c1f90402469c0f180bd00b209bc97f8ec51db2032c182930704da4c2c05887c5118a200c8f0828d1d8e4b8c765823f04f6193c37392aca3c302f405c91a904e64854765426da34e4bfc18281f91d8a032c137872b0e3e09b41c380590ede0f7c766829107a625ac8f052ff83f2017c98c92ff2643032c91b8efea5ff4c6413791a70e561c7c1368387031e4b2c0fc820103c602f402c932105220a347a38eff1e2a4bfc45a87db0ff24c4498b9304a64309bc0f1830523854c7605e80b9235209cc90a8efaa38701648ff8895100e09cc009800723854c66137820103c602f405c8059052a0c1498e931923fe225440391a904e64c7e90a8f38a3ff01643d887dd23fd4c7614a830504de07e40f180bd00b2032c0618e9124ee4bcc7578efb01de46bc8d45319852a0c1413781e3017a016498c88b50f8e20141398279001e193c05886e7263712a48cc531984de4c64988931aa3eb47d413c531b84de469c395871f04da0e1c0fc8201017a1dcc3b787810bae174478786e70dc61bfc7838621089e322c2178c6aa6330a5413791a70e561c7c13683870eca2d0a98bc765262b0ef46225313a2aa3c0a988c7f90fb6078c05c80590eca04fc0a380ed0b9e06c40da8214a61f1e0479d530d9df64b8c77b530583c602e402c8765027e084c076930484df0dcc13751cb8162472c10c426f83f2469c02c876f1d8a032c182826f07be4a6c14883d323c24abe1e2898ea3c3469c0fc8ec507a6080476c930703c602f405887c111a2206c19986e9255d11c676a929f1db509be8d391e11d1600cc1008ed9260e0c140fc8ec50196078c02c80bd261602c43e188d30f2a1f0446887f30f521ed40c792cb016a02e43b2806104de11c40d881b50426022c1e682bb068511c68d381f91d8a02e43b2802b01da03fc24280191d563b4423881c1011947868d382011db24c1c18281f91d8a032c0f18059017a4c2c05887c111a21fcc3d492771d5600d4030828d1d8e478495b530b80ea01c47659309a5e63a2a983c765094a45547685305836a06c2981c4a501614a6e1b98ecca3c306d40fc91a703c63b1c76291e125354c060f180b5017a1dc41788ef723c20d0a97fc2ff047e01d43e38805016209ec32786d90dce46647b952fd81e607b403a83a906e6066c96c91fb0fc94bee9408cc6a3af22544084f159e2a3cc403e91d6a5f30c3c37352f5a5ea3bd2971c24725c54bde2428f18a5eb0ea479d4843918a210a979c07905b20ad2910d22101614bc63e180b0a3ab0ea405891d503354bbe1878704a5db00d402c80cb036e018c3e78116a4f3032c0618ef924f23a4a975c0f101de3b848d38ec8a4c31d94930813f00f603b40d8523383c6472491952e987523cc2973c07d25614b9606d8342a5c701f416b82b6a5c3493c1094ad795ae0ef456652dd80b2030c96e52df8196030c77f8ef7256e3a4296ec08b00c64b6e92687b8a5b303cc09f52d787520aa296ac5ab09b6173c2c752d381ca07e48d3807b0e561c7c1c392d1861a02fa967c07505514a9e95380b0835f01ec3b98765061a0d0c05a80db035e462c07f81e0a59b0ecc19083d4a597327c95c838b234e1cac38f8380904f236441352c980b2032c0f38213027e4b1e8fd87f6a58b1d942f652c390ce20cc3df52c190224afe44a87bca57b3b7c95dc0db05c60d0a95ccc9f07163b9a95bc07901b60b8c91452b5846618923d2c7a510cd4ace12b8368a563093418882b88f43204400c88950f414abe8d382010dc63b64956c7811db54aa61868280a52b1db446488d911ad327e64f83c52529327e94092870eca325c4c292a90452088411981af193e17442f48ef2a557007402281e103614aa694092870ede4a328e6d1cd042d4a9e45a87c6a54b1dbc0b8817507b94a8e0b092a182ba0f7294fc6ff0dc54a564d99281250e0e543b2876f1dce4a541ee529d861a464a68ac6671a294a6e3b980bd016a07e41a182e303c14a661ca8362a52f239c441c8d911054a560fc8229035d232e46688caa5271f24058486b91b221aa948c12d06c94a3e2af861ea51b)) (q (ReplayFast.packedGroup 6 0x453e8a78332a68f0ae477d5345886a10f403248c191b2230438e534180b2078c98e8807112a1f7496c5339a45204f4395871f06e60e1c14a930ca57f01cc18280bd017201641d481951e720ae415a92f304720aec7538273018600cc04592bf100d4c361de8b36a3d301cc1b9830503c602d405e805903fa4b643ed88b5100a203c98e8291051a3bfc9868343047e47a299ac2bb05514cbe46287d925b14cb677981fd1db94c162e88223188d48a613b813d04da1d94395871f1dc23be40fe83871e5a48a4982926ea62f0f04621526f87824c5a914c2771df207f4796926d017a04f4395871f070e09b4770807303c602e402c876524de3cbc37186e924523c7c15c82b5005a0aec2428f270b124ca419e8f21019a0bec19853298eca4c8662d9311878a32fa914c2771df207f4796826d1dc21d941d49229197e4c162c49244a45302f413b8ef9060249bc79786e30dd207f4796926d043a48a4790930187ae3c92914c26d1dc201cc0f180b501720164066833105760b0415e8e9324523c42937c2771df207f4758c7811e590f0e02c828d006e018213bc1e3078609dc06582a1860a3c5213bc3c3040e04f4136820504ee032c0f180bd00b23b8407992d905424b243ec8e93036a06dc4628eb1105e466c9378f1f06024ab61d483ca8787081c09e826d040a09dc06581e3017a01641b98ee100e603cc79282a11d260f0c0da81b71d62466c15d926f1e3e0c041d492ad256e3c440bc8037047a3cac154880d1016231446987ad0fb21fd403181410a7a0862956ceb11e4a1dc41b082eca4df0aec02c92f305ba3c8478882fb052e00dc1968061103f493440f43c385423a4c1368ee104ee032c0f180bd0172016410982890ff20f0c1d488b51e3e208415c82b525e6091c15d8f211e220a5c19642a184da3b8403982770196078c05e80b900b206e410982890ff20ea445a8f1f0f760ad415d803301150a26079807303361d943f287e3118a234c3ec87f50282085428a85ef0bc909de1e083cd019604f413681e300b20a2413b8ee100e64b643ea87db11a222d43da87a90f8e0a84058926f1e2200dc996526f819602d405c8059255a018401880331d264adc0498f2105ba49ba956c26d1dc201cc1e680cb016a02f418e8f21256e0d0c74982bb240f00cc95642a18eca1cac38f8387262e4a0423a924484ef032c13681e325d60a8477282771dbe4b8c77182ff1e2b0a548e14277819609b40f180bd00b20a3411d91c323fe0c1c44a8ef5100e09da150c1e325d60a84065805900e64b643ea87db11a222d43d487c7100a481c74c8f1500660a3403052eb81960a4417c91c2a40f01640f192d90fb622d440287d511a21ea406580bd240e0a548e18061060e001c01b927904ef09dc95ec64f0dcd4ab60dc808aa4f33cec9718f1ca40f01640f192d90fb622d44078073016a02f411f82ff068647a615d92d68543078c02c82a125b21f543ed88d1116a1ea4402829523d13c560f180bd1e2a08fc17f80b104f6482c32786e71e910a261e6820704da1dcc0ee8289054201cc3b9820704da077402c81e305424b643ea88d10f521f6c45a880523d20a3414887d9118a1f9407981b5017a066c9038f15053e4ba2903c0bd25e64aec97e8f12a3d3032c0f180bd00b2470c03082f905fe0c1c00380371e2a09dc979864f0dce3cea150c0cb04da078c05e82a123860be417f8ee525e63b8a150c26d017a0a4414692bd1dc90a2613681b5019604f40f180b900b21d94770807301e64b643ed87d9116a23143e387e50336067414484831e4d0a2603981e30e561c7c1c39281077611d4058426d83c602f405c87650e561c7c8d3820103f209b4956828905420e1c93c8f2d1df24ccc99a8f1f24fa0ae415d8029005a06c424281b51e4e01dc8f483d3262e3c8498892f3116a3a4c3dd808aa3d34ccc93c821325921fe497588b51d621eec93b808b1d250a8605e92e723d2481c99782a0a40f01d403b925685434b9c14492ad03f2078c02c82a11df6032c98280b10f8a4c044628005240d4c1697380bd06124bfc79d5301a55a07e49738efb019647a414481e3016a02f405c80590eca1f043e288d1118a1ed43f987d9027e4c1407683cd07a606c479881b506864ca415d808a85434c0414492ad03c60164150800526410a869808289255a078c05c80590eca0a840d880ed264304fc3ed88b50f8e4ce2980c1f900be032c91b80c326023bfa150c1f900be0a8499082a1060206d48f48289255a07e40f1805901621f043e2932911a223149a087f30fb20b040a393451dfd0a860da91e903c60164150930126724ca614492ad03f2078c02c87c10f8a234446287f30fb204fc0a380ef26524d162ea8214a6870e2c1c053299d2249dc7575301831e4b2c0fc80bd0196033c7838e9124224ca478142a1836a4b9c0c792cb03f2078c02c87730ede020406181e126820aec15082c501621f0446887f3035e4c041b083dca683030c0f1805901161edc46987c326730c0405851e9a5ce0a2495681f90402078c05a80bd017201643b28f0d1e72032c03a830123d202c43e087c511a223143da87f30fb24c1409f83cd07a603b400280ef1e8e06c475f8343036a49dc15d808b1d4d47a61008765267d0a26956826d03f208040f1876506da0a247968f0d25ce3ce403a83012632) (q (ReplayFast.packedGroup 6 0x20c43e088d10fe61d941b683cb0d964ae46aa819504252dd6191832716a20c8c19380bd0dc609b413b92e716ea4bd20ccc76f040e09dc05e92070dc60f7c973826d0eca4afc1e98d57199235a41528f3b1dc61e040cc8195078a3ce410192c91d954afe13b92e7017a481c37182fb0ede081c1ef826d03c601641e991f1066233246b486db25e9481e3b78771060e1c1a3fec7c101610c1e985827685430f4c1d48be884ef09b40f180bd00b20a8413b81fb060e1b8c37487fd240e3b8477c8f2d24da01cc06580b10f82234440d92bf1e420a7499352bf84ee07ec9038ef9019609b477080730ffa078c02c82a11e5a49b405887c111a2217c05e83070dc61ba437f8f290bea113c25f52078ffa02f418386e70c9e09dc0fd82a104da02e402c92071de63c3403980cb052a4c149848f4707a64d2411c823f257d4c2605e86e30eca1bfc7b39307a2aa127c7b0530583c602c43e288c5100602f405c86d924264c7a95fc2b91e71481e3fe80bd060e1b9c327827703f609b40f180b900b21d9414a92071dba032c9149285057200b411c84850db201dc7755285a3e23b8c11f86d8a4531d942529204a40f0a543fe80bd060e1b9c32786e304ee07ec0f180590eca01cc9039229246a1b642529312a46b03340678eff0dfe3c1a914c0bd017208e411f9346a40f01cc14a87fd017a0c1c373864f0dc6078c05c80590eca032c8aa92070472001c11f82b924ae12948f352078dd21b6413a84a1094a20047ad88d10dfe206c9938f3ea3d30ea467b51b1852a1b623fec305017a0c1c371827703f60a8413687730ede3b8477c8f2d06020bec78f8f2125e64b8c37f81dd1d263c443108f29053606e42fa8a9e860f0c1c3dec309060a3cba183c30704ee07ec150826d03c602f405c80590f7a3cbc77a8f0f1ee6466403980b10f8223443fe91b11e760ae415a8239048e0aec78e828d006e096a8d8c26d1dea01cc0f18059233202c43e188d310161f8c05a80b90eca0ea411f82a9057646740cf858909063d8a3dec307054209b43b287811e5a3bcc3de8f39075246c48f0c4a7267946c63de8f39047e09b4779807303c601643b280b10f86234c40582af233f1a7499e47bd84da3bcc03981e3017a02e402c8765057200b411c8247090a3c6c7b0828d006e129c36c80b10c9e1f0446887a926890dd61ba836f117d0bfe3b282fe8d9b1a7467e430784ee07ec150826d017a1d9406580cd01863b747868f0f1dfe3a4497992111df60bfe78183a90d3a162467e4277854209dc13681e3017a02e402c8ec31d923b6403986cd260e0bfc76582b9048e3b1c14687bd1db60c1c32986d9019a030c9848ecc8f7b09dc1368ec305423b6405c80bd05fe3b2c15c8ec9048e3b1c14693070d9a01cc0f180590dce1b8c32787bd060a1b668d8827485ff09dc1508ed9260e3b24366826d1d8601cc0f180bd00b20bfc36c8edb0dce1b8c327829504ea201c44a87c901621ef606680cf1d9a1bfc76a46d984ee0a843c08ed8854309dc1018ec9052a09dc1018ec903fa3b14395871f070e0a84940926f0d9a09b47618073060a032c0f180590db2201c44a87c9016211d491c8ed08db30c14238c3c104e50a8613b82031d921b341368ec300e60c140fe8ec501961cac38f838703c602f402c8765054209d432786d90dce3b3476d91551da2129c05887c10f86234446987b5101611c476583a90d3a0aba36cc6cd04da3b0c0398ec50196078c02c876f06320f7c94393491db61b6491a46cd817a02e411c823f05723b2a150c05904ee080c1368ec31d9207f476280cb054201cc182872b0e3e0e1c0f180bd0ede201c400889511a21f2440d87bd25360f7c19992870dd21b343718eda8f7b080c13b81fd1d8a032c1368ec300e63b2418281e300b2201c44a87c90162200c462880d0f7a02f43b284711d9608fc1d482af0db63b6c37186ff1daa455424f8ed088e309b41018ec300e607f476280cb017a02e415a92f30576481c74542a180e60c140f180bd01721d948f088071002200c44a88d1118a1f2440d882f01620f2c1d48ecb05720ad401682bb090a0cb47688ecd094e127c238427783c602f402c872b0e3e04f413b922926720c141b98387052a4a148cf82a101864afc0fe91e9263a3a4440192f3118a3bec41792aca57f0dcc09e826d040a4afc0798373060a02f405c8059260a0ea49a6827904e6193c11c86e705724c3a9a6c1e30eca201c44a87dd029217542eb9329044a3242150c1e306e60a829a0c765094e4c4a95fc26d040a3d3c7a383d726524afc61d519f84ee48a499c8373027a1cac38f8387052a4a141828059063203348a7919f23d24d047b951e986e60a54942876f03fa0f7c8f4534180e60c149a08f3907522cda9a0c1e3017a02e43b282b9056a00b415d8485234a129c7b0519f80b20c141b98295019a453c942807304da078c05e80b926824c143c0919f25ea4d2e15d82b4a29f02f437386e30c9e1ba48a78278a50b0c1413680bd01724cb494288071002225446887c90f62206c3c08ef50dc61ba49a58ee5019a0cca9a5c0bd0dc609b40f180590dfe3bbc06784a1089e02c400180649e2f3ccc9718f16a60b1d949828c44a46b0c1c02c80cd01621f043e288d1118a206c401833304ea1ba4364864f24694d2617c80bd0dce1b8c32786e904ea) (ReplayFast.packedGroup 6 0x9dc9738efb03763c3c34e876505fe0ea467e846f19c90bfe0cc80cb01863a449088f0304ee4b9c77d81bb1e1e1a740668eff014209b48f887730e561c7c17f83a91e1a080c76280f3060e4b7c77b934703b50c1e02c8037047a1e8415741bb8332032c05e92350dc5066613b80bd0eca06648aa92ff26710666136827725ce47c40f180bd00b206640dd81fb03fa399499f80b10f86234c3f1880b10964bfc3b29155269e4d6c144d3591db506ee0cc826d04ee4b9c8f881e3017a01643b2933d04063994183919d22aa06ec98e87e311a61f0c05891f3075233f414486db1e1d4c761d4819e837702f413b8e6504da4b9c8f881e300b20ddc0dd80b0a33b0c1c0cc8765036a4c748ce83a919fa1b6c8cb935d88da337a8cec1b5263a0c1c05e8277267a3994101819904da4b9c8f881e3016a01643b280b10f86234c3f1880b109646748aa935ba6ae4d6607983a9034100260048062a6af3b449aac82f26554c7618380bd04ee4cf4732820325ce0ddc98e533d84ee4cf405e8e64a67b0c1c13b933f033209b497391f103c6016405887c311a6202c3f191f103c64cf40cf83a9269d4cf60f180b5269e46743b283a919fa455499bc781266d4676787919d07520aec0d0801305511f2e3e580b0833309b413b92e723e2078c05e80590eca06640fd81fd1cca4d4c99f83a901621f0c46987e31016212c18391550f5a355499e80f303354cf68cf93138f023d828cfc5b107521a742c4858b105e0ab4157847b1cc61df41db933c9aab3b642c48ed08f5b3dcc2c49196833309dc0f180bd0eca467c10181991cca35548cd915525fe0ea48f982890f5947ce76d84a71da10a2602c8288a3374b9c97f83769ccb4b9c97f93049aab06648cf820304da09dc97391f103c602f402c876501621f0c46987e31016455497f81bb1aaa066c00980f3055e47cc76d4d55a33e06641d481bb8f8a23143ec87c111a21fcc13b92e726263bea0ccd19f040606ec18381990f5b3554787419984ee4b9c1bb80af032606540da819904da47c40f18059036e06e473284a724723b4475b8e9d256e466c78c82bb006e08f4154880d118a1e643d687d90032018c9a283e3266b10f4991c515086539960ca91970d3711d42358ce486ef495c2538f3a837709dc9738307260a467c1018307032a06d4136827725ce47c40f180b5017201643b280b10f821f0c3e288d111a623143f987e31016212c3ec931d22aa06ec7878f03105e1a7423d82ad01120aec04c8e908377064c2d88195036a080c0cc826d04ee4b9c8f881e300b21d940dd81b703724c8c9a292d90a2a136c1b685e50bde086473292810d2a1a6c34e8e6106ed39961b68e65232e4a0434f869706ed4c8e7558e8b256e4cd298ec26d04ee4b9c8f881e300b202c43e288c50fb21f0446887f303323bec7658f3b263a4adc991519f84ee4cfc973935304da47c40f180590eca0ea418080b126ae1f0c46987e310160c1c0cd8013055e4d548cf8f72a67f02f43b292ff26364cfa9abc1b504ee4b9c9a98301075209b48f881e300b21d9405887c311a6202c18393551ee63c348aa81b703723d8475f8ea70d3a466c15d82aca6ab16243c091978eca465a9a9d2570b123ce29a8c0b5017202629a7cb751e754d1e94e836107014cd67658e8b1d8e466c11e9334a68b01640a0533d8486090435f88bea67309dc973826d24eb4b2c93a8ef4a6571a7423e5325816a02e404a531f874e0e7c45f531384da09dc9738ee303c60164989531d84ee4b9c77d826d1dc6078c02c8e9503721e0479c931384063b2c96c828926170ee4109530586024caa97bc515240f03cc0a05199a49a218a0ccc277033202f48cc920b25fe3d228ccc27725ce0664798830104da3b941d48e5f23e2078c05e80590eca02c43e188d30fc6202c42591551e7e20bc97f8f490d3a33f415782ad08f61df42c1858b0026090c12086bf033646561db88be905f0c041d48015002e068423b82ae87971e047a3419984ee02f497f882f04ee4b9c17d819904da1dbc8ca8d5507963b7477d83df07524bdc6634d55894e35521e5c1fd033209dc97382fb105e465413691f103c6016405887c10f8e234445a881b10621e049968f3907520f2c1b69319240e3c6a8cac26d04ee4b9c8f881e300b23c3c79d92f503fa3dcc8cc80b10f821f1c46888b5103620c41e59195240f0a5c15e832c905f09dc97382fb033209b48f881e300b21d944178ef51e1e4bd40fd81fd1db63dcc079919901621f0c46987e3034216248cb482f80b209b413b819925ce0bec417920725ef1a743b28781257e07f498952bf8eca4cf26aac765268212a46aa437786ee0dc445f482fa3e24ae441792079df607f45bac7811e7120be1e781e3016a02e43b283a90efa1e044178b751016234c3e180b1268235560fe933c96eb0ab41908b60905f1d9467e84a70b06162c05887c311a61f8c40582af055a004c121824105760b04161819b117e06d404c8e5683330f4c9038277017a1b8c3b7820707be06645ba92e705f609b43b88d551dea3cec15082ed048a09dc973826d25ea3bd40f180bd00b20a047a8836d06f20f2c76d932f105d3556136827725ce47c40f180bd017201643b286d3234a0a5c6aa8281264a4a1c01682450d3a4bda6aac26d04ee4b9c8f881e300b21b4c05887c7116a)))) (q (q (ReplayFast.packedGroup 6 0x446c92383731e064bac4048f3e8907196418481ef012201cc0cc80590eca02c43e288c50fb2120c973920d1cc23b2a241c6590122195c40e809103de0c24039805901621f1446287d90906467e0cc80590eca48347648e61a5ee17b2241c07d0612016405887c5118a1f643e088d1103606643b2872b0e3e17b428a920d070e34541488483056e0aec196832f0d964a02241c7c5118a200c3e088d10f5201640168239048e09d4139864f06e610d4763843d0905345602c929b028e3b3240ec07d01220664404c30b10031dcc3b2876f0bda17a405f852101d203943124657861201cc0f781990eca3c7c90686571d951966048858703321d94395871f1e763d8c03e92b11e5e196424f8475241a3dac1c38edb22364a0407983731e1e31340ca92c88cb33cec03e92b11e5e1ef40f7807303321d949068edb0caf17b407983730a2a490232ac7c111a21ea479d807d25623cbc1e192788b0f161c2ecc31525fd161e0cc81ef032e0f3c90682ff1e3e3cc47658581852212161b991c2879f0bec1828f2086df1d942f6851503de01cc90682ff1e3e064c76542ff8ede1dc418986e319e61c3a0cbc7650bda14542f481ef00e61dcc3b78319061e1b8c37f920d0a42189407280bf00fa3cd478f82ff1d960c1424f819381e60dcc92040918eca455404881971ee606647b08193018203340618f471d4e01e41658f390d3a0ea49688f731e5a194c393871f1a290b2e18592f28327065c7b08091032e3dcc253807300b207bc18480b10f86234c3f1880b1096064c9738f390d3a0ea48cf82af0026066a0c9c091032e3dcc253807303de016418480b10f86234c4058f2d03263ce434e83a9047e0aba0c9c1971e5a02447b984a700e607bc02c83090162160c2c581931e8e0a44378807d061202c43e288c510061f04468881b1cc60ccc88683cf05760adc11c82470db209cc78d86590cae0dbc16588be832701f43e188d30f2a1f0446887b5032e01cc02c830b25e60ad415c8ea7057608e401982c3011611bc0c98018832f48e40cb4483806e01921bac0e9017d0b0e019808e857f0e1c0b3837e84db0f5c7a54197812216240c8c7811ec502463b2915504da065c03980591ec202440c882f5061e0c541898f471e5a3ce4066823f052207bc15f847510390afe02c80b10db21f0432788d122421ea493d8f56832302441368f61032e01cc0cc86e30dfe3d1c679829d1e7206440f28f0d01ce248405f419185ee0a7406686e70c9e016497f8f2d047e484c36c880308ea231440682ae812309b47b085830b16398c0cb807300b23d9c067849f01220bd4187831506263d1c7968f39052208fc0f786d90162193c3e187c50dc2234c46286e91016200c88682af23520b0c15f869f06e902461368f611ece127c0488f3903de09b47b086e70c9e127c067807300b20c0405887c5118a200c97f84851e59024637186e904da3d9c067819700e6066402c877100fa4ac415a82b91e5a0aec12380bf1e360cfc1468f4705e60be4886809103222a4a136d31d04da02ec2c085870b1207c40cb80730eca120c2ec4651819a030c74c45d986260c5418782f500b2398479a8f3f1e4e033411f82910bb21b7c8908f530072112403287a911a22004404921304e60aa432a865106de0b0c15f88be8bb308fc370864f0bb21b6298ec26d062a0c3c17a80bb0b02161c2c481f1032e01cc3b2931d09064ce20ddc1bb01614cf642f84baa67301647308f5b1e7e3c9c06784a1047e0a4405886d90f821f0c3e2864f11a2234c46286e11036202c40186e9065e0abc13986b3057e18ac1ba531d84da0c4c98e52df8bea269a91ac1990dc61bfc6799235017e3cfc3b892dea63b162492b426d8b12065c0cc877104da1b8c37f8cf324723cd479f9235017e4b7e03c8e9d05de0b044a252359e7e3cd43b7877101ce037478183df24233a74177919d85820a82679c77100fa0ad415c80bf048e33ca136c76504da0c048aa858903e201cc02c8f5b019e128405887c5118a200c373864f25fe3c9c242c295242509de002806284db16240f8807304da121492b426d9e6a01f495882b90472091c13b4197832e46741364d078dd20cca136c07303321dc41d48f3900fa4ac418982b5090a0ae47968f610472091c1828f1b051a09b46838f6684db0164067849f04d946762c4819700e606643b883a926a601f49588313056a0ae411c8247090a09dc683c6e3017e1bfc679c0dd05e5121603e8313057200b43b2848484ef01647ad8f271e32033c2508305051a09b6373864f0db106ee3e2924d00c9066605e826d0332033406180cf03763b947468eef24224a7c99c41bb84ee02f43b281bb03fa48e467992ff1a0e46747b08f7307521b328cec78119e61d948ce80bd04ee066406792ff037607ec76d8f6b246a33bc28b85d51ede185c67b523583c609b413b92e723e233cc0dd81fb1a0e02f497f82890fca23143ec8edb01e6016428a8140a33b0ea4683c0bd04ee4bfc0dd81fd25ce4d3a679d239037607f413b80bd25fe1eb498981bb03fa02f413b92ff0f5a4b9c9a983a903f61cac38f87290b121a748ce8f6d19e608841118cc71a0e4a0429f8381072634728cec199019e07f47b380b508b2185c26647a19e723a542c48307a4223cd217fcf310dfe3cda0ddc1990196030c74892111e06) (q (ReplayFast.packedGroup 6 0x234c425880b0fc61f0446887a901221d94370933f075247a40d08cff002a004c259824308f2491299fc4ab266e1b8c189844f25ed4cde004807303321dbc3b881ef05fe17647988f21079e08fc121870f0dc14c4e3798ceea5ff0f2c7a44ccd8ede1dc46664277812201cc02c8276a5ef01cc02c80b10f8a231440187c311a61f8c3e088d110361ea40488f1f05224d1c032864f000a001c37081a104e61ba41dc8332a3d3024403980590eca068467f80050026019419182a8a3c31d949748f4919fa466e3658cfe9c5f06d404a4cef8eca38bc36b8e2c80130024973830d19de466c97f931b012206643b291e10d99399691c8f5a99df07bc6778009061a4b9c04880730332016497f8e6501621f1446287d923d24c3c903c765240d4a7e3c086cca40f0ea44d28781017e03a47b54cef83de33ba8fac5f5148d33be004830d00e6016473280b10f8a23143ec8cef0bb247a618692e7012206643b286cd0bda46548f0c3a9134a20028cac51500b214bc9038eca8d9b1d9479c8f7322aa0ea43668f6099df01cc02c8009061a39940588cef0bb20022677c009061a4b9c048818f03321d9467780e5017e26943c092f499df17343c091e899a312245054c978eca33dc2ea8cee8cab47d405840fb861e4a7a004c009012206643b2872b0e3e07bc07d86550bd233442f79155241a0e1c8f9926f232a491c1b986db192d46563b28f6b1cb6446c3ea8f0f11a2487232ac7650caa4c6c8f08f728cab1d9418786e322aa1bfc7b384a51eb503ee0f7809100e6066402c80fb19a21ef405887c5118a1f648cf80fb001207bc03980590332024466887bd01621f0446887f30eca17a42f785ed0a2a1734395871f0326395c88d920d070e3b14937821881f707bc004807301f64bdc0f78073001203ec3de80910eca455432a881d07524cdc67e481d83321e047b38f3901d23c5a32ac1ef00e6016405887c311a6212c40587e301221d947b58655232e03a41d4823f105e11e44d2819f055202240da82bb01323aa207dc199061e1b8c37f932b1e523cdc182823f103903e611f882f19fa067c0d082a908f21a5c34f877f0b7a03ec07c9194a60f234c4254009801202440cc93070946127c6689196a60f07bc00484ab012201cc0cc80590ee61d943b785ed0bd2145466887bd01621f0c3e288d3118a1f8c405884b0fb2396c8cf9155241a14840c993570c4a195c0728f1780fa0c2c05f4cd18eca0c3c8aa8801032e0a261d489a48013002400bc76509424c1a004ccd10f7a4bdc3b2915500e607bc02c80b10f86234c42580910012113400b933f262607bc03980910f86234c3f191e9051205a47b74017887a01cc0f7805901621f0c46987e301220f8c00a8017086a10cc0d0864f0a2a0ea436c81930caa0a343c08f171eda05bc76c40098f86234c3f187c111a21ea40f7809100e60164004935f075209de13b81a0a6bf1d948aa933f8f86234c425809100e64cfc32a4cd183de0244039819900b21d9418786e30dce1ba4327932b26be3cb478f844f06020ea40588cd10f8210bc4688cef10be175425f535f83de01cc182935b889e4d6614a934780b202c43e088d10f52019400386d8a65701f415a833f867e02fa989d32b26254cfe3c08f611e7211e416584891d4d4bde79687811e5d00263e088d10f520022979cf1f05963a4a8f4c4ab0ede1dcc31080910eca3dcc78786550bea47a290ec7f3043147de05891f70281345e3b2847e99cb2f4436b8bd499c7338c3688d1a99c7487468b44838912339436b8ce2812302440cc87650e561c7c24180c10196033406180cf25d64b241d492f300f24b4491c92f722363c0c77c920d24f20e1c7628f0f26730dcc98ec69d18994bde2e6872b0e3e3d6c9178e571e520e1c1b99279189a1a747b552f38eca3a8488d8e90a5d71d9477f911b1e814b263b2927b22363bec1658e90a4f73a841658f36a4e33cec1658ea884831f8c405884b0481120e3b291550905470e3b787710956128c8cb8ccd862a49c234dc4430971120e24183a903de0244039819900b21d9466685ed0bd214542f7869b241a3b4407981410faa1f6c3ec88d1116a23143f9880f0fca066c8e185d91ec6128c7ad911b1e0608640dc83d31d3a3cfc03c830d1001470e768830103321cac38f8f27070e08fc1b982af12d2470c36d82911ec649e479f469b890633341d4869aa4f30c3c40051b180d239869278218999b120c18081ef012201cc0cc80590eca02c43e187c511a623143f1880b10961f646668241241a39847684ccd89060c0403981ef00b202c43e288c50fb202440cc87650bda145472d85d9233e33340c9920d1da1396e3b281990bda145402c9207115133363b28091033217a42f785ed0a2a120c180807303de016405887c5118a1f643e188d310161f04468885f0752173438f876f233e08fc1578473032622a412186e10dd244dc72b860509861d6c6718ccd0cee339a72bd22f1da9090e02c82429153483476d419383de01cc0c9481d80b21b9c121c64f2361002602c800884830ea418081ef00e6162c2c1882f0d3a11ec15789b3055a1afc009823d0486090415d877d033606d41db8089117e395c72d804f0135202645488d90cb3239c3c144838eca45540f7809103321d942c386590906128c2538377241a3d6c03e92b123e6) (ReplayFast.packedGroup 6 0x32c06180cf1e0e3a848ee8eee84ef03ec00481990ee61d9413b92e71dc601ec8e481b301fe4b4415fc0db01ca078213bc277061e00240cc86e70dc6193c99592571e6e3b8c78f8077093e01ec182844f100206849ac42778186033c93d41a183e607dc76c91a71de5024679a92e31e31002600480cf019a032c0d0881d0cae0ea40cc80910012030413b8765134a4b4213bc657053e024400480cd0186033c0d0827701961d941d48cfd22aa0afc3c0869d0d9a446c78142bf8eca024432b83a903420afc7974d1582ce0e1a32bc009019a033c0d080cb0cae207697592fe8caf002406180cb019e4b240d0881d24e109de3b28f411ed649ec1d48cfd0d3a39920d0c009019e0334060809103321d9413b80fb0342194403c83a9017e0c5479082bf852a2d6213bc009019e030c06680c103323d04750830f00f202fa07ccf3f094a3d1a004c0f9001202443b2876f057e09dc98d85870cae0ea467e86db1ee6446c1ef8f0f199b0f4c65f4277857e03e413b8ccd062a48e40488765075248d49ae8cfc999b09dc004809103321d94395871f0ede34546664e5ba41a0e1a666cccd0eca024415f83a91cb63cb41488b58999b03e472d926d05220afc1d480910eca2d6213bc2bf01f209dc004809103321d94395871f199a0ea479491551eb6129472b922f06e60e1c6224e5b8bb2002413b8f4101f202440cc87650e561c7c3b7882f094a3d1c68ad11b241a0f7c1c38377a4de4ca215fc0f9001202440cc87650e561c7c3b782bf2636161c32b884b094e0ddc03e92b1257e446c1ef9341241a0e1c679c3d32651212e3b2876f1e763dcc03e92b122363cbc1ef8f0f05220f4c5b7465781f209dc3b28f6b094e45547ad4587a4163d2215fc0f90012066417f925708d212942c38f3883433d04798831319e503e607c827700120244039819900b207bc15f92e705f602c43e188d30fc6202c42586571cb60bec0f780730eca0ea44d281a1033e3ac400980f101e606d415482bb05820af491c8d1526ae1e0490686cc9a2b3b047548f1d00a63452758c76519fa1dbc3b8870b23363daa72dc65703de01cc02c80f9057e4b9c17d80b10f8a23143ec809103321d9479d8e5b0bda4a7a72dcf3b0122465494f46578bb20afe0f780f900e6016415f87bd01621f043e188d111a61ea43f1865701221d941d48cfd2472396c9248f2e9cb707bc03980910752068400280590522018232bc1ef00e6016415f87bd01621f1446287d90cae3cbc8cf8eb08caf09dc0f7807300b20afc3de80b10f82234440d80f900120244148910d0cae01f4788864f1cb61d9436b86d119fa0ef41994e5b81f20a44039805901621f0446887a91cb644840328f59087a111c21c91e91edd195e15f80911e76195c94f510d8ede1dc479b870b1ed63c4432786d119dd3c4603e80b10f82234440d86550db20db411c926f056e0aec1964d1581ba024a1e5c2b70576443215fc1ef057e0c041e5807300b202c43e188d310161f8c07c80910eca0ea44d281a1033e004c0da82a905760b0415e8f111a0f016405887c5118a200c3e088d110360a448d48243078249fa1e5c27703de01cc02c82bf060202c43e288c510061f04468881b01f202447948291047e46a4121836d0dc249bc68342bf879607bc07c8009012201cc02c872b0e3e0bec05887c111a2206c99b8f1f25ee0a4421e8d150dd20ccc993926f057e3bea788ce9324563c4268ac6e3016e133a1e5c0f904ee3ca479b830500fa0c4c15c82b503de08e415d934681f30024048807300b207bc07c8f49061202c43e187c511a623143f1880b10961f6441783cb25ce4d5479843cb9e9207bc1e58f2081f3176400481ef1cbe0244039819900b21d941e78f2101621f0c3e288d3118a1f8c405884b0fb220bc17f8d151e624ba407c8f4684ef002404881990eca1cac38f82770946127c00b9197238645549068f270b0e0e1c7688cff87520dcc622482f8eca482213bc4ab00121dbc3b892450e160244039819900b21d948f0827725ce4c140f780b10f8a23143ec882f0de61e0467f86cd075246542f6482fa48a09dc973930500e6016404884ab00121dbc3b8870b23c207bc05887c311a6212c40587e30f8223443d4818f0eca20ba13bc1ef248a1ef4039805901621f1446287d90f82234440d91e1095600243b787710e1602443b282770de61e0467f83bd06660a448cf8f2c84ef09dc03e92450f7a01cc02c80b10f8223443d491e11e5e0a4472d8065087a11342218f6f1eb20fac21991e98a2a149c0c98eda9cb701cc02c80b10f86234c3f18091006200140038033033a4d1c75481b50576026a13bd2450f7a01cc02c80b10f8a23143ec87c311a6212c40587e30eca02448aa819904ee17b48cf8e5b0cae14bc28a819326ad20be8cb8f3b25ea20bc99f91e8a68f01cc02c80b10f8a2314401809105224694139836d24dd09de039805901621f0c469884b10161f8c3e088d10f5212ac004876f0ee249143858091031e1d943668781232e3cec97a882f04ee4cfe67f84b308f1478625580090ede1dc4922870b012201cc02c8f4923c207bc184807d256202c479087c5118a1f641e5c3cb1a2b06643b285ed0a5e145468a52458956002466681ef095600243b787710e1e491299bc19905fd4916039805909564cdc17d80b10f86))) (q (ReplayFast.packedGroup 6 0x59473680090eca449c14443cb81f60c3c00487730ede0f2c95c8eeb1cda3bbc76e80e1017e483466886211de611cc2fa8a0c8797065c90683cb0ca30024742858182d63d3a1e5c0fb0ede1dcc9068621061e00241e591270b1203841d48f5b1e064b7c05f43cb81f61dbc3b9920d0c420ea407d830f00121d944d28cf7192e02fc29380e11d0217c473f42779eb6034c7814273801239bc0698e7e83431bbc6564197832e068211dc04522610686906934e832f002473a816501f63cdc18780091cea03847718f350ee61d943b78efb01a6065c05f86211e7216248fa41999e9616247a740f9916a1f4a004c76522aa002496580f903424b9c8cb91a71ede03e40d092e7232e1d9403d8199036603fc076802b04ee19448d3930500b2017c11d8ed11d6e3cd401a807504e602c48e1931b1eb60f2c7b0427380b21f043e288d1118a1ea43ec8272847703e40d092e7232e1d9403d8199036603fc076802b04ee19448d380092596090c982805900be01dc11d80b1094a129c24f8f731ed60f2e2f6911b0a42061211dc00925964b9c15f80590f821f1446888c50f521f6411d869d1d6600d4139c063266a050211dc7c111a21ea402c8ec1006a0a7403041a181f209dc00481990eca1ef413991a7239208ec0f981e90342490c762423b84ee03e43de82730ca2469c11d8581105d08ee07c87bd04ee09cc8d3872b0e3e0e1c00492cb07960a7c11d8587094a129c23a849f10963daa11dd27d057601dc3b2807b033206cc07691c9036a19448d3805901621f043e288d1118a1ed43d487d9221a201411d933301163a4c03082dd24d508ee03b805901621f1446288030f82234440d87b5057600249658291065e4694364926f0db209e4239800704760dcc0478ec705ba3a2a402c0591d9a3c4479043cb8eca01ec0cc81b301da469c8f091a884e700240cc8ef5232e3b947758ee100ee129c13983c383e606849068ec284e70a44066807d00124b2c02c80b10f821f1446888c50f52200c1e18ec306e6195413986c904720f2a1e1c291019a00241e180fd24623ab21e1c07d001201641e180611dbe00c401c8247005e0fac774458587a6084a15fcf591db5090e79f8f310d3a3d2207cc5d904ee00240cc87650b0a01ec8d391c9036606d407f8805062603e405281f303ee07a40d08ecd1d563b2c76285ed0a4200d48ee911b1dae3a2c72b82c1089a4b7207cc2770b0a01ec8d38199239219443b281b301fe201418980ed079e016407c85ed0a2a090c78f8ec91e4e01d40a087d50fb6234445a87a90f8e0afc05842438eca066407c85e904ee161403d81b300561dbc3b882430dc210d4242c4c30e1d090e3b2819901f217b428a82770b0a01ec8d391c90ca206cc07f8805062603b41e780590c9e12141488eb1242601d411f8807048622543d887dd057e3b443c9c37302910afe395871f070e09dc00492cb0eca1dbc24f8475057e0ddc88d83de890b09dc94d8f151d9903e613b858500f606648e486510eca06cc07f880506260f3c02c80f91e423c7c9998f2d00ea49b405887c1053a1e4a07cc2770b0a01ec8d38199239219443b281b301fe201418980ed00560f3c07c82911d62467c68384851da1467e370871f0ede1dc43948435087614cc22c870e9a0f08fc03a80590c9e090c90984a5100e3b6444a837323fd03e613b8f3f25363b3407c80772482341c28a843a900b06643b787710dc602fc387877310093ac62428eca9a0f3cc407c823f048516161e7800903321d947728eeb1dc2033414885850bda14bc76181f309091616004819905fe3b8c11f80771dca03340d08ef32452341a2bfc5850afe22fa402c0e701ba07822c0cf270b023b42328c1990196033490786508caf0c0417d8f30857f195c7948ebb24623d0213bc27703321d9440292e7061a0afc8aa9196900b1d948aa82770f7a0024965819900b21d948cf807b234e06cc15f80ed06163ac42f68515235247a434e8f271da208fc1b981450fb622d4402865304f547a68d38f351d9607cc8f051a980b23b6c79d8f2f03e60dcc88687db116a201414a91a89d630c2c00481a11d6246548f0c76500f606640d980ed234e0024965805900ee129c34e8f1f1d960dcc09f87db116a1f1c05880cb01863bec8ee8e949d6300240d0876500f606640d980ed234e016479d8f73221a01d498d87db116a1f1c75880b0a33f00240cc8ef5232e01f4185881d900220728cdc69d1e6d3ac606580c31d610afe3b98765057d465e0049274a32b1e0495f510d80b23b6c7888f2e9edf07cc76d8ed11eb31a747654f1186e604fa758cf0f23ba3aa240ec7811de509de07d830f001206643b98765103a09dc1878009033233442ec8eb11002005a758c30f0dc61b9c327827701f6195c004819900b21cac38f880126560ce40d08377070e469c7708305052a4a12668c76500f601e403f8e8d19a23baa732c301060a3c7a13bc0fb061e00240cc87730eca09dc40eceef057f01ec8e481b301fe0afc05f42778bb20c3c07d86570dce193c13b8301053e002496580590eca455440e807b1dc23bac24f8473052a26641e39284903b1d9407d865722aa0c3c37186e70c9e09dc18080750012066402c92790342005c05887c111a2217c40e935b1e4d207637480fb0cae00249658473089e12ea32bc0090332) (q (ReplayFast.packedGroup 6 0xa2456147ad83fa1c9c38f876f0ee219443828667103a0ea44178f2f1db60dcc3bf44778e561c7c1e18387002e00c405e80b90e4e081423b829f05960ae401687ad16ea1f4e33391188f5b1c9c38f8667195511de9a783a908ee1f4a1e1c017006202f405c81fb04060f0c5ba845b24361eb400f804505721b323d6c0b500d91b363b2934f07521eb436687811596212c78747ad8b121eb47868ea70d3a06e456747d38eca313462286558d3a1eb21e1c031040607ec00b80b5017a1dbc3b88b7502d60f7413bc7050695053e2c487810fa5005e039803103c602f405c872b0e3e03ec37386e30c9e1ba40a78f2700ba0c1400b83871da203cc1b98091047e46bc13d40919e6a024415a828f067a08769868b3882930dcc079830500ba1d941d4823f188a09ec2eb8149100d005e7ad81e303f6080c78182771ec2005c05887c111a2217c90a843d0882112c7a98f5d07d6149c219414f806202f437186e701f602d405c80090ee61d94395871f0ede053c1c3821d25c60b2c15a82b9067a007c1bb83c303fa077432a8a951ce601b456b8f24952b0dcc7628e8b1d8e203c0dc828f07722a5232ac3770efe065455d43c38b1202f4373864f01f601cc0f18f1b07863a9c04193091e5a3d9c147805b060a032432a421d8e561c7c0a78387006203ec03981e3016a02e40048e65043a07f4328881d0752325c7648e731e523be402d80f3008a127c06980b10f86234c3f18e2f0335325e0fe80bd0dce03ec05a80090ee61d943b7877f06e639ac767804500da2b5e0c08abd885e18942f2481d83fa02d400487730eca1dbc73a8f371df63c7c7658045093e034c0c985150bca01b42ba86248ca31dcc0ee865107521dfc40783731e523be46778e92901f3b1476a8cef1d15194679b8efb1e3e3a54765848903720dcc55e421d8e561c7c0a7838701f600c41028651043a0ddc9a9808307521dfa10ec0bd0dc6087419e93508ca30f0c32883a90efe020c1b9881c8ca31d9479b8f1f1d2a4d4c244837318ed053e01880bd0dc603ec05a80b90ee61cac393871f0ee207ec101814f25c60b2c15a82b90c8e077419e801f0ca205ac036837f02be115c1bb8e890b122b5c78d863d1ead194603980091ce6399c7428e7f1cde09cc738805d060a1294244880e829f00c410180fb0ede1dcc0fd8621029e341c1d48c9704061942683c76f0ee618843b28f371df64d4c79c85f519220f1467b4c978b12054464b4cff9d4e3c347b38cef837212245644cd18ede1dcc31080090eca449c7428e7f1cde32c62fa8cf68eff1d943bf414f829e00c245fc3a9263915fe0048e75075215fa40ed30106ed203e01e9222806300c403e830b101e22fc40e8ef4917f01cc407803100fa0c2c15a82bb05964b8c0f783750efa22fa655c76f0ee21c141e18cab074e020c1b98cef0dde3ca21d3c3a70dae32c2655cf2f06e61d947b592710f5a122463b48bf801209b473e477d81c202fa136c0091d0e129c739805d04d90e9e3b28c95195611cc63e439f874e0e7c3be88be95772ae41de8aba96eb002474389658f023a12407c03106164cac37143c38eca355476a8e8b09120e9666f83c518ed09b60048e731cfe39c47338305007a12240648197a442023a018c03103de0f0a018d1f1032e09b493a83a50e561c7c1c38e650eca0ea40188f271da23d8c02e823f01e60dcc62687810dae3d8413d85ed100e14540a4c8950fba0522018c3a90e561c7c1c38e650eca15fc0708031101e33f415f869d06e63cba407c3a90afe03840188765010617a42f685150a42203c7978ec9248e090402d80f311a61f5c0a0480f81c20ea43b9876f00ba0dcc76d82bf23e63b3c120928111a6331c3e183d701621894762845b018a01b40228e8a88ef020c36683770f020f5c7a840838b1235541b98f2c80630ea43b2896512d2311462684750b120afc34e847701e63cbc7b9823f0bda14540c981490fb61f6445a88c50f3a203c3f280190552066c0188083057606d40498ea88eff31146268473187d15fe0048e731cd64ce474343a584da49d40cb8e6500121d9473a8f351e3e3b2c79d80e1094e2dd42f6851503260e9488d845b1df6031474a83cb808a01b21d2c7650bda14842f480091cea1dcc3b78f370c4a032474a804500f20384115809485130e9c1cf858b0b061df434c8693117d09b6395871f032e0e1c004830f01f609b495c8eeb1cda3b847618eef01c20dcc05f828919a10e763bf839d074a15fa136c0fb061e1cac38f8197070e1dcc3b2876f079633fc40085e90bda14843128765075225a44d289b313320f04239826d132133fe187872b0e3e0e1c67180e1017e1d941d48969134a26cc4cc8d5508e60dcc7934ce38e561c7c1c380090eca39cc735912719fd0f2e187872b0e3e0e1c00487651cea3cd478f8ecb01c20dcc05f898512f20a262398970832f065c1449275079605940cb828924ea0f2c732920d24ea47c467191950752483409e8765094e1a744d78cfd0b12090478688d30f8602c406280d31d4e395c11dc45b0475338e1d4920d0eca3c3c3d687d308b6486c11d8acb109706e475447d39ee61dcc3b786210fa63daa417c69d19c520160b58f4a8fa71d941d4878119ee17d478743cb80121d9473e8e8707521a7467e920d224d0a260cb8009061e0f2c07280bf241a) (ReplayFast.packedGroup 6 0x24671912702ce120a192c76522363ce42c48483001205ec73a420d802e0f3c0f780730eca1dbc1ef820d1e3e3c8477c83a907a603444c68cc7197e11d42c480b11e5a0a863e085e911a217bc90e420d8ede005c1ef8031079e01cc3b2805d033e17a42f685ef0a2a0a8406e8477075208fc106881d100a2ae454a880b10220c9419482a9101a23144018470901708fc1d4805d03de01cc05881930f86202c7624ab987a6204240ec0090eca39bc407c3d3198e203c65f420d802e00c402e819f079e1dbc1ef87650bda17a42f782a108ee0ea406e8515001239dc77f8805152a2074408820d1e7a4bf40b58ecc952b1cac38f8475198e48341c39280903b002473b823f075201740f780730162064c3e18ecd1017234c40582a90576489a23bc7650bd217bc2f6876f07be0f3c7988efb07a6034440284771023331c407c47319712016395871f06ee054c1c3447783de01cc395871f032a085c3fc88b50f8e02c423a8e5b25050a8628a805d03de01cc3b9877105de077440283a9047e203c23b82a11d220b040638bf1055211d48e942a190220ea423b877303ba0f4c06882a1198e2b1c16084751d12064c0af8e8a90230024737919d1ccd203e1d485150eca3bfc74c80c503722b3c5658ac708ea0f040c98ab902a63b32402c1ef00e61d947988e951df606e406383d30ca3085c56c8ad50ff211d495345818f8e02c20cfc05d0ede005c1ef83cf03de01cc048819f0ca20ea43e9836f0b123c341e980d1198e11d405887c7116a20c4956858101050dbe3b783df0e561c7c1b747d38e561c7c7a387a18b120dbe241836f06ed1946040876f07be1cac38f8f311df61e84679848306df05ac1c3419f8ee61dc417781dd033e0ea41b784770b123c348ce8ea688ef1d9465f8bed07a60b04748436f8eca3bfc74c8f4703721624565419f8eca3cc474a8efb1e7206e41e9858915a9024600487651cea39dc737912707523332018c017006202440cf817b1e49067e0488f1f0752005c79087730eca1dbc1ef8ef907a632fc2c483a71e59024600b8031079e07bc039876500ba02440cf85e908ee0dbc1d4823f0fa60aec32882a902f6204444a87c91e9a1f8e24f923a8fa7037c115921e8ca305ec79e436f879e3cc479b80d506dd11de3b285ed0a2a17341e7877105de11dc1d486511e823a841608bf117da11cc5f54651893e194474c80d50f7b064c9168e8a8ca3127c1d480c90912064c5f582c102ca3b3223bc3cf1e623a5479b80c706df127c1b7419f80ba0f3c0f7819f08ee0ea411f86511ece127c06f80731e8e035405887c311a61f8c40582a90576487c8f681b51d7e03c40cd44778ca23ce20cfc7650ee20bbc0cf83a90f7a11dc7a08f67058216245f647bd9d4e19462c4857f82f6120e395871f0ede0dfc1ed837688ef1d942448beb19be0b042c48f46833f1d94395871f1d2a3ce479b85890912337c1e2817b06fe31da048c01700620f3c3b987650ede0f7c048819f074f17a42f6855f0c49067e06b805d03de01cc13683a9047e11dc3e188d30fc6202c15482bb243e0e9c0da819f033603cc6aa447787863d047838f6701a24c0a1e1c49f016203540698efe874f035c913426d8ede1dcc31087651e623bec79c8f3707a606862c485f51a9d02463b7801707be1dcc3b2872b0e3e077404885e90bda189429183870ca102463b882ef0ee61d943b7862101220ea467f85891596337c67b8cbf17da02241088e9081231dbc3b986211e623a5477d8f391e6e12241e985f51a6500c61e781ef00e600247398e7f1cea39dc02e80d5093e0ea411f80b10f861f1c46988b50fc6202c41882a905760b0415e8e671ce201e4027803123da0364734809301e206d40cd4031875207bc00487730eca1dbc7378cd107a617a42f692ad0c4a0dcc2918e6a802f00c405c80bd03c6005c7758ee100ee0174182809124ea3bd497182cb056a0ae42538edf1d1a0aec00f803d0342065c0628781265906860048e6d09161224774911d1ddd0246770830500ba3bac03b81e3017a02e407d86e71dde193c24f809125c60b2c15c8edf1d1a08e414781a081233bac07d8eef093e02f4373864f00ee3b840048e6d03c609b406480d31d1a024476e426d9dc608fc182805d001239b405887c51dce2314401816b04f60dcc76141a181921b62048c21b008a4c9200bc031017a02e4004872b0e4e1c7c00b826d1cfa3c9c7b183a7070e3b441b983c31e6a0ae401686672232194c04881a11eb50f0e7b187270e3e0ea462686d70cce312a1d3c26d0012201473e426d802e1ef401880bd01721dcc39587270e3e0f0c1c3847703fa15fc97182cb05720774016826d0fa601cc00487651ce639ac7438e6f1ce2399c02e8373094e00f40dc80c51586488c2398abe84db00c405e80b90afe0ae401682b505761dcc23b81fd05960774971829f0e561c7c1e18387002e01cc0f187270ede1dc413687050cce191c21a845d0eb61eb41d383c5101e0dcc794848325e51eb63b787710e0a3dac75484891b9d15fe018847703fa1cac38f83c3070e005c3de80b50afe1eb422d83cb1039212e34e92fa903b1cac38f83870afe1dcc0ee881d0752212c34e9281159e331c9528e8890973cbc7878ea91db60dcc417c1b9157120763b28f3b1cba3c7c74a8ecb1df60dcc0dc8abf1572))))) (q (q (q (ReplayFast.packedGroup 6 0x39ac1b983bd189d067e0cf8f3c862f0ef43bf4091802e00c40a481a103fa0a840c9872b0e3e024418b837f1e660cc61d4884a862f1d9488d876f0ee21c2c18b819383263d42150c76f0eca446c1e781ef00e60f341ed8193094e0a840cf832582f601f40048e7323de39fc02e80b10de6208c3e082bb11a20adc40d824724a20cca150c76f07b6064c3b8876522361c2c150876522360c5e0bd82a9801239d473f83a90d3a4a2a150c31703fa002473b824325d2037c4d980be834305240d08009010506860d08149002e002415084771d090a86395871f0b12120c68a837684f300244b241a18ede005c1ed8149006205ec5ba419f801205ec73b4193801246da0a4c031002e0f3c0f780730e561c7c3b783df034202e405e81491e4e3cfc7b18f0300ba0f4c06881911ec2080c1c38ed1250e0dcc61d83a90db61b2c79a934b066105260d080bd01721dbc00b83df00621cac38f81490b9a080c1c38193056a067c16e82a11df2396477f8f0f1d8a3bdc1b9828b261a09e2150c2bb0e561c7c1c38377079e07bc03982a107a60344943847505520dbc764805b06490dbe943805d064b1b2c19842a99e5e3c7402e828b23490a86395871f070e0ddc2c58f211cbe3d2494d827907a24a0488783bd187d09e61bb85830b160c9494341938e561c7c1c3876f07be0f3c13c81931df23bec7878ec506e622fa0c9c3770b06162c0f7807307a603449438475057e016c05887c7116a20c4150869d0d321a4c72e8f1f06e6064c61d8745263d0a860f78f2f1e760dcc956427984864ba497d41498ede005c1ef800902921f4c73b420d8eca32fc32a8cc683431dbc00b83df00620f3c0f7807300121d940d08e7d1e4e3cfc7b18f0300ba0f4c06881911ec2083404085e905521fe445a87c724b602c2106cf3f1e06034403987730eca3a740ee81b915b217a436d85ef239906863b7801707be00c400487730eca08340a481a1054209e473743258d321a4c1cf8c3a85430f3c0f780730eca0f4c06882a11e5e491c2f482a90ff222d43e380b100b6483476442a181a20f4c0f780730eca017419284a7054202c2192c05d01a20f4c0f787650bd217b428a82a90fee23143ec88a901e61e4a154c5ef043106862e683cf0ee61d940ee85e90bda17bc28a81a11df23c3c9a08e91018e064c9068ec4834307bc03983d301a20aa474981b911f60682154c1ef00e601740d081b91d52129c3de41a18eca19420a4c017006205245ba80d7008a0ca4393871f0cce06820a4c76f07be1dcc0ee8b7502923c3c3c08f0c82931d941e982a90292398c75382ff83722b54563828915b10aa63b28f731d5216240dc8ad483431dbc1ef87730ee21c2c31081a11e1e3c347838589262506863b787710e160f4c0d0814923f21bcc7b341a18eca3dac0d08f72841b1dbc1ef83cf00121dcc3b28e771e423bfc2c381491e8e083413cc04501ae15fa106c7651d3203142f6851503264834766419f80fa1dc48ec82b482931cac38f87a081231cac38f824325d23d2466387812502396c7a3403180620522041c3251cf900c63b88017006201f418982b9048e020c11c802d079e1cac38f876f0e5207ec0fe86e70dc60e1c3278091033e1c3c0be8533222d067e0fe81fb001239cc8938e8524a239ac02e926f04ea03cc1b9934c82931dc400b803100fa0c4c15a82b9048e0bcc041814381b202fa041c031062601f415c82470472005c0418f271e7e3c64781805d05160f4c068934905fd020e3b780170ee200c403e8313056a0ae41238239003e0aec17f80b50dce1b8c041820301220dbc0048e731cde48dc928805d07a64d22048c64f047200b41e781ef00121dbc3b88e771e423b3494d805d01e609ec3878807222e225428a87dd0285020e3b783df005a0f3c0f780730ee2081404880830e1e054488b408380123a142528082812300b4004876f0ee239dc7a385890e1e0ddc0ac9116810700247398e6f246e494402e83d3234900c60f780170e561c7c01880bd0dce193c0418f271e6a02440fd81fd070e3b440a48f6081233cd411f805d1e7e3c0c1e980d105264d22041c031017a1b8c37380170e561c7c3b787710e5202440fd81fd070e067c1d48ce30e1e05f422d917d0a66088411183770b12020c7b68c5121de310a0cfc1fd03f6193c1e78f311e3e3ce4765805d0b1203cc1b9926f269a0a4c13c4091806202f437180b5002e1cac38f876f0ee20f7c0488203070e08340cf83a9055201141b7c3290e1d0aa60048e731cee39bc73583d306e630ea0cfc203033d08363b7801707be1cac38f8031017a1b9c0488203070e0ddc32783cf03de01cc3b9877105de07740cf83a9041a0aa477c919d1d250aa602e82a90526484a154c23f00ba201c4018895118a1f2440682af055211d4160926901610836395871f070e3c8477f929b105e3a620cfc3cf1e623c7c77d8ecb00ba0f4c06883730526453a048c76f002e0f7c048819f1e5a16241b74031802e00240188e7d041a0c960bd8f4a841b3cd41d480091cfa3cfc3b987650ede0f7c78183d3041a035c02283250aff17a42f6855f0c4a0ca622d806c864b1d9465f87730ede3d842eb85d1197a4a3c660420d9e6a3cfc3b892108063005c018820d064a0ca42bf87652236162423bc17b1e9d11c63b7817b07b50ca63b2911b002e) (ReplayFast.packedGroup 6 0xc4024845b226105261bb82bf08e609040a4426d806205d439583690ede00c40ba80e10ee20e54382877306960d3405e82e303c24722120c3731e3e1a74797409f861e005c8d3872b0e3e0e1c018818f193e01ec3b98765013e0b2c0a7c2b9005206c40f092a502ea0ddc7a580fb88e63b3c0a78148813f0c3c00b91a70e561c7c1c3803101c21dbc3b8809f01f60f741a182f124ee01140ccc187032f1174036419188e605220a7c3731e49052618b8c5481f700c4395817506d1027e00b91a70e561c7c1c3803101c20c3c07d8e65013e01d40c78c9f0ede0124898843d029e0f741a5834325761ba415d8f4b02920ddc0c9847508e63b3c0f980b103221f0400288d1032e217c25d8ea0829f00c40249131087a03ec18780e1031e327c8d3807b0ee61d94394817503020e54286834b06860ddc95d86e9057607840d88265005603b4213814f1e4e3b447ad8eb71eba3a747a9837309ee124463a414f832611d4239814e8327016c02e8ec8829f05243b981e12466053c0c8c0b10f821f1446888c510be1f6425d813f06e63ca20a7c77303c248cc76a8e8b1d8a3aac069803b032d027e8d38f351e3e3bec9318ecb1e6e01dc02e8373093e034c05887c5118a1f64401813f00ba004c95e827a8063063c64f91a700f600247398e7d1cde39ac18281e906e600c4743869d1cea0c2c15c8029231608044b2403180ee0174004830f01f639fc139849f01621f144628803006209ec11c823f057239d2018c30f2579005e00b92e70062176493a4031813e053c01880170e561c7c0c8819302f605941c0819904823d420ccc3150e561c7c1c0837724e606620c9c0310322053c2384191829e00c400b92e70bb2002473b8e7d0eca1dbc3b88e8704f2446c38582a8829f00c400b872b0e3e064c04f814f02ca05ec1c08f51032209061988f4a8323005c018819325ce053c0c8877104820bc402280e500f208a404a424181ca0c341208342829f00243b28e8704f2446c072830d0ede1dc40a78276832305ec0c8424187ae0394395871f02ca0e0411092a9004a4b42106c1fb017d0646395871f253a05941c0414f80120f5c73c409f802e00c400492e71cea05ec79940318ede00c41ef801725ce1dc404f8f3f1e063cd41e983a9198e17647b186cb0e0e332204fc76f00620f7c00b809f0326053c071820d07520644194423b848a09aa106c0e30ede0f7c9738f311e763bec1e9845b07963bec72e87730eca077417f8e948343127c2538f6a829f005c018876f07be027c973819303420ea40c8814f0ee61d9439587270e3e1dc411d806d041a115c312875b0c8a17942f4914d085e02e405e8283050e09141c082ed02ea025c0ed8e890f5a1a74567423b8ee61d943b780b5074d08363b285750ac617920d0c76f0ee21c2c3b28f311e76397477d8f3707a61bcc6b48d57051233220a7c26d029e0ea47a38f0d07a608320c8c765008e011490c8e8915962b3c2398ac8813f4b9c00487651cea39dc73783a9101d00c604f8017061a00240c88e7d0342027c0c880091cfa005c0c980308323064c04f8017061a4b9c8f88191034200c2102d1b91e1d0686070845b00da006c0108801222e178426640318ede1dc438280e1061a4b9c3b987650ede1dc41a5834707ba00c4178804500da0e3c0c08abd050d06460f792e7260a0c3400487650e4e1dc47438e751cde129c34e83a919fa26bc12088d30f8622cc05880c104e6031473381910dd21b7432782832242091473d86451ce218f4687419180124b9c73a83a90d3a0c3468d87270ee22d841a3868105c6191c687414982923c1c0648e908293034c0628ea0813f005c04f8f610bb2064204fc1ef002e0c3497391f103264c145ba80e102920d0c1a582bb033e08ec1508205013e06847b98f390d3a0ea419882ad06da0de4406932f1db106860d082a19e9e1e047a8423b894a129c7b94205a5ce4c140f791f103423dcc79c869d075226bc8e982ac834312ac186858906ee0de4102920725ce4c3a0cfc76f0ee21c120a4c1ef25ce47c43b9876f07ba00c40a4823b03ba1b320a4c1a1033e3c34069849f029106867b3814f1e6d05263b787730c424c140a4819f1ee63ce41d4869d047a26bc8e982ae833f053c98741938bb2005a0a4c7651e263c6c77b83a90b1232c2018c38f2539005e00b80311dce00240bd8e6c802f00c4770805d1dd601dc00b83cf1dca4ae43b783df1dba07a41e980d10326052493a8ef500fa129c05887c111a2206c14991a5264e0aec36482b704721b620a4c0d107a63b8402e92b90e561c7c0a4847519e60a4c1b68387229e48320a4c0d103d201dc0cf86e9052605220cfc0d103d2017405887c111a2206c14993268327005c0188ee1079e3b9476e80d11dd601dc0f4805d1de648a405887c111a2206c14993270dd205243788ef48293017437186e10626193c942409186261b9a041c04900d900c60048149010600c400b876f0ee21d940a481a122361c2c0fe83cf03de01cc395871f0542064c0cf809106fe120c19292811e4a3d34239805d01aa1bcc3f187c111a2217c89b85ef0bd10c96192833399920f1463243258de63d32048c149001248f403981ef002e0f3c01881490eca068488d876f0ee21c2c0c984a70122067c192817b0eca446c004872b0e3e39fc3798167070e)) (q (ReplayFast.packedGroup 6 0xf0e461871c80331e7400c43a78f3200621cfc79500310e763c8801884ef032c02c827686f303cc02d91de84e7079413943778c0e455a1b7c0e32229026e03c809a812f01e404b433180fe120215cc07d05710ace03e82b2856b01f415a42b180fa0ac215bc07d056d0c963b285a0862f1d942d142ff8eca1692165c7650b3d025603c8094812701e4049409980f2026215fc07b1c2106b603d81ac835701ec0d541b180f606c2157c7650b4d0026004924a855b1d2c8be42a987e610ca150c04922610a260048e8084f300247334277a5c20182139c07301e206dc0cd426d8bee11348d8425b917a2052121c56104831d343ad420585f603441e9832c83670aec8f641af901a23143ec81a183de01741b992d8833f07f42f641998592096a0cbc5e90bd6139c2d2419381ce133a07dd09106e6405a058c5d51849027e4198850806323443f0401781623d2c00b91a70162064c0fc818f0e561c7c1c08c9f00624b9c3b2807b036600a41408315013d00c600b818f0e561c7c8d380b10702327c3b7803107b603ea0c9c017006202c40c7872b0e3e469c1c08c9f0ede0f6c07d819325ce195a0c9c017006202c40a7826d031e1cac38f91a70702327c3b783db00f61dcc3b2877106ee11d407d92e70326462c0d880bd016a0804140806d048a0bb404b81e102ee06640cf8f00832709b48d3802901fe0a040c380b7032d064603880c7059200f404540b18062005c004819102f639f403b81f92392072c0da91dd234e00243b28e771cd6494c7338e6905f6016c0f9803b0326022c3db88d30f861f8c0588e7f094a446c742419380120aec160927d1ce906463b7803107be005c8d380090ee61c7c39481911cfa3cfc7818ed102ea03441e981811eba064c1008f610c3e14cc28b85f31a91064e7ae91a71da23adc077805b1e0649948e481b504261fdc46287d90282145428b92c51ec10646018819125ce195c3b783df002e064c13681750302066402d81f3034202f405a820100da08140cf8eaf1e123c3407785170481067e38f91a70e5214cc3b787730c3e07cc9738193035e03441e9819e840b129499d419f80b601dc03d8765033e06c40da91ce835f3d0c7a385170be635241de8cf0833f016c01480ed05020db40cf813e8343005c018876f07be4b9c32b8193033207cc02d826d00f61dcc3b291c90366078407680d700da06840d782050483067c0a042059e12145428b92c51e19068605f831508b606820d7c017239206d4018876f07be4b9c32b8193033207cc02d8077035e03441e991ce835f005c13687732392078406b806d00b600c49738657031e3ad42ec8243193e0db40a4819f8fb622d422d87c7035d066603b803125ce195c3b783df002e469c7628ecd07a6067c0cc85d923e5067e97389e30bb20afa0c9c077234e002473b92371cd639bc02d81f307a6064c73480ef033e080474284a501621f043e288d1118a1fcc3ec8219027e05041b685cf06ed067e00491a71cd6016c03b8765239206d410987f70ff2231445a87d90f8e05040588515094a17b47424193801239d473b8e550eca1dc493b80ff1cce0bbc8c582c125122fe41008be90d2e1a7c1ce8e848323005c8d381930e561c7c1c3876f00620f7c00487730e52064473e8f271e7e49947818ed104da05d41b980d107a63adc0a481810faa14347ae88d118ae1fcc27b82191ea617dc88e8f5a8323005c8d3872b0e3e0e1c3b7803107be0ddc1e7818f193e064c03b8475032206040cc81f3033e02d406082050161067e00b8031234e1cac38f83870ede0f7c1bb818f193e11d40c88175030209b4239806d087a116c8d38193079e01dc0cc81f3035e1f043e288d1118a217c3ec8205040209040da819f01de3ad475d8ebd1d7e17c425c80d11d5d09060f991a7032601ec3b281b124c203b41b981411e56145c7964205a34e064c03d8765239206cc0da80ed033d06be03b83c301623d040688f06833f07cc3e087c511a223143f987d9027e0dcc7908ef9247e16120ccd1a71d8a3b340f480d107a602c43e088d10fe608641098ed70be606d476c8201239106461bb818f193e11d403b83cf234e064c0048e731cee48dc7358e6f06e607cc1e980b116721f1492888c50fb2499c0a4c0ef027d00c6018801700f61d940a481f9036600a496992a8829300c49738017234e063c395871f0ede1dc40a483dd070206bc64f929d25520bc4102801f24ee036c0cc41498062005c8d3818f0e3e1ca41c58c9f255200a4016918b040208140c08533222e005c018838b255200a48c582010e3e469c394818f193e081405a81810a66078c03d876503621dcc3b7862102923c0c7688f5d1ec217cc28b8c8b078a33c20a4c1b5061a4b9c8d385d9260a0afc02d819f06960f340c881a100ee05248e7420580624b9c0048e7d1cea176434e8e8683233bec34e8f0e82930814069919a8063005c01891a70e561c7c1c381f92392072c0c78c9f234e1cac0a48364829f002473c414987ae05ec1bb80091ce639f47358373032103ee07d8376813f3ccc34e8f508063005c8d3872b0e3e0e1c018818f193e01ec3b98765013e0b2c185814e813f005c8d3872b0e3e0e1c04f876f04820f740a4426d808e09ca0a4c18f193e469c0a48f4a848300c4395817504da09041b4427380f61dcc3b292aa8483) (q (ReplayFast.packedGroup 6 0x1b6432b870b11da32ac29a8e6500ee01d47338a7b0d6e3842733c73d09861c1430e86c70b9a1e0a732c07300e2081c11981c5076a277a72ec73d13fe39743ac4e63879e195c3534e5f8e5a191c322805707de108272ec8270a6a151c2a08a2b1476171472dc4df0a1939561a98366902717644094827904e395472cca2b1caf16e450949358d0a24d272ac827027238be48685bd1425209e088807300e238bc3b48827038e396a666c75502a60e02413c7eb104a38bc3b4807300ea209c5268077110233342c94e2f9c5e04b4671cce3121938be4138a4d02221cd4039807700e20f4423a88810d2e23840e38e2e9ad30edc72d48278e6a01dc0388d69104e395c53d86c112ca1b0c53488af0cae284c4ac86991caa0f3a413cd69104e297c2df8765022239643bd878f13be0ed472dc12d1219396639a84750d2e01cc03881c71a1f243468789aa9caf35a439a807700ea395c1e885d91c21395e33e8a690d8a2fac4ac4e5589360edc2038e2f921a04e45154e1194ee373e36586a49ad31aac4138a5f0b7e1d946a48a7b1aab1e2c3bd4d498d6e284a68dc3c113bd343e1e28981077a277c658c389193f1e3c11783dc904f044464f81351456151403b807119622324413879910d613ec38d8d0f0ed2345624c8a129a1f01cc03a8cc6996304d46588a2a9a0f17644294cff99be293426a84e709f628ec43585d519fb22642fc4cf7882e457a64fcc9f026a28aa679c12f121933c62e8859099df01cc03b84d509c2164c5264ce3876226aa66fc07300ee238426c888519a321b427d4c9f8222151439e8c9f10d646cc27d84ff0e32284c247c07700ea123c3538a76999b1c6c663c3ab135532c62a28cab8e7a1d6264fc8c90eb1325e3c6877a8e2f232c27d87170eb131de25a8c658d6e1262626c6310c5e00ba4f1c5b713c5310e2ec83d097e31384165433f866e0cfa470c5ad11c12fae1d789aa96eb14d43ac4b6182720da256dc77b12cb1aac4b24ad98d1624d2567c07300ee16a42df85c5159d2b5e03980770b92170c567ca4d11c228aa564c33d0e1d2b0e2b6917c957b091c1594a9580ee01c454a48fb80ee01d447d4abb8b6a284a55cc2d304b224d254ac4b50931278e0398071076a08440e249af840e0f724c6c8cb0eb1259603b80750d8229a453b88fb8c521a9a472c78f0ef5238626c859291bf01dc2538792828701e40a148dd87d6115421948db80a2025246cc0e7017d235e0e0808a91ab00e4066829d08920192469c0c7091600fc04748d18b8e0782466c1ff020a06aa311c5750c3b188c3bb861c9067022c4198214918b042c0d5427787a607a413b48c383e60dcc09f48bf89ce16fc2ee82ca917b03fc0fc81cb035522de135835506c922d61f5852f086522ce064803f0922023a456c1ab238e043416548a980560404081843b114f196c32f8732914b01e40ef48a38b921dea450c3f707ea1cca44fc0750602475244ed1c5027d1c0e1f884208c3307543bd86190e06134244bc5c903b90b9e1738096908f036c423489586a60d8a449c34711131e341ee487f89421e4a43ec0330886124443bc06310eb4b6c046486f809a025a433d1eb23a1216e187834290b3011404a47018e061c043bd48558606485a423c04f108d214625187929097013404a4849875207bc0cd484785c6025a420c0fd02b520f602b8420907708540468833a3461fd2418c5b908ed20be2978438905b1e543dc4823889a17dc034924f0429203e4078116903b1244046481b8066018240cc5f7042920560a091c504f500668a4801885d30ba43bd481187d61082329c24b04d50be62f98517042a4b1c0a0427585f2194c378915104e9203e8f587cc901b1e4c8e8480b8f264cf2403c4f7023120161f5843a9007493403248018efe11da3ffc6b508e11ff642f84b88ff3013c04b47f1a28e18fa3f7c0d9012d0f0e28c86cd07851f8e3e681168fc346b404547dd81ba025a1f8c3f107de1cca3edc1b501291f663c287628fab11d436d85f88fa7039c26643858d3211d21bec37d0e4a0e123cbc1f10f2d09b602c826c8fa304c489747c980ea4b5a34dc0cf0d351f1e25092148f8b0bec99347c381e24bb23e0c07125b905260f381488f7b079c9a242c380e20b0a032c05900c9018602c806080cf0164033406380b2018a034c05900d118fe39b863e833701cc0cd408f80e2023a155c07505550676039819c811701c4045447b80ee11ea13dc05d04f509d602e82748283016c0a0414580b605120a3c05b028d04fe02d813e88f301dc23c408d80e20232249c4b5092513fe39c84fe89fb1ce427e44fb8e7213ea23ec07708f913e639c84f88f6f43dc56d47ad876643b23d0c8cd10e91e7646688a088e32364238479991b221521d3c8c5074d1e5646287d08f2723443fe439d91a20e723c8c8d110911dfe41e883a8edb20f4416471d907a2062385c83d0fe11b6e44f889c8db3227c44446cd913e21da34fc89f10dd1a6644f885a8d2f227c3f74657917a22b232ac8bd10b1194645e88a28bb3239445345a79066225a2d2c83310fd168e41988668b4320cc423459f912a22da2c5c8951149161e45a88928b0722d443e457f916a1fe21cfc8d3073d120e46988408903234c3ff447791c21db223ac8df0ed911c646b876c87a323543b643cf91ba1db21e5c8db0ed9) (ReplayFast.packedGroup 6 0x123c53f89e322d6277a0c9c48f14fe01dc03a84030f0a29ec0c98899236639da0c9c48f14fe100c3c38a5f080a28ac2d98193022227fc2a18cdf149a1e1453d84b719fe1ddc2fc85cd059612561f98434880b27fc2478a7f08061e1c52f878514f612dc3bb84950a16138426f8ad9149a28ec44185ab0ba214f467e4403832604444ff807300ee01c424b8a5f080616a456b8a2b0b921704509890d149a12c467888871116195438584990ed2071a201c495091e29fc2018a2b0a161c8c3ad4403892e297c2028959092a27fc6798543149a1d943bd86c50d86284c2658a6914f6100c25990e0880b1c7c24b8a5f092a1014515850b0f5a1ca4534877b157639b2202c71f092e297c0c9811113fe1ce46798cef0b66293442e83cf0eca101432b877b104e29a238fcd690325125e2478a7f092e256438f83b7076624344ef822f072e0f7224bc9ff1d0e125424b8a690d8a1dec74287290a1628aa24bc9ff1d0e01dc03889810ef61aac3618a1314f629dc20184968e3f27fc7438495091e29fc38f8a690e6e1af43d68a2b1cae10147448e7b11f51eb62858ad9110e096c3d64e89891e0e6453f471f891e29fc3ad89ff1d0e1254391871f19de1dec28588271456195c39c8e57079d3a1e2e28ad714552606247898114fd3a1656b848f14fe1e1c6798a4d1a371d943bd4cf380e601dc68d88e099df1acc53b4ab98f0a1dea47dd15b0ebe1d3451d485d8e7216cc2a184ff9cf613fa3d6c6bd00e201d455c44958326284c3d684950b7a33ca42bc6c10e1d125e25988fb1a0e125a24aca130f5a39ac1fe807700e2126c42985d9092a105453488fb14ed12561fe807100ee284c0c987ad1cd6126c42e870b0a1201542118495091e29fc42b8adb8ef6260638f875a90af123c53f87870f12297c4ef89e319e51eb6509819300aa0ff408889ff00ee01c451584210b720fb4677807300ee215c429886d1102456c27f88e11476150c52688bf14bd125603b80710d56209c214cd070935064e4ff89811456064c52f85b3092a1eb4736841f883e008421447ad892a27fc4c08a2b0326297c2a18ad7091e29fc03887ad1d023a8c3bd878514f612dc2658fe08f5b27fc4c08a2b0326297c2a18ad7091e29fc03b8f5d0ef6284c3c284b10996438a24ac9ff130228ac24a8401142512564ff89811456064c52f84950a862b5c2478a7f00e201d47aa8fd7214e0b843bd878514f612dc26590e0892b27fc4c08a2b0326297c2d989590f5a29a420286bd00ee01c45098a770962125468388fa8f5b27fc4c08a2b0326297c4ac85430b662b5c39c8e6d15b61eb47428e870c891eb62478a7f00ee01d431387270ef629dc3c487850d661a9c4ef8a7b11621c743d64e8780ae27fc4c08a2b0326297c2a1807700e2284c21084b107da3f6c3ee90e29d0b01dc0388fb921121934740c0511cff0fb42104adb891e29fc03b807504ae2b6c3c48a7713be0ecc35287850d9629ea56dc75b0e42191a0c9c9ff130228ac56b848f14fe01cc03b878715b62384526876503261dea73ec72f0c9539ee34f8474832727fc4c08a2b15ae01dc0398adb11c2293472b848f14fe1e1c03886ab1426100424d885710a621b42ec915b12ca28ec2ee861b0326187a708c7870ef52b6e2478a7f0f0e26045158ad71a3629343b288870cae2b6c73d8a7a95b7123c53f878715b5346e4438657091e29fc70883fd080a29a44138d1a9cf7221c32b8e7980ee01d473bc79914ed38462d6888510da123c7088a7e95af123c53f87770b522b5c52f8acf110a284c43684011c23456c1208a3a95af16a43bb848f14fe01dc0388e1115ae243450984b10802125442b885d10da1c2c8ad89e31476277c73ac74d22d138462d4807700e2221c32a8a130962100424a4d1b8c8a1c843ad498180e601dc0388935149a26042d485c51426297c2588cf1110e19547358498930324d4526850d09be2b6451d88830bae226468d898114be16ac2fc84b114252606391848f130229fa68dc723091e29fc29e8a5f13031e1c87f875f13020e6c68d49358b821384286448f891e24d45344dcf8d5e23ea687ca9514252dd6203849a95b301cc03b84d509c2137c5268a3b0b2b175c2ca448f891e284a3ccc6ad1b9d123e56c88c92366209c2478a5f0f3216f4687482780ee01d435586c11c2229ea3cccad91192220c2478a5f159e1e6446588270e6a01dc0388e6b0796126c1fe8b750ef61e3c4ef83ad135539c6132836896eb01cc03b87290eca144452688e11455123e56c88c92366220c3cc882716ea28ac7388a131cd60ff42d98e6d00ee01c424c86450c4e123a739c39506d539c6509882715b223243cc888316ea28ac2d9807700e233be735849a96eb01cc03b8071157633bc6788a4d0b8214441fe841713fe284c258849495b32dd44ff873d15b2297c2a487588d4b1acc1e885d90d49399e3aa838096eb1cf45ba8e669cdb01dc03a86ab0d82284c53d8a77152a341c6e74e6795b2297c413873d0eb2151429f8a2b1476399620b8e5d89be143a56cc827142639747338e6d1cde28ac2dc8e6515b22432737c4170a252b661158ad89cdb1cf45ba4e659cba399c509873515b208cc73289df0d2e0ed423a8e6b8d6229da56cce6915b229ea734c78b09861892733ce5d14261de43bb85a90b8e2b3c48688871116)))) (q (q (ReplayFast.packedGroup 6 0x39640e18e8d878a3a820e1c0b90046056c0e18e5b1cd63964746878f0466187c2e683c50e6a23d44b983b10b62065426c8eab0b1e151c36c896f08ea39a44c386b712e13a3605c802302b6070c72d8e6b1cb201e403d8eb302ce3a341e28e991c5d3a3648489030a8a3a32759c0b90046056c0e18e5b1cd639641e288f51d320654755c07900f63aac7f84eb1832a3abe03c807b204e3ea40e08fea9d5b0a841f04eaba05207047d64e9d847e0e724b6c6b31309070e74e807f002e05740b0877b07ba1aac09a80b90046056c7498eab02ba044439a8e6b1cb20f1447a897312da0ec42d8819509b211d434b86d90386163c10885cd0c3e25f2755cead12f13a7674e8eaa9d5b0f044e94eab9cb20f144be878f1d430ef44b64e9d804602e4088815b1d2639ac72c8135078a23d44b989790b6e065426c854509f621a444085d10b1d3a4e03f807b1d17139c17f4e898066018c96d82c29cd7396401180b902b601e403d8e6b1d163a247508e930eee3a7273bc2291ced3aa65128545148d3a9e517854514c13a4e7498ea384520f72750c07900f61de474ec1dd02ba077a749c07f002e45c403e807b0ef63a442e18ea107723a4c4e289d31d3a279a750c07f00fa01ec4b9897d12e225e44c285451d3b11cc85483a920a53a664b9854512f93a4e4e4854513b13a4603c807b0b8e08ac0ee4e8d80fa01ec82483a921453a2e03c807b02ce05840ec4e89804602e4735815b1cb201e403d8e89045205740b381df0eee3a1c4c583b913dd3a2603c807b1cef04b40ec4e599cb223e409680230172396447c8e6b02b645c44ce807900f607640b3822b134e01e403d81df0eee170c4cc89a51cee0d92743c74d0ebd39de03f87250ebe26ec4d9854508e64332735c07900f6058c0b481d89cb339dc72c81971cd605a41ee434f869e0d92735ce771cb239ac0cbc0bb017201fc03d876f0eee1e343c789b7032e1b8c4d38317134a26cc2e886cb21b13a1605d80b3068d334666883ca9cf739ec27c4e6b8172008c0ad8e771cb239e44dd807900f624841ee823302ba269c7358e2e9cf31d342b287890ebd39de4b4839507822642736c1bd1f6939ae2a48545132a267472e84170d0a26a272cc9911caf0f044b44e2fa00641240de8fd29ad30c4412682829a93345412292a90ea60d4c1b2815d070134561868cfe9a1f014404b425384a609543994cff848a0a0a67ec5eb016a1342679c6070bd533be07484d099c703941eb834299bf03cc4d74cc780ee12943c94beb82620daa5bac0db05b2025a56dc0e503fa02fa56cc42b005d18fe314863e95af1cd4567d0f907664a5255dd2970b1d16962a785a50f6529fe0198489011929ee2c4847894ef0b0404592c1259d29a634e847a94bf466425d4a4da5b6022a51dc6db08e9201e02088069457170c0ef4a1389ee152a3e7c44709ee018c3e7811893ff042c8c449df873e1eaa4d7c05b23ed26ae02b802e930318cc4b2c7530e650af605b86e2847b0bdc11e82bd05552566293890d83fe04140ad48fb861a0d1a1a6c0db012d0d161a680b706891dae2ea89af0ed5226e11983dc8ed71dac29b889a90bb135c29b84fa905715dc8a947ad8db623b23b4c789072e1d8a394c5c50ef51c562e2850a892f1d3c247c7850eb9100e2738324848703fc0d54193891e29fc38a849703261e1c394840314bd064e38a882b0f5a29ec39487690d2e01c4121890d00e6071410386d90326100c52f8acf1cd120ae3b4869700e2090c4868073038a081c36c87290326100c52f8acf1cd220aa394c6cd091e29fc42e8a5f0ae215943948a2a8f5b1c5436c86990d2e1da4121890d00e601dc03881c5040e1eb42018a5f159e18942558d1488071a5c20147ad8ed21c5434c87ad10bb123c2bb8a7e9057352453d44038ed2090c486848f14fe01cc03881c70222100c413c72522ed1ca651d85d509ae1ca238ac7151cd6284a38ac769092e11d441587148ed3090c7174715892e01cc03a8715198d125e6718243904e090c457849712ca29ea24bc243115e39e2121c8270d56090c52f85c70ed2125c526807300ee01c434c86d911c228ac56c850b14260ff42d7849a904f090c52f85c7091e29fc3c3876915b5090e3b48497149a123c53f807300ee01d42d58cf1110a221c43686550cae209c51584d910ba23ec53482430f0a39dc53d4243891e29fc0c982430eb628ec39085370c8a0ff427c48fb892e29342d5807700e633c44438655104e28ac0388a130d762dd242ec6ab12ca343c53d482780ee01cc24b8a4d0b5633c444386550ed2172409c882690a7142c3968644904f064c03b80710a2639bc1fe8a6914261aec24d47298a6a1ca23b4c497149a123c53f87690aee297a3b4c535091e29fc03980770b56174467888850f4215c42b28a2b14761364394c7450a31125e09684968e3f13842854497891e29fc24b871f14be16cc515857112691c7e24b848f14fe1ca472c44978b861d942478a7f092e29ec3c2877b0d561b0c360896512b229a432b8beb0e6e0f3a24bc5c30eca1c7c24b877a8e3f1aac38f87690f5b343c52f47698e3e1aac2478a7f00ee01c403a8a770f32195c3948a2b0e720f3c5098beb0936256420386c514d11ca62b489348e3f01dc03a88530bb239da24bc48f14fe1e244ef83bd1355101606e84d08807) (q (ReplayFast.packedGroup 6 0xa8e08982a3123f1a2c33889368547044c05d8395123e24fc49b87890e9a19cc49586e7124a1b4489a82a31261247e1ca868d0cea2a04500816f8af244ea089c11300323b3472c874b1cd605bc34583c5123d39ae1e289869cb30064766839513163964546893b0d0a3b545384e598032396433e868b1daa24ca72cc3951316006449f86811daa29d2679c74b13171e243ae411380323b344db89211daa044a4b4c7890ae21d7a089c681135103ee03c807b1cd5006600c8113137603ec0cbcecf136d03ee1ca8019022626ec39a8969032e25147628ebb02c202ec03f80250502248467989a71d8e262c4648471076e23e434289a90d8203ec4cc89b30ef611cc2e189a499e700644b480bb004a0a041ca894502c201e475988f9133202247d083731f75262e2d985ab133a20a44d2411380320e543c4898502261d72151c0b90a2a17542f590d8822702ec3a6874b022645144d089ad054626cc37386d721b126161ca87891135260e3c683da92eb191c4b9c72f06c525c61648fc092db01fc03d85c3062d25061ca87891d4523be3a5875c80330f1400c42a38baa175c52341c3896a1f52089c0b900fe01ec39185eb055d006600c839500fe01ec4c58941075e25b4089897d038625e441489730e7216cc23a869f22da25d4151885d0b9a0444157873106c90a8e4b683af0b661ce423a869f00f201ec29b84d708de081c27d811103b223d40db8eae838701e403d81c311ea3b24151446f947617ea151c941075e39e44be89750b9e25cc26c873912e2443c4c241c3832a39e44be85ab0afa25044b683af017201ec2f3897525aa173c36c8ef108e9044e00c898b072a044c75988f5032a39644a041158aba3a1a089c789072a02e403f807b12f216fc45f831705fe1c8c3af8cf307b900661ca816100fe01ec76d81c313060f1447a897d1cea25cc2dd801912f216fc45f831705fe25d42e684d50e7e14ec76e86cd0a3100664b985bb12da23bc1d7873500f201bc03e807b032a11dc1e8870b110223844b8808908de3e9c7cf81c7038a0a8c08a81130032052273ac82912f2065472cc07900f63b847d44e2f84660f82503c5bd140d285e3c78395113525fe2dc898c858f1b043bd41c39db601e403d82c712fe070c2e48e5883870b1c0e1497f930625fc48185b30a8a1d041d787351d7e24024c1c07900f639da4bfc5ef075e1cd403c807b12da23d47658e9912e616cc23a869f045207740ec85c3022239d2163cedb075e1cd41ca81610b6e0b1c1e2896d12e611dc1e888290e1622044bc819525aa25d44bf807900f615647708fac92ff16dc29a89710112071c0e2811112df081c0c349118d7e3aaa163c5b71db60ebc39a83951d76151416389110e821d6446484710d7a285a488c5450b6e1cd403c807b12da25fc2388717119204443ac8e2f0e7e1a0c4ba856312dd0b1e03e85450b6e06d41d7873500f201ec76f898321f2232423886ab0d663ad43c6877b122240c41638fa893070ebc39a896d130a11dc152871d0d1619e44c389830d8218b4323825705a63b8604489709dbf16dc2a283af0e6a3b7c23888c921f2247a76fc6b312713b761d78735119e11d487c896c9db70f144a04ed9929a1ac44ae4ed78b7a16c45054ed580f201f4760c6c51d813b462b3850a9d9f1a2c4904ecd80f201f419e871a9d9701e403d8ec98b9204e40ef4eb380f201ec7594ec7a1f21a3c29f89950cf2268421789ac9d8b1acc4d94ea78b8a154c72d4a17878a25fa488c5a9075e1cd44c289110e8217042df8ea7142e3afe35f898d931a0f2a749c0b900fe01ec74985eb062d3aee03f801692233aec4884eb38b8e08bc0ee47178b661cd42a2847507961a7c38b4eab8d66285a750c4730b1939d627d84d912f120a603f807b0b8220a2735c22903b1396611481dc9053138417f434f8d0224fa0b0ce591d1a058472c80230172056c414834f0aca05ba414c78902dd0d3e72c80b90046056c0b0834e8e371b0c17746958d660a941d586a30cae20a21a7ce7502df0f144c5416182c23964735816f03860ec42d486951d660d3c75083c50e353a8605c802302b601fc03d81951d411c6e39a894112da11dc3b683ab054a3b1a34ace8d1cb11a4e32b86a282c305bc72c81611d7e3a32291c3b912e1058603c816f0ef201f41778e591cd6070c1d885a90e6a02ec03f807b0dc63b142918eab1d8e058434990350d2a11d436c87810b211a4e349869d08ea11dc36c876d07561c6c3c0858e82c301ec7648ff302c24132764c07b00f23ebc0e0902b02ce4132763c3c51309148e03e807f01761b8c05c802302b601e403d84e7117e0abc7638cef0a46414c7d6903920ba415c34e8489142d3b1605c802302b63964735816f038601fc03d81951d8a3acc750ceab1d8e3a842738523055d3b1e03f88bf0b820f1474c4ec381763b0a762c16f01761de403e807905de3b0e059834a9d8309941784c4398861a8a75fc77900f201f419e82ee9d7b0f3c3d386f89d770654529434f872a0d3a75bc72f06d13ad675a8a850d72257275ac6ad0d66257a759c77725453ac6342867d127505be7358e5902de070e1e288f482df39640e1816302de3acc0b48eb09d67008c05c815b1d263aac72c41c39cb2070c05c802302b63a4c755c3c512f13a8603c807d07523f1c0de8ffa8387) (ReplayFast.packedGroup 6 0xf046ac46358ea618d43994b15a37238942d88b14a37316ac2db8b0ea36f46dc69985af1a9d46de2d585b51a6146d63428b3ca3631b0472c51afa35e2be42da8b14a35f16f42db8dcc9b8f15bc2864b11962216d42db8af2953f16f454f4b119b8e16f45884f278e0a3c9c3845147a28e46d48cf46bd8d7a11c28d4c4d9234f135c705515b8f06456c2fc51a58d76101c73d519f8dae1d0c3c1519d89b239ea8cdc5ad0b7216cc6df51978986188a3b1c5790ec546562ea8782a31716e41e7516ba5de1c3a8b4d2f90e1d09062b282409cf71ce473d515f8eaa054c299515b89561b1c3825157809e026a8a8c2330c3d0fee1fc83faa29f0f3c32b91469c1b14ec2a28e0ca26b1abc89a51478c561b5c350514589861c1289bc08905a537463ce8f48985b30b435e86bb183530b661686bf1ba144d635986b1182d44c688482d295f7022423a869909352bb6898913515da16d457d51358b6e16f46d951318b7216cc2dd8af0a25f013c04a5127960616f46de44998956126288ec6b10d5e375288dc08105e544662ea846ea22b0fcc1984e7f8c521abc73f510d8d1e19dc5e347ad8f5a17e2881c67d0cfe36b27d6c73f1f5943fe18582b8a1ef00ac23f50ed817a43b20eec18f03b943be274802e8e331c6438887130d4e221c2c9471987a2398c440871884ab09541238646a1db0ae4016847ea1b319e45d350cd8a8a151c6cc50b983fe04140d650a98a762632853c2110391428e34f84fca1131d0c3688782a0cf42d483385f52171421636586d71c75378e2e885d51bc535e629f85491af141262758732908321040c546a98c561b5c354502b877a344a813c7a10a31405e09e851aa007150c29b8d8c9ff7099c3254ff3842228ea7f5c6b508ed3f1e39b8fc69bd314f46f44fd786220ae27e9c5430a8a14dc6c84fc78d5e18a47314fb98e7a26327d7c3130dc53eb629f898c800f0bec0034a038b7a280a419c0c510650be60f582f8913f07bc44f4823819e208a136c0cf04d93d3e0208f4e9e6f033c79b4f0181a23c0277ac0c51de93aae1f28eaa8fd301c43f44695875e1a527d0c0cb042909d6149827487af03941eb4f498d5e3d22779c03d1de52076064881c91af00ec46b459589b61652678c5ab19e12a5635b8a94890b1e2c242487d819221f23e4c3010f911f1e06987c68f8b03443e247c180661f02768c5c51da1293624f8a4c9dcb08047724f9f84023c3a77dc03b1df518fe357863e92d30e6c4b449318d5a24c247dc0e111f521762d9885c85cf0374173414980b60522161c0c305853dce3c391349edf01cc3b2807724093db63b281b1005611fc00b45998402166208ac78702293dae0968e6a85630c441584f6185c23d847b3c0971ec7008419847198e32164a7b0c0b705663d7601683309eb70c4c05f4f598a4223727abc5670c3539d61178e7493fb15cc2b489fd080e27d27aad10905a13d4e2aa850a9ea30c341434f4f89ee046a1ebc3d7046d3d2e1228284908321040c64f49880e18fa784cf091e921adc35a8dd09e933c2472386bb1bb93c2635686b10d5e374a736cf091cda40a27a3c5c50a193d0e07480e50c393cee33f8f3a9e831d543a984369b5336a4338868b170d36a65c686751b513cfe070834a9b473cec6d1868b17093cee34686891799102e019840a9e7314a42f64599821a166279bc44d0bee12fa79ac0d710b13cce123826a9e63138419242438402090a797c73307e23cb631a802e9e570fac2194a4d87ca121c23c440b8186293403040438086110431e840a9e531e141cc875c9e4f0d0c361834a9e43171c78fc78b1dd53c7601a80cd00c13c6e18682829e0307047804f19839a025278ac1cd03593c4e2d684d909f13c463c191030eb13bd601d8ef4947728ec2ff4f0f8b3606b24d7c1e701a226ba786c86b09f13c260e081b71f593c1e1ea85ff0db620e230ac6150c1e1dea781c11103113c06164808a9dff0c9c1d983d49df70704062808c9df31d541c34ef78f2a1f9277ac1c1107520b601d80c510593bce164808e9de305fc0f047a58f4a12f2777c73f0eb13bae361877a9dd318b4323482d838220b2773c73d0f053b962cd85e899bf07b466f4ee38b821dea416c08d105a0462770c6c10c893b7e01c80631dbb102c76dc4830f550e463a7839113153b3e362877a9d93135c27c4ec786560f5240fc81f065d0a36148828d210939f636282651cfa0d8a75fc6c50c993aee2e181e09007200c4314eaf8042009c01690f50a1d3aae24f848708f21024421884c9d471a744d94a77816e1b9a3f4c2fd018e485a2ccc59923110bde1278280800f0ea416080070336001400982f6800f1fa43f391d70f761f24003808a85ef0bdc53b43fb87f61cca386c59b22a91c2638487750e193a661fd83309cff0f3c32b86a0910f195c4434e798eaa1cca73bc4e3084539d62e386209cd70e2c8c1480990121a82501c3b7140521be3bc81dd10de076a72cc62d0c8929f6323864500ae39fa501c6bf011228061e78655093924ee1ab812906d124de2d585d10b190e162da8385092524c6364862b0d41247e209841b005d0a8e35e83b304b20c8416a416f8ad624d2089c0191d9a0e54089816f13160a8c48f8925950219d449f42a3927629f433c8a8c82df044c00c8ecd072a0a8c49d8a7d0cf219ec546816f1405))) (q (ReplayFast.packedGroup 6 0x2f7414b8c53054a12c485751b786a639e2862c2a505a541e683c83d32189469e8d3872f04ca4812634c5c318d1469e36080b1248d441e0a6818498d313bc0d3833105fd2fee88391a68e77441c8d38df08a0331a4635854518e50d3633c8c06834b133438740b18d820d3477480b10f16099494792b081630d343608ee900a201e45fd80b105764a3c1a6862d0d823ba402880790a6a4acc2e484150a0e140468780b501b61c2438786c70ede47543f7818f034a00bc94b81a70e66259439d8751236e470c92d8d4d157635628dbc759118e440493a91b7239a49a2058c34d0d823ba4028807901622fee5fd841504c2049a797d111252e4ab25fdc051102102c61a6862d0d823ba402880790a6a4acc2e484150a0e140495c928f1a1e02d406d87090e1e1b1c3b791d50fde06940179297034e1ccc4b2873b0ea202c460183c117cd02c63ac88c722023c4493a80b117f50696014824923123cbc0d292a6a5730d34360926d84ca3ba26f2d26d1bc94ace1a6857b0ea218b4740805100f2005c1f5851f252e1cca958c70f22d64b92956c12506c930f61de8c3ca5570f1465952a9806a018a146c3eb252d0876944821c85170a2c7c0828d20fd4a9e2709252a54735141de8cec886f0e0c0848732869b014421b834d25454a963aa9048a54710dc947870900a229dc04b529f8c8e1cbc317863106d24a6e092802ea52f0d541ab802e9f731cd47dc528b86b24a2a947c0510fb93e2e101818a85170a2c7c541a58bca13840d2528b86b600ba21bc265086d4a261e083c516a14a0618a8282834b17942e182ff034a17aa788c73d1e21379666583c518cd378e6f18de4886f4a0420a9171086d4a1e0d382fea50b10540979282a4b70ef492d528392760da41aa802ea5030144360927f884249ee3178646852f318c36b8c6085170a5c1458f868437068c08f821b03b147363c183c5239949d693a8782824f172487a802f024e14326aac5c71aa949466d892511ab549e60f081df0436462293bc26505e549ce9398ceca4eb0f041de8c470ba23112939cce70802336a8c3c755230d49ae096836a99470ef498b4c8999463222693c5451881348e6918d2d1a8a150c6ad4d239a46151c2a28d26a4a349ac928506da16e0f4c8364def87320daa6f2cde50bae37ba7c5d08d051a3e2a938c1d50ef549be65d83c518ad49b61e083bd18a149ae6ac85d11ab5496e92d8d00a4d3316455d8c5a9c23171c70852678202040c399526583fa17aa925d24b211a0a547c55263971a2ea429c8bb2a4c346240ec525b957633d292bcda91716369c33c8daea4a7170c16551cda39a3302928cd3b1ab235147898d2ca49312c4924524b85260a747c3497f8e6a14ec4bf52498802150c870524784ca192a8b2c78b0b8e08ac8b2812d06d21fe40f0524586160d1a921c4d90b5a163a91fc7510ccd48f6164840aa4770fac21b52398d061a1433e8b8aa46f1a145bb523589b2135c6a352338aea39a2918c22b0c49163e2c783d09027204c1684861a60e2182917c74b0f0e15cc3ad4abb8e8a175c26d8abb0f0548b691685ad0b5e36f2916cdf10b723712883c4d909b637b2443c887220d48ae31586a29bcf14fc6f34fad8e6a3eb2914c53521f147662d791d89e5b1d4439986338c663cb2913c635005d3cbe3a88f2ea4471a045de47e3873a1f8a910d2c30971487e3c887b4a43b1a1459f42918cd61a145e04277852209da6e8c7371ba1161e2c085870bb5486e1c69138a2fb15e48be48bb8f0a1d3c45d521982224aca90ac5610ec1484e9789307149902c62e880b0a39b17448e652118c521a8a618c6d718611a4e1e786290d25483e44386a09ba337441e5513590e20f42616d135185948365fc825916dd482e450843aa413044429a84faa40f17a42995205825a0da2901c4e9222147fe08883689d7b0c9c1d98ebca2b72264473915aa3f30c9c1918b6ea3ef0e5494851f589d21cca8f9c38d2305163e440858ea2eb04dc1348368984b351c1d98c249e271004258854322ea3c4a8adc7450baa456a844c5790ed12cb62ea90888d230cac596458b8b161a428f8c3930ec147be20d8648a3db16e46e5465988e219628f4c62d0c9142a639f90a8a337122437c51258d823ba26dcc6c10c9936c68cd8db0984336e435f86b1184136e66dc86b3181d1fbe0ed87ef03bd3be60a98ef89b9313648834db3803e00b42104db19b6616d42d58db09b6736cc2d78dee92cb18b44b24c2b98561ac43598c149857372435f8c2a9fa73f4c33b867916f93f4e6c0868f1749328e651854318e5384e0ae91249a4734f42a48d229af3320c2a38c6a8a8315047e98d7923d115062a091ed1c2515066f28dfb0a8235f28f6c53b0a8e362a709cd9b0a72384a8f4cded0a7a361a8f0c62b0d921a8a4c6c7351319229603d88a4a3bf089c0f080d70309477608c91bd042947661e88881220d070e2da81c2a3ab0fb41984c1b98361ac435986ad1839474e02d9202986f30dc35886b3183d30de61b86bf1bbd47462ea853f0f5a3b9a8e7c5c9025e15bc28951cd8baa351a723c579227137762388c35906a0f5260dcc1b1bba1afc61a4c1b8d6e1ae460d47a18a321e844424d9f9c8e19f43448d9e9c8f391c3418daaa393013404951c5861a1c1a8e1d1c30b5e16ac6e651c39c4a16d46e251b99936) (q (ReplayFast.packedGroup 6 0x46c413082691823104c48f8bf7a52e2f7e09083648ac3303c3b7856117be33cc5fb4c0f8ac20e545ef8bf787822fda3b7cb2b183219e433d8675183e301460e876387321e143b14561a636307c1c6874f263e307444a8b2b0ac219d460c45618ea62cac2b08c110ede307498f8c1f0d0a1a3c60b8c0523621b041fe8417181e4b642d485b30b5a3054609878b1a354c7e1c6848e8edf1d4c1a9894d0d161a043468c1f182e30141c682610eba1dd43b78e5912ca460c081891e8ac31d4c595931b183e0e343b0875d0ac21e14602868d18394c6e59586790d16306498d8c1ca63b0d4c97e531b87161d4c1a9894d0d0a1a3c60b8c0523624494209911102960e0298bc1350ade143a989c72d1d320bfa987c7650b862ae2986c7310e4a14ca984c12d23bd4c162ed819d23b6223a981c38923054c061d88470a5ff0e2444a43df867a1e341ef52fd8716333297dc89911ce17e437787828d271cdc34952d98a764b6465552f98b1240b297bc6b717314bd635686b117354bce72486bb1bbd4bbe0fc81aa837701640dd4501806a03c40db80cb033a140403152ed83ea145c74052eb80fa0c4405f52e988a622d2973c0f103ca067243bc447091621da972c5f303d63e823e7c0350f9d4b5627b84089e6317047984dc7832a4b52097c5c9025e371a970c56f12694b7e0658213249e018a96ec4171dc14b5e2b792d693bf277c03252db8d861e3419e8706a5b323244358ec8a5af105c38f52d38d824b3e20b8e58a597094c15c52c98cc64a02780c03b1e014afe3a692bea4231abc9084e758f1e39d2779c0c71de5235e06288d6952b16d454a4ef18b7e3bc2797c6c51e5d1c7e2e0871ea1fb1d3c87e479f80b61e7a963c78f1135186606e86188f2f01cc3cb52c583ce3a02960c4430072018a66fc07319bd1af6024917a86771cdc35e433586760cd405f52bf8aba1d6a959c05508414ab60ad835706c94a961878adaa2a315ac8a85169a2d21c12948d2911ca61adc6ef52918d5a1ac46f0528585e60bc419a82b8a4ff02f4371527ba5164a928afc15322be1cc4733410f8e461c94087526181ae025a92dc62f082a1912928c0c7000d481e93f864ca3eb16b48ce51b783b224340c14c898e5e1c841c04501a3b61eaa12ac4d909f904162808c88816302c4082826504a945962da8fac9e5f18c412f8646866f0d6c8c442558d820bc412a83368fab1d548fa433785e20bcc19b82b8834b17543ea412784d23cba082c1a50d82041429a812723623ba402b916504c204e428688a521e945960938105236e45942a051b78d8218b46aa8a7d002d45963608ee92362420e02b8431084141261a98980824f049c082853524d21b0482490831a463dac1e08c88a093041429a86c12092420e6aa872b22c941269598104a08719e46944ef18bba100a082c6c1020a355473cc76502ff455400b4105820a049e36081a5027222940bf82970162049c0f0417f8a221cb473c4127883a4a141308f2f02fe049a73cc2970a22192c272c4e522210a5e20a84e30a21069e35f86b31a71068e3a89048820b420c14b81a524d202c436086450c9a397c39787210c5e18c41348331020a069c17f807b005d041673c8dcd186e494477883b3024a077c0d18105240e410a841c6c1210609a44085083a4f64ab26e6cbf5077a300a631cc631bf616d46de4c638b6616e46e64971a13625c48414297825a02c40d2829718c6498445281df03c246dc0159159236210d28dbc1f9236e173478886c70fa61c22631c6c118c6191a8dbd189222213b492950af80fe496a778c12d24f139e60968ef125210c2e3b2928b1cf10ad62d985b51a5d0a5e0d2926901621b0493080170e024aec14b91b11dd245641f59110852f4a9c3cd92bf1cbe005c15a8435005618bc8c492530bd646dc14b83c1077a0c2a14bd0af078a0a5a95fc12d03bd4aee05980bb06854ab6323864d0e5e45d421052618d8249820d3c125034e077a930c3310c5e29f2185cb370cf2312a15ac30b056939e62738e78a47f48fc21941a5a4c2171c3bb86c1255a0694073870ea55b171c93092690eee1b04956916b22cd49863609261257e09a42e385c90eee4aec40891b0a57f49842e387770d823ba495d52bd816a133295dc1a514ee1c1a95cc0570c894ace7e985450a8e4ac66ca8679170549862e1926901621e6c9589291025a0d5c93052b1a4d21e6c95885c30b92171c956877701621b041b081d9231245648d892a70e091e6e05e879aa56302c493492b3068602d495852b3816202f4958c12d0b8607644ff8368a55b03a426652a794ee216a93ac6c10c8d207601f881ca4e7091c15b5269845249a2935c2a5059d49a63c6928ca4b70fb40175247872a49aa901cba104e237d28e6c141001a1e4a740c0ef028135e619e82f2816302c43c68d790d82172409c877b0e5645d41b48265012e1f7406d870e9af302c46bc822904ca013c3c6809701b60f7a6bcc0b11af2075c7394d798d821e343bd87270c963a0400b4d178d3a0aaa2a4cd17002d0fe61fc847e8a0335e42a48500a38746dc9529202a34f02d42f65043a45a4a8c1de8bfb24e639ea814d04307a640a2857ccc50cee32da0d1c1a303b607ec08740b1a15e013c8d380b123621f7404b80db14ee1c22857c0b10d82192c631c72f24090a5e6318c5518ba) (ReplayFast.packedGroup 6 0x17142b38e6e926724cc50685ab141524ce2d785b5148d2446004891b0d0a19e44ab912512b523060048a110d0a249a44bc5671e8d1a8e4888ed88b1b27743428922874300244ee867d13d50e1600489a90cfa26da1a7c0091d9a3b540dfc1bf12661a2c53841bf9d620026004834f14ce02e403f807900f60e844148a5d0b5628742c685c912322a243588473070a29142f385cf21e23d7c7ee90550db206fc23a43858d460d3c544838508a60e8426f9316870b0e84351856f069e16342e489190eee1de450e800914ce20a452e85ab00fe01e403d86b108e6225c46083fd082e29d439b862912da1a843638705151a12d41c29051037e3f624b6c6b100f201f445588af0f3a1a6431f849b04ae02241788962918320a452e8a67017201fc03c8e5d148a179c2e790df21ca12447ee4897826a0e82351c34f074216342e48919143a20a452e800914ce02cc03f8079004e01ec5028433099a12c42ac8a8908e641448718fd9088a06f486d8509200916361a78a1d074220a452e800914ce01fc03c802700f616343518a05086612c42ac91711cb62464544847320a2438c7ec845103723e5c0b890728d4700241a783a11052297453385d1069e0e84004858d143a2304533882914ba16ac05c807900f617a43518a8d270e12d47f190591eca45cc10381b9112e2462351c82914ba009c3518a75082e46c4662843a918320a403c8023026a26ec93c83b112311a8e35d873708e20f44473888115123a848cf8a45085e2a022c6c0b3099a114c22c81350a250e8e23986b1241e16321d0c34f0012299c03f807b07460e842e685d526d90e861a78a8900120e8c7498a1d0d62170c48c8a67146e16cc39c807f00f60e8426a84d7055e29142908bfb085e2a048cf88e708e24d741da896326f627ba1d0ca67146e16cc39c80b9143a1ac44b685eb0a422fec2178a810e8618ac36b919f11ce46cc46084710d460e844dd4bfb943a28dc53380b3004e006c5028421099a49224b6c5b30e7201fc03d82af12da139c48c8a45137614dc3a283b1226a14621d1ca8914ce28dc39c80b900fe01ec52e85e90ba2136450e847320aa26ec03f807d221e11cc1d190aa869f009c1a7843508762cae1cc894c869f009c3a58729086615941a747298af21d2c1a7c3990ec100260138009165610cc917843a80130d3c004938912c6287403e8a8900f201ec7598919011226ec1528fa7032a297450e8eb312320224394878b00fe01e4013807d00f620a42df8ef1062e28dc2198a450b9a130c3a289bb054a3f147e1848722c614d495a47298b7216bc9b74009869e2874544878b1d9a1b0c0048729124b1d942df877a8e5327bc52e85af08e639fc4dd4009869e1b0c50e892515121e2c0598027003601ec38284c3086624fc502806d1de21a1c52e8a7508e646c4004872908410d3e4928fc912c62a249c48eb3123226ec1d8878f151a4e1c73c834f127e1dec34685c50b7e281451b8a1d14ba10bc39c8bfb032a47621a7ca8d0d8a0d3c53a4fc9a71226ec5448eb312322a3405d807900fa01ec15286cb0dc640f47e481b90466419273fc3ad0d8e3b5453a87371cfd4e264f783bd137524960138a81086a24fc492866f0f16130c53a86c122d14e1e3568a88a70b01e403e871a9caf0ef472b53838c2a1c3a9c0c3bd124141f614a829d053641f29bfc2a5137537761088ddca6fb26941528a52a6f73b348448925924a2a327f9c5b71fe54de62df82fea6df4dbc51b537784d64bfa793c0bb01663c9a9bac3bd13b94dce0dc8214884b141c21240078372001a9b8c95f150a0a944db536f905229729b6ca4526d7139c15753698e4a0d8a9b3c6c315714d9635885bd08e13fee362841d1ff54d8e178936181b602529afc6ad13194d761db85b708e14d6e7668018a6b303bc0fa8140a6af0374267422f845e187a9aad1a31df54d4e0f98e80a583033c9605351a54a1c129a7c4c70e1d303e6078f510e0d4d3629082a8a697499c01750db88e611fc86d409b809a026a9a4c35506c549b6362926ca68f1b14323527ba4f600ba938d2710d8a343a9a2c5f5042d3b8e3b28ee2a683174477351dd81de079c8ee5261808a498299fc04f0fb94cf62a483ed002d458e76484d722c53a8626d8ea09ea717242884cc589be3d4a46cc07d06262362630ccc5078a318276ec03907ca122c76e933b818601927fbc61b01ce187a7cec7390b7611c2722c433004201b2721cf9d1fe206e47fb4bcd978e39145e68bd90cd22f4a5e3ce4326762f2c3388bc6a67719ac33e8bd09c8719e4342868b1c85391699d8e4b0cea391299dc66f0d02394299cc6871c95208614e806886f700dc0314287842e15fc410424f850e0a0c1bd824ea66f00cc045533581e60502999c685154d4cbe079819ca65b094c159532b8b36448a994c79502394c9e0f392dea64b15ac30f531f88a63caa98dc03300c54c4e3d187c4a57f01d40398fa6a42b16843df4dfd8d8a191240cc7870c490c460698818849b093418882809a370384186834a983f38d46fe85451c8930761f9843a983308ec60bc3530712014c1b24c15a6260bfc8ea864898271b0c1764c0f862a0a1a40fc0cd103e01925efc49f09752cae3c392be929b1d3490a476fa52e2f7c0174561929a2cac3b78c0f0ac2307c342868b0d1e305c60e8c05224a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f46bf43a1878230f21a7c29905360a3c7c2419b85263df20cbc3bd16a503ee1de8c4a817303cc3dc87b50f7647ec018857f06f24c2c0cd4085809601b2012c5bb0b7a36da004c3a1032e26b429180fb004a0eec15d819713220ecc05980bb0686002436080850afa46c476289210d1e0d3c4ca8fb9090a105c05c8e56832f02cc05d83bb0a460aec1a1800901f600941d086c1010a15f41d783bd13ce278449186b323621a3c1fe834f138216340cb8485082e136473d80b9871602e2291c0251c8600942918ed51289148e01285230d461ac476a85608a4700941dd86930a461a8e76a895c8d270eb476a89488a47021407d80090d1e0d3c39a83d111020eec1d080250a46065434984d9077a271447f84731d2224dc4ec45238a461a4e1de858d93c2270496989c88a4737241de89c4877703ec04280090e6a3b3400c8bfb1ed604d449583bb12ba23cc4a2894f0ac2065426c86b123b10eee07d8ecd004a00647b58bfb026a281449583a1010a002439a85230d660eec4d688f9236226641fe847315f5148e07d8ecd004a00647b58bfb026a28144958111074202140048735145e29e426c91b10d4611d41fe90a287770a9407d8ecd00323dac1c7808500fe01f403d909f206211cc0ca89008743002433c80fb07423b341dd891b1272021449384730d6218ac1a78735150224821ddc91b075e24821d0c0090cf2009449183a10766390a1d0c0090cf224e4042892708e61ac41a78735229d02e629a80b90bd2457c50f41bf88a619120cbce8d132100960df8009032e1a140128922870b171c1159232869f15f42918ecb140d06fe0cb80090d0a4e020cbc9a926ea009600d8025069d03ee00481bf010a3b540cb890f122a04b47b580fb12bd065e04280091daa3ad41d085af0e6a065c1e885d9070a1a2c05d80b312420d1c004868b07760a9448d43bb810a11cc03f807d22161bc484e419780121a2c76a892b025a03ec49183ad032d0e864dd8008870b0024542868b12710216042882913ba0214414892d010a20a400486850d1e19e452589f925a6293a042c07900fa02141c28ed50d86163417888c104ae148c51583a114ae0eb44d288f90b860eea291c5a9140a0eee09688a48743002439a83cb0f3a0ef44ce89b31e9226a21c2c0b301760e1400486a3077624ac1a183a08933096c16843bb8e6a04b47b58e91144e25e449989531d522b3c4e943a1870a1a8c00483a10932148c1dd83bd11f1148e1de8944893301ec4e989c9138a3bc44bf89cc877702141d08a050d46002439a807f00f611c41e7847511ce096c32a8697077616fc18b82ff0b9a1cc434980890a463b9c1de86c71d461264384452380f201f47df83d30a451a4e1de89988a470b4c90c81c88777282c04483ba88df0e2c72a43bb934a28140048735079e096c03c807d26fa0ee4169897904ae11ba1d0c385017202cc03c807d046e0e843bb8e931416254c483937d148e274c04482111f610e863518085140a002439a83cb11960e84483890512061d9487c88f111e90e861d08257010a0e1403c807d12220eec4ec8a61134e0a941dc897d08df0e2c4b843bb810a0e1450286a300120e8412b891100f201f41dd8211138a2a340448fbf0532248a1ddc9090956215c38787090ef21b1c2378a5326fa1a4c52543a1810a28141c286a300121cd42388899074225744a78561129223cc4aa85451ba208442ff89570956215a1d0c085140a0e1435180090e6a0f3c12d83bb0a460e8448484ab10ae1c3c3bc846f144a282c5258dd114a511be39a807f00f60c5c74585cd143e11ba484c73508e2226403f807b0bfa28ec2e68a1f26d63aa2291c0850d46281400487350796232c483890521f223d4004890512150eee5068a61134e242404490c4874308444e28a8d226d0e1604283950f1a0f6c0898f6b1256281497f825717f60444351800906320e841dd8385129e4c744f7895087773dac4ce931d13de26821d0cf6b145e4c744f78a3e870b002439a926a810b002405d80b3070a3b541d08349125205844af868b12722484491891b00fe01e4037807d00f60c9c29182a5213a40bc8098fbf08da07b4079808507760ee43cf495f93d626dc1dc8986925302cc05d8ed5069201e403e838b1ed624a450c891526e2257c0448fc092530e2c004807d0d16248c49c8e43064e2484152909a87430e1476a8c1b0012044c5fd8f6b02224c741d0892b13de28cc345892893df1cd426b853b19a216ec4f7492b94ae23e41d788f287430024520868b12550e1600d8025070a0d3e089834f26ed0e161c283bd074125fe39f897e94571aec3588a6c944f01e403d8a2a943f287c29d85451471287e50f853f144d2416414890300f614ec2a289051de22422731c4d70a7613ea0cbc1970011390e76a891a921f257c9b88a711431242e41489030eca23c6478835300121a1433c890b121e1b0476a89651cb213541fe86a31cf52fee9818112951b26445468ed513ce0a944a44a8d9322163454682a513cd16360048ecd0b192a3600489570d0a246a540c2a51cc529c603f807900fa01ec0448fc31f4e11cc0ca89b294af0ed41db83b113220d3c4a24a119cda390a503ced7120e16bc4804a05940a16ec5034a05920627be2dc890093bb002452b868b125926ee50c868b124d25b620b8cc492b7) (ReplayFast.packedGroup 6 0x47614690c880c3400415d843d19763e4401a8061023a046c0da80ef01e24064466904680c30aec21e8cbb1f2200d43ca80f90f721ebc030906b1dae3f44061808b036a06f497790469daf0aec21e8cbb1f220b8c85a829d1e39018607c87af0f2a1ee415d843d19763e4401a80cb11ae01847e882e3053a42d265dd18f14023f4483588d7038200ec99487b898ef1de43ba923084cf1b141338f2f123d2c4e2e88c769403037c04145e195ce19e454b41598bc20562133c2670c89059e0b3861e84cf3134133864c9037030c40d45ff8a8a32ea2a1c5b50b7a2c4a27fcf9d11321ce420084b10a8613fc2ff81c114010c06182830121153a86392872b0e624b2a165c2cb05fd34962ac856f0865333e69283bd199d1e8626d87a11d4104ce0918133005d395e0f28e568a0307942804acf80722b3a766c1e7028d3b163a291949d4316bc7504821819a208275ec1ef24a11f4e22c87d288f7121c23d44198ade106249bc0e9126d36de3c78db6845f1e3c1174a6d8f1a29b251dc39314753ad616e91788d271804349477d80fe1df237fc0e90dfd3ace061931a98270cf46094eb180664cea754c1b725cd39962aa8e649af31b0c6bc4bf18b822fc2529c1cb14a53a8e03892be9d2307fc8d54e8d81ba236a21bc73921510d6e1ad84369ba31aec6e84e8b8d723af263bc5b31e2518d62da8c7686b30d6431a4d938d0644326c4cd890baa364a744c0d911b539fe22984cc9cdb036478c49eb8b3627aa72dc05322f5395e06293729cab07b499a4e4f894a121c2fa8a4d10c21a6a721c2c1266d387602d81f32525384e1898abc98d71e246354cc387d6478a4ecc13513b1229666183aa8aaf084445244238aae108a6e4c74d0aae1d6a451c6c311450d063c683410d824d3a20cc1330832143a668c73919a1163e2d881950b1d32761fe8e58845f171c1174715993a1c526dbc5c522a127863c689e09ac730c436586d1064e358a618cc3123c935fe6bf8e510dae394a6bfc6cb0da2393a693c38b0ede04c48c142d5876e02242de910905a9345e35f935c998f4d443874cc380ea497a3e9c6170fa5109602a8424993b186c709861e99170e3444a4c6b872e221e1b187250ebd142e23988870d41108e26f8e5b0a1601541f5842298c30d4c8e14c5f825a063262ec03f081248540464c598dae48aa4d2c9a50ccd312e10185ea95b3118c20f4aad83ce085237dc6fd0df61dea481c90302ae2b62555cc4b155a0eb45554c4b87660ebc5634c3d876e0ec45fa44ff8e7213fa165c1ab036208041654991894e264260bc8a108652f8e06c809897bf1b2c9084b4589ee047257dc29b0c7a019c76d840c95c712942f985da959f111c564d2e5249e2512546c311237a201a53dc0f10f9d1f262528a7a835f08fc0d787c8950b040c8774a8186a629e6824922694db1b0c7714a69989a37f2530c2652505295e07f81ac94a703fc0fc81ac949f13bc276911094974a5c2a48732948f328c62c4a419b8a1afc614486f8d8621ba51fc3b1131916362c68f890536420251dc5790e9e1d8251cc78d0d862b22519d29706d128be75b8648945718b48f74a27982e4bfa1b3c353071604c41b34a258716225250cc3531df128361a992ff07120f6c1ee8d4906fd282e1da83ad1595281e2dd8ae2940b1dd41ed49f98de2430a4f7c753070127ae10085e693cf1c8c398838093c30cf41ed49dd8d86133a4ecc5591cb5274e1ab81251ce127361db86bf15f527261db86bf011216f489849c58d5a47824e0c4170a1e1cb477049bb8d8a192a4dbc7210e4633da4d9c795023113e627c83c1078a1c948fb8cc0935b1a145d544f98ea61d2c39084f9136632744d684171dc232843458b4493671d4c4d944f98ea61d446458721190614ec65588c910d613e463c49b38d0a2d124d6cc6b01621a2465044f989ae14ec39a85b909f20ff42038c9d0c8a1aac36290a917c60ebc62347ef803a04943f7413b84c604ec1b449a98e72490a4d2c72f0e420dfa4d0c4a103ee1e4a4cec77703c11bfe18786ff069126667b187dc90ff034c43f4995861a4a74981834293230f945344987816e0a024bec60b0bd525e61528b5292e30d741f848038072110c401495f849a4a74178495da5fe3d423bec30f0ef9255e0f58cc692ab4c4c3d84953861e0dd223fc59b08fd2546085810d129f197433287329293466448849458196018a49cc3031a2d24de37f84d292674704034492d8ef21c3a0ddc44f019e12840dd492b8dd244aa494c5c50a21249e072820c88f7127c1f2847a902b07cc02d8373102a485c9209255002609ea40ac00d001e2052491c86310be47ec8e6492183d20bec3c9491b87e6445a1f8c3f11355245637b88f29223035437b84be850f115c0424205840a0f4c0f48286921f243c62f83c51985243e1e083bd189103ee63083c101f5242e292851f0e6524266f28907920e0ef429183c11a4d241e9378545120b31741e28cc082a305440c4415982b2240e3aa85329007033c40188f29203008421a48ff81de1e7a47cc057084d23d60618e8891e7121c5ef48f19c3a1a145d748c1a58612ea452c3b50b6e3c1a14ac3b51fe50a3e4528295051e3e02452d07f05363e1a351c2230c391a4e06e84cc8b1b0a3c14a8f828a470ef41a7c3c1188d066e1a7907d03360d3c83e8f7e8777)) (q (ReplayFast.packedGroup 6 0x3d2c4c3c15f1cd5257e27b8041081925661e9901492a306d47cf44ef8eca13ba499d0f5262d13be39984ed89de13b401749158a8a2e9a461c42d0a92224e2168951005d052683b8149200d213e33c8b76909314ec2a28baa8ff30e541ec47e39a960f0464747c38c464de42f645ffa5122ce2126d13914763d2a0a4c20703de407482b80ef036e17fc7f087c321820f4c06882130fee1fd48fd91db029221241b6824d215917fe0db80c5007617fc05c808b07a60aec4ca90c08fc32f6459a832716f11f366af92371ad91f0e17189948bff06dc07880c5007646fa2f1c3d316da35343458d4a8bbb34540af89ee82cf16fc3c384e7022a1d342ee81670a65150e31281fd0c35100e2819140874716bc31586c907450e9e2da8a9e846308c4075439d9bd6390471085371c0d0c4e499814083df07cc0f781e920150bde8428e3c8563150c57b85b71b9509de06a8441122908fe03e8f5a835f145c72a41a9930e01b20d0c047269504be0d485e30805047e2de85b915c1047608f81d8818f139c2994093a24e16ec2dc8af880c3439c37890c080bb400408e812f119a411c078807323060dac1b2816104920d5c03090b5256e4b8c94e8fd12142424c01d81bd047e0174063809303423e440d783e3005e015c86481df02b6149c3e790ce83bf02f405a81fb11261e6a0d7c0f100e61f8a0d0d001025e0474466904700e603c48c1836b06ca058403090b5256e3f440de929d21264b8c850823f00ba031c1ab82490e4a1cc47a6804905421af40b688b707c6433c48f839d2191024e0628092818f00ec15d8263252e0f8c1d387b90116235c049c0c31f220594835406186d6400408e812f119a411c07882fb03de01840498fd1007606f40638ebd21420ac455e90930626017486981170f9a00c446f819d219615f48aa406186d60474097900100c2233482381ef063203c40d08f9102ca41ac1ec81b701a20f4c56391bf075200ec85082dd1fa106860788035019a1f0c031906b0f5646ec08b81bd1fa20364897412f823a04bc0d080d9225e0daa0d0c36b20023f4401d812f203203bc08e81a105760d941ab92ef208e06f40d790b5018e1f820d7c12f023a06841b2835725de411c8c182bb20320b9416b895f214206bc84941a1a0023f4401d812f203203bc08e81a1216a03944ca909311861f5c8dd81df022d06868008fd1007640640d082b1157a424c05e837304ee411c0de80ef101e0de213bc11d118a0d920d0cfd1200204bc08e90a10342077e0de904725de042c1b241a18582031c800803b203203bc3f04093823a013c13b8092825f400480c906b023a460c1b5812f1fa2077c867884f030504be01d81c10341047680081b5230604741b5906b025e406417b8fd10076068606281a085ef04bc17b811d109e061a097c11d025e0ffe75d81d8825f0474835836506ae3d341b582f70e621c948c181610d7a463c0b6812f219e0ffc82381db0eee171c1ee875f24c20b7417190a1216a0ea41e98ccb0bfe33021ffc42b12190bde1b5811d20d6460c0da90011f2200d406581a120321fe44ac818c834307a40778117237e1f341e991eb07fd047608e81a084ef40047a680b701b6036406b90b520d63e4401a89ff036a460c1b287310e4a0bdc13b909293ff0364835900101ae3e4401a80db216a03045a29019119a411c07881b703ca27fa5a2c0d920d6400406b8f91006a036c85a80c1016a079c80080ef06ca231482381b713ff0f4c8df484f88ba463a0efcf350a6a04f4781411da00206d48c1836b06ca059480c80ef023a3f440ef803b0576045c3e6879523d61ee404580c707ff42d494e884e823b05f48678165203203bc02d8357049201240da8079039a00bc82383e324c20b74850811d073b01cc0208f4f0f9a00c41ce8e9d047e424a0d0cf910342400401a836506d6460c0da81610ff207340b48fd1219e27fc75987ab23762d1465d90c8834340047c88035230606d480c80ef07fe045c82387cd23d600c474e81a121253a76126884921410ffe8008035036a03bc08b80f90f5e1e543dc87cd00b20d941b5918300f607347e8807101863acc045808d05763b5c65d90b521924b8c94e83ff21423a7484947f9a3060584800904701e201cc01a805906ca0d5c1b58249036a045c3e687f90182030c0668fd1216a013c171899525c600bc84990a107c63a723fcd001006a06d482380f1022e03e43d7918302c2017c1b2835706d6018c03089ff219e149c0ad8169236e02d43fc4cbb80ae0a324ffc4471976015c86441df86ca0d5c1b58ed903be3b6c8008fd10076092439781b501de3b8c83581e1018a079c2e18ed7237e27fc85a83cd0f353b8e03d8049036a09ac48f82291dc23b5c1a290b483bf3f4480081d903be05943bc8777203206d41148ed7216a459c8b583449db33f441b581b520023b8c76c81d902ca4062771cfd1200206d41b58ed91db740640b28ebb9d763a4276cc2a1216a3b5e07780c70076045c3e6879523d61ee404582c121420ac4427c8c3212501861b5836506ae10f403084f304ca40044278f9102da433c27b8ed6909f0d941b58263230605841ab8061109e400276bc41f2191213e65d90cf006a4a5c1f183570a4e0a344ac83f302b605a486490472196080c835840101e243440db87c9022e03e44274cbb888e) (q (ReplayFast.packedGroup 6 0x47a5fdcae7076e301a5e5c4b514052ce618a8b388e2b173426f85c51d4e154c38a4bab8eca16fc4724b61913e16dc6be431596c20f1418a4b6198da1a1459d4b459b1217442eb8d8a967331cc1e28cda95cb1e3c717411f823e35ba563c395193d293e12b81111ce5213e4278ae10b7616c46bd43a18742314c1d083c5196d094e12982b694230ee45b34a07871627e24ffc6791b3927e609a918293cf136c2cf4995932a16f42db8d70932b2b942da8ade930f02dc89949698b9204e42ff82c31e8e015c73b4959914e10d211ac235017d026606d809891f70ebc4c648c38b7616e456f489f8b7616cc57248538e822632427c5ad140d202e8c0920923e51f562e6858e8f871a143358b868f4308cc6944797826e4a6a391c78b22891c6e26b8cd08dbb099436289748cbb04e45b087311ea517fe09c8b610e6214322eec78d058d167e1d8858e8a931e2c1634505a3823952281c1eb042913c62dd92d887f317147ab439d8b8a186a1aec13502dd0cce1d783b1156d0b8e1ae833322de0d5c39882e3026a39cc1ca839d0a22015c0178297116d0e761ae82f7026a45bc39782e31ce61de4282864504d60084692435d826a0e54739916f0e4a25a417b856f04ca27840d04333826a2fea17bc135072a460c08981351ce645bc398850f00ae0e541ab872512d20b8c17b802f082a068402b89e104d50c565a9868519a90bde20c876f082224ca171c35522dd0b7620b856d0eb61dd43bb88528587172428942818e421c8c2b68cf6849b499c2818e5a8477122416141ef808e01b20d5c6ef0dee431a0d4cd9f1c92440c72941a1834248e46d18da10d1e2f2a0d0c1a11b5e4ce45ec41a19e76368c3408b8c800f09140248007035201b405b8cff167201240038245130e06a20c0c07100ee3eaa0b0c07323a502e62cb83f8800f02e40968f35017205d40d08f4b02c204f4122828313ce048405e812d03560d7c97e828108b630740b887c30bd64a046b4823b03de04d478d824d05ba001c0c090b520ce1bbc17b4007a17641bc0688fd5214a001c82641819afe0f640c086f1109e27fc29d906c85bb09945e6423b8172091422b81a11e9605d40b0813d191204b46b48f1b00921c6a0d0c0490172091409081a1085a00ba0d0c0b900920b7411d817503420d7c05d93850bba464a0d0c161027a2ce405c8175050205c4126929d07b2068216ec0b908ae05d414081711cb246c4132877511f60f8419991b1049a0682140c177017106066b18c3119ca0c846a5416b8a76386a05ccb4502d60e540b580b906660e646f2414986420cac61c41458e6e1ce470040b982d6060405c408f893e122425c92c3011d035603a807100ee3f0a05cc5ff009213c411d831502c209141ce87d5017203bc0798ff08173115c0a48049048a05ac0bd835d085a15244a7865d22aa1f5421792c90576193c0b0843d017206d40ec82e305ba0e2c2f2828120f20bd42509029028a03540699068828b016c3cb889f20c502e609e81ef1e6a167c50886dd028a41ec8048fe520ba02e446b41458dde051236ec59f1422414c86e90751fb602e4459459f8192034c7da414580ee0c24251805b2526485c3c0880b0b3e47ec1de873d07821b740a287a11595197600484ec8bff05ac0bd8049048a14d43ea839d0cba076c2e485fe8fab01ec461465d82d6091422b835d029212ac29a8049085a15244a792c909e208ec79a865d0a2643d43bc877700fa02ec7938f3f05dd197629a839d02d617fe1c5890689e31d5c0b5845706ba05ec72c82650d561dc43bc926103c217fc289839d085e10b44a7865d09e20e2c484465d9d26293a278caed09e204345088aab1f7117fe0c0816a8b331b0c242439d829212ac0b5824508ae0d740bd80490c3a44a4964894f0b3217fc3bc87770b8e39643828f350476346c1ce45ff88ae0524255824502d605ec0248e690c4a076c68d87751cb208ec79a839d9fae0bba199c161027a2ce218ac161027a2ce40a484ab048a4a7414083150e120cca0a4c16b048a115c0bd804903020e2c1ca8399253a0a0498c80bb085e24cc0a4839d2362130c2f58de50cba243c34285fe8cbb328c48485230baa41e21cec16b07160e641ca81a0866717fc3458332834306846f2839d0d1617fa1cec3bd07821a2c59b41a186660ef41e08c4e82930124122845702d60e2c14080bb1266058409e842f062a4c6494e8399072a0604035835d02f61c24332865d118613bc0a485ed0342188c28b839d13f243a22f1c7d524f506860d087d7237625640778f4f217a178c83849599ffa178c7fa41a1a6a639547f7416b848a01241b28353050202ec4f74161848a01240d0815f02d626541b2810706a60a040b0876f017a10c40ad41a1848a2b1c0d08f1b1e964a0451d8bab02e205d480d83d912b2213c80a495992b2403a5d5c1a1168b39ac7a549ff9c064364703484f8de235944278d6c834309140248b39050202ec0d0817b02e20d944f7c42d252d19866438d43077233aa0d0c24508ae2ce494e87f900920a0405d842f126602f4330845d08b6199432e842d252e152427781a10bda061c3118399121227ba330c3150cc227fc8c94ac788b62b1a59cc75313fd1c6e79a8ee10e3608ea563c24525921c2468a929d0cca27fa54fc1330a1d27fe1a9934293df408c3c09020932b) (ReplayFast.packedGroup 6 0x2892288c16f0c5a192420e8009085a35ba20ec16f0ea6002420e8771144a0d4c4508d6e88df2d9c3458d2a883b05bc774862d1a5219120acc4131add052e15e84d2823f05bc004811f0296099c01587d0829705bc360811f083a052c39184850f16130c8b5815914ee0d0a20ec16f0d82367c08f415982de1b0408f8a2726064bfc130812106cd047e0a5816f0d82002423785c524b6056408f8f2f0266298208fc14b0f1605bc360811f0e0a1b1c8b5870f001211bc92d85c51b26459c31086250b9a14d4788434d8bbe18820acc01d083a05646c4411f82961d5c0b780b109561b04237925b0b8a002408f834d07fa19143968631026614421a6c7350c8217842788a03069a2ca2278cb7b0cf235ca13fcda50d66301a0acd25b0012191439687270e4213c208fc4c90d82496c004862d04fe02fc21984df0aa60562012c11f0cee0092573c47126ca1acc2b0446f88de05bc132846f02de1b0441ec64d0c8e481c39780551ce111be0b7846f0c5e3b841fe802d0d8229f40a5878b0eae02c46088da11b96397c39a838b06fa285c8b484ab119a1f543209379183e19e46038d7314062b9a320c7350d1e19dc5978aa314062e5a237c16f107a35ec959864108dd35ee0b7814b182220f46db80091af636e26e5c11f0d1e19dc0128aa29b6f1b043c586311b421c843978386982300248d8912500ae304401583ef07da005c5404c118c5a20f24c3d1210e11052e0b7814b130d0d9e0048db682971b04004838b06ce09a4130814b18223b821b3c38b0c8e0d9c0a54db7923e31343224da3882e473a6d0c2832502471254fc4170ade2a7a0a5c0091912052c6264d9f9cb2104c89280091add09fe3a986df04fe199a6ced2670311352e6558fb911923c346104af599563c444648f0d1bc52ace55986bf15e920f63608ee1107a191a4c3cd4b02de1b044c3925b0869261e1c5898685df44bc177498782de00244c3814b1b3a313413483669b3b05bc6a5898702a648ec7704cd596522a5c4e48b7a999b410c5b349878eae05bc6a58cd50d8233340588c891dc2191c6d9837d0506001c4c3818a999b15ec1a98ccc9b274bfc9818129222133566a5816f1b26335254fd25b001219143968631153d364e1c7878d25424c0a66ac38f25fe098466a837c9b170b8c2bd4c1f96f62e1c5c48c1f17013626004864d0c8e10746264d7da22218bc6304d7b829644426b7c2611a4d33569408d1519a9358e3188132849f0c341274d5d8d1e19dc5e04d4b82de1b048d891251a534c74692925b0865349602b88109a370ecc1da8ab09a1b16e457a4c5388021afc73d4c1f8d6211cc8a74b618ade24d45b0871e8b9f0024361833f0e1d05be2e7816f16bf307c335868516be0ef45b94c1f98a619e46ae83bd1a192e8e2a28ba3183d33fe335868505222fa62a28ba49557357433c8b708fab2aac3ea83b1076e2fa2135c02d004209aa5d1c679174533ae119923291e323c467f89ff16223eb2478c66b0d0a0a444789165172d27fe4ff8bbe82df33ac0b74cff975a19e470a4ceb871e1e344f0838925fe4c0c5c2c3dd183205741be48f18eae19ac47849ff8cf238d23e1cd930f86364c4ff8b8499ab1e3450287068b831d4c2e049a5934a2d4a2e0c35307124bfc60c837e85ff13842e082cb859603fc17f4cbb8b6616e45c94c4f816a17aa1fcc78b07f1173e2e7838b06a61d4c1bf827d085a313a28cc5b30baa1cd41e8887109ae14624d6c9ad173e1a146f38df2973f2e7c29f8ba09963378c77349ad9c1a14ec2a289ac947f263455583b5076e28fc5f44c4f8012349a2e7c3530b9e1d4c1548017182d2dfe1b2816307012b3654986851599279e5bf853b16f926963418b5c8fab0ed455545cf8862002450c827d1a4d167e3c58f43099224b47fb44f19cb614420b7d31d0eae2f342cf867d09e21a143ab81a1176205bc3c786850cfa00241c78575046632c44d28cb7154e2d8c5cd8bbb07621aec2de84db0b9e2e9c29d91a48b9f2d8c6588aa707621cd43ea8db682df1d5c2cf867d0f9a1a145d881a109e21cd40048f6b154e173c5d3816f026a2eec5b185d713cd173e26b867d0d0a3dac55385bb0a760ed48d28b9a836303fc0d844f18eae0684627859f0d0a19f439a8bc3176213c45d3856f026a2d8c49a89e70b9e2eea4f3c56f126a2e6c5dd86bb13cd13c6278859e8c770ef45b144f18a7e1cfc2db86850cfa1cd43ac84f1119218ec9808b62989f167c342867d1ed62a9a2cfc757179a1d5c2cf842f03411c5e35f82d48b3f167c38b838f258d167e2cf8c4e98db0444735459f978e1a2c5d68c6d0d163dac38b87570e6a0684550878f00120e3c1198575172a1adc4d28cb7176e136c2eb859f16b932de2df86250c3e177c88249a584fe26941ec4c318ea60dfa0b7c7650aea13840b7871f06b22d862088132934b1d4c18789a48e2f3dac38b46eb8baa1cd43754ae189da2a02375d2fb0dd611c238bcae11e122a845b08d11076216dc618930302223ee438b853505ee37fa5b0caa10b6e1a2c5b08b5d07623eb498e8bac98e7052c0c446eb8dea1bac8e84c6d8d16314e5b883bd16b9313e6888c31877a357a3e8c3531cd60e2c3e8836296c31a2c3568bc895c338dc3458bbe95432c5c3458aa0918737fc3458ba289d313a4796489f913e2d84570411f9186)))) (q (q (ReplayFast.packedGroup 6 0x13fe08f836b0222398c2178b410d0a32321fcc93509861e2c1fc85c50a863ce444b44f1953616ec530446f823e2f943428b228803047c90e8c8484ff047c652868516950096237862108de1d5c574846f004a09fc20086790a8e33341dc8b52880309fc33c8025167611bc20086830e6a13fa13fc02508de09fc200884f0d06151c2788ccd0772335a278c735080217842788c070f161b041e687a1072a0f844ba831904ae0b5213fc02508de100434187350a8e2cec13f867909fe28445a944ff96521b041ca897504ae25e466a427f88de009495885470e822cec27885e1132a100408f8735180e2fec13f8b871a2e20d457b853505ee333410892cc84ff227c637827f17f636546c087410a8a2632012c46f080200943ab8ae8880300243e182651e5e4d1c6dc872f0c5e39c402a8121005d009633b868f08de009455185bd172d009601286770d1e11bc08f864105c62cbc5cb8b4916e61afc56b40258cee11bc20080251a1a2bfa200c40109fd2df635f86b1185d100633b868f08de1cd47e98b2f15462e5c3208b7d08021afc4e691f51cf611a45dc84d7117e2eba27fc6770d1e11bc7e98d5d165e2a8c5cb8b7d0d7e13fa5becb2f076e2a8a5bdc02b0edd2cee2378b890cf23692320c44b088a190257bc7350eb22b9c4644ae981621f0a177c2ef05d917fe2d9898c8a8f047c59d867918dd11be2a3846f023e0e82272c26121e90a5e2e48139052e17fc272850c91f70bfc49a484f909e30143588c08909f1acc35f8d748d131a2457b85af16191a262de85b11b85151e237868f023e0872237c2e30d0649b45bd846f0a8e36143458b7c8a8f11bc3478b7b0d122e9a237cb7b0a8e213c08f846f11f60f0463848fb8d16047c23783c11675213e2a3811f11f61a2c4278ac716761d045c48b2917062d4c2a285b3075e4d7a427c54711f61a2c574873504ae2dec4278cd495d30e545e8868291f7047c5bd854718e21d046058ba515d22b1c6058ba5219a36642d988fb19b12ba608f8c710e822ba45cf83b7131a285c8664b3396660eb41d98bf2966730041d78cc88a8f1a243478b7b16662d8c1d785470b722e6a2a3cb7b023e1a243478683169a1d045e7854713192f468f4800906c60dac02a828c979f1aac8798ee8978308ac63b928f11a12e965d28dab0d66302a5d2c6ad0d7230225cfc5bb0b722bda1f8d12504c246c402b80090c5a1d4454b933d0e6613ac1f84b27876e0ed45934b81a63e1c125bdc68316db449469291b094ef0ec41d78a8e934b1e3453b83da8d07047c18a868f0d0626941e28b46952f0024218929694ef0f74110833882f305cc0bc83dc861b35a418649e796da19e470148e3809e014c0f0456187660eb4592868b17e5069e0d385610d622ffa438c8710d1619e46b2416f82de19e433892f517a905be0b78e4d0d623762375c5b70dd51ede2da88e31d89146692988cc871f1b14472416f8d5a1adc6eb415982b237e42da8dba82b316cc8f6411f940e047c28c862102b205bc512838b1ed615d4132931d13ce1aac1c78a770d1619e470187b71c3625fc6ec4a778dc2226c53b90d693cf14640b78a2504d2098408f862100120d9c0158d26909f213c344868b165225e45c4484f909e1a3c6d58cd9054a302a427d201166514660b7835300120e2c512826104d214643b8896507ea1dba28cc16f0c5a289413482610716056432285190aea0d9c22b812118e514660b7862d0c8a0ff43a98a2504c20d4c004826909de3dac936931d0a321a24345884f16fa2ca454b8b8113ce1ae41db919c8a3305bc08f931d0c5a19141fe8753144a09841a9800904d213bc7b585190d1e213c6c292d91b1d14660b7862d0c8a0ff43a98a2504c20d4c004826909de3dac936811f16662a9c5dd8b8b174e16ec1db84d90a3243cc73d4a7794ee1b2c6724b6d974a19c45d3489b913619c45d2853b175d226e5d3853b17610e3e3ba838f11352da619888be95372e3c2de8a9a94c316e454c49b796d22dac4bf8b6c8a331a242a38ba682b30e2c8c18a2502b2001c0af837c883b1b1493b4159823e1074310816f0012056429a8a3f082e26dc8c68a6106a614649054a618c921934396915c947f28fc48a867117d22f0248ac915178528fe34586791c7615147014159823e1074310816f00120564499c41707060984134893290e32dec5bb45198aaa39948c681291af90e0e0048649145e18bc6b14347817a02d41a34159883a047c3e88a3f144a056434586791c76380c1c5873d0cf21a2c0b782650c42492c1c183451c364c0c26b85d5022213ec4348871202e0df21c1c26904c20d4c00487550706055c6be877106cd05660b78a25023e1074310800902b21074512931d0e7a3dac1c5816f04ca28fc08f8a6106fa191473586ab0eea05740b183dd068a1f54836851916f719c45b94a7794ee2f5228ccbc3174e14645d84a778ce22f3a530c72f0c5e3be421d4a3f8716107451282451a2a05bc134826506a6047c20e87d10c424bf47b5873d087600ac1b38c1b140a28fa186c283061a0bb23e8c7d10d1619e470185b31c75212600491108fa31f443388bc10b662e923e8cbc30b662e9a312c0b709a1188631087571b522e2c33c8da68c431a3c344867717a1177e1d78b268aa737ac345851190922e7a20ec16f083a144420980091ade) (q (ReplayFast.packedGroup 6 0x21c217bc16b05ee04342a942f7804a15d417b84e482d7047c39e80250aea00240b7816b025a08ac2e3829703b6234409b890d23be151c93680968a8f04342a389e712fe163a0b5c10d0e6a05bc15882d502d611bc4f387590b764a52272c10d0eae0e5464f82d5179904e609c865d1ea609a427246619506373c537438582de26340868025023e10bc1c241378836238c09b8a2e845f39d422f822e8b1f2e6c33c8dd88a772f0c33c8e3a85630434012841707060984134800921ea3b44158811f026615541c2853502de2632099c4170a1e33dc317813282df04340b7926d183513c65cd86851ba5136e5d886851c2d10de26d85d70b1d0b560868025023e131c34a926d1836285c21782d50d1613c44db8437167e0ee45aa4437886e2d041dc8b5685ab047c012810d098e1a542178a1724da1cf416a8c1b131a1f8c29d86608d2b131c2f0ca170bc119ae6ff8685174d154e3ab83c10f99131e012842f098d151600489ee898f043426385530a8a1a2c9368c1b15da18fe39a83cb023e232c77790f916811516012842f0a8918861348a2a8a8b047c08683851bd6131c9368c1b15da2632263caed021a047c2cf868b0cfa2efc5e488c3168e1514263459f95da043420087410bf6167c4c645fb868624542a286851bfd0d0e1a18e368b3f0434784446f88de19c43458aa28a8f386c33c8bb08a8732842a28c8689ff4ccc58b44f98b562bc216acb9f05a9131e3a0935e890b1ab497b446f954e19e458d4369823e0da45a64401823e329c3428b4c87f32eb429f8bbe874f0e9c3428bc30a7e2ec21f8c10d178d0e9e71b853f1c2d05ae44d867902d6380a1c2c73f0e82323a1b4c67919590d0e3428bc285ab36ec2de8b00858f105c6dc421b8012086a086c10d004a002410d810d0bc20a461ca89e08437099c132827f02420da20d3c3510d2904360d3821b004a002413f811f021a47dc07d811f0cf2087213fc72f06aa0d5c11ac91f1dc1086e08681a724d22d7a0d3c025021a069c3c584c3046a215c360872304364a9a11ac5e1021a069c012821b8f16130c675877922d1069e0d3810d004a086c29a823505c60a4413f86210f8509fe1718291026a30b41d38535004a1cd400483cb11e20f043ce84df1cba10641fe841104fe095c9414291955619ac3428b7284ff30b408f873504fe11bc2a185470c7e0b545558321168d08d600486c125ba496c6b189c08437069c012821b25ba105c39693168437086c08683a70e7a3ee41c28679046a2bdc5cc86bf166108d654c86b11549069e3ab8235023e242411a87d515da043408f8fb9034e0f0410e867916fa31f211ac291021a009400482350d820e54163423599fe1d5c5d1823485230094148839506850e165598b7d15ee375a1a1c6c100120b1e4ba826904c22dec1b3429195da30b410d8fb8846b0a444ff421b890a0f1456683b708010436086802507f24b4c2f0410d846a00941c2821b224a00948d88413046a04340048db118d24442113c22718f216e464142278b6a16cc63a421b87f21782086c235021a0e1401241bf86c60dac09b9296823b1e5c1b4410d87f2047c483823507f20094004821b0bc246c489283f107fa106c209933d04c21cf40178c690eb2231c46791010db613fc08f82c7224a00248d8841304c21e5c20d9297005e0ff41f886c10c5a043408e84c70e121b1c1e08af5246a32c208ec6c10c5a002405f86df037d0436163834301b6089c08e899d021a2e0439986c709f20f049a0931086874a741a18d0f0dbe2e04333899d09f2081c2fd85d10baa309227fc11f0e7a214a10dc3f9046a009400480b50bc246c4892841b0826343c130821b005d121623783af09fd0fe69348234862f08a494642c7858e0ecc1d68bda858f30ec1d78bdc846b08d401282c725a60e9c2b383f8858f08d42d4831723622bb43c5933d058d0c5e11a875709e21a1418b43a796221a141a6c3a7172616dc54c4317862e36d42de8afc862f16ec2dc8af2844b08941a64235909e1f5411a884f112e00241f8873d23620ff401292d30d820c5c36386df12f202fc3c5848501ca227c29a859f196e17b244fc11f10a71cd43ac8fb91192069c44f8ca2862f08d44278897023e0fc401291b108260cc41fe92d30d821c8c5c085eb0eee22b418b890710a5225e1f880250d824b4c3cd8485112e1b1c4bcc11f120e047c7dc8f11034e30ac2ea8ca2913f21ac2388ec91841225e360862d037f06fc384484f846a009489291b10836104c1ca884e90a71cd47dc8d4b1956308426c84d7119238245738b04909f0984004876e8f870ecc68d8685151d1e8609a92e08c430edc1da8b270d0a2ff211ac2350bc10fe609a83f88bc3047c10e8685121d08d61ca82e30f1a0f6c3d08025046a17843108acd14ee0ebc3428ab08c4308d42a18c2d10a5150e08f8a910d0a2b0211ac2e3046a0edc1d88401964a1a145f74235985a10040128735001211c4464862109861e8424287090ef21b7c91484c30f1a39a42a182348f431e340048395067208941ee4683872a260a310c4010e82188401246778442062a320c131252d18864c685e1885e26b2200c2e3080113fe08f8b370d0a3122200cc2d004a09fc2378547076e100408f873509fe37444e482a5189113fe1db873508ea1a7c12b839509fd151e08f91b518f5) (ReplayFast.packedGroup 6 0x3e4a274cb8d170e19c45c541a3834613a401744b18bae12c425b8b9a8baf2f0c2598b92862b0c545c6406180c204b41ca85d700c20dac150822907b1175e03089410bae01845638d8a8baf01842cfc3950452317a110c221088211247cc45399b5e35dc25a8d9a80c30b8c030450ba246005a1fcc4cb0a150ce668a83da858b142c59c428987d61dba110d0e1089e3e520d4c39726d2262a030c061072a06a432e83950f1a17ea0d4c06103520e5497f935b134906a60308289072a1e341b287251e524a3411082330af606a2144c39500c21e34144822102ba0f6c6a4837d26b60ce2144c395111201820d4d1830cf905e606291ca829741fc7dd82c5211501860bc839500c22b9415080e103de0daa030c1790352052c29c857b072a19740d482a10106009405b80e31ca61b8c03041a9872a175a0bcc14b07f2150c50b817925fe4a64739872f026200640d4828d0c9105e62a183f9072a05e40a5859f0bfe088433e835f0d12132c332828924761a52332cdab17121a2c6d642898c5a14e41448c170cca197c34a83eb247d1a560128ddf1c0a492471f46898a86052c0d4459f8296150c34480251ca6167c6d6468982960d4c0bc853905121d4c60b467da55a06221fcc17902961da433e81a925320d54392872b072a0fe473e467d82f21da40a58265035110de1d884368cd70e54285417982f2285c2bd43f98d8a4a1402888db26c21c0c05b83f8829700940a545ff8bfe0f6232ec36b008e05c4036863f81c21fe22ffc18b03be21022ebc7890bae17ee5008eac8bc3032c10c45df80aa015c1b545d798d605dc1b5450b8a16113c2208f8e8b7738642eb8e2a88e72e742398bbc8b3f1a343398bd28297285c0a5456f8b7616b4587414b872a150c2a0857b0ade052c6c88d9b0d96175486b90d50b1f49fc2f5414b8ade15ec2a086cb21ae052c87590ce8adf15ec2a08daf1c8238842ea90d5189e134c8678561896237820bcc789072a05e22aec0e709a1154e7248e530d022f5a2a3ccb3078a347229cc5391b1a360c29b8d968a73151c80185391c1d151e6f48df68a871e241ca913b02f3262c392817906c914ee26b876b19a1142e7c88449219113fe2da85af0b7a2c1a27cc5b10b5e2bc2278c07d00f20bc2272d18f1f0d0fc613283f089c7081c31144db8b6a3372263c2651daa39f41b1841308364a5a09cc265082e04e2242c7650b7e3c7a237c0531e65100e94b83628803298c4f1891285e70bc487f82f287f33a8417643f19daa1b14323872f22ea4a7a133ced513a6099a09dc4f915dd04e649d813913761cbc09d434381860d0a112c5bf0449059e2ae816687df030c72141ab81a606aa14bcecb052d0e9e4148b60870b0fbc2014383805631a20c0c0730301051639a814486d301648f3436780b2277a01bc03715f50d5e2de89cc869b016c4914343807e21da0f8c1f126090c16358850a85ff07ac57142f781a2248216ac1eb10fd0ac61828814840b0344102429381b249c20d5c1eb268905ae2dc8dd082733b545344127824e06fa09bc33105fd009609c816b004a04a61ca86dc821b0a4c85b402582d604e4094810d004a06ac1ab81368357009409c816b02521a2c1ab8a7715260edc592416b827204a4086802503561b14004926d04ca21c432683b5083605ac23741ab82520434599868b0ac2177c5a84061835601820acc6250dc504e60868757179a009408f813902b20ac40b7813902b21a14094810d0eae1f341d68b6285631a14094810d09fe0ec45b14159827204340948025023e34441d683b11abe05bc58b41398d1619f4094810d004a047c09c816f16e20eb45ae41398d1619f455083b116b904de09b8ad1075e2ad209bc3b1076e2fca094c11f02b219c434581291692047c0948025026e05643458485085e2cfc59e897f168104de09b82b1004904de09481590d1619f408f8b46825304a409b874102b21a2c33e810d1e120b5409c898c85ab04a416a813702b21a2c33e83f885ab04340128757085e2f3209ccbbf0b6a2e5209bc5e102530b540128137259e1de44b6841723d20564345848502520024310813904c243d40998535069a1a2c31f42d582b21a2c09482d519762e842da8b8e85ab009409b81590d16121409487410e6a11c44648759085e144209bc025026e0ac654f856f026a1de4737413782b21a2c086848502521d041b34129804a04dc004841712b63b441c1812909c6444209bc10d004a047c16a8357026e13920b5cf2f13a6247c53441378b8e08ac09681db11a204dc2ba842f24da025c486930882b304340ac8401023e04340b58159004a0da41588da30a86328463f85b507090ac60b582b1098d05660ac82f702d6043478483430e820e9c8b884db22ca13c21d3c3430bf617fc335416f825a0e548fb82291ce615142178049009e46da0acc2f70e8205ac0868025001205bc1d383f102b20e142178dea87e305ac0868366874f15bc14b43678fa228fc4c64357825a0e548fb82291ce60d541ab826906ce1dd41ee42f78e8205ac08680250e6a0bdc1f8859f0f421a24784847111921d6421783a687e30fc417bc16b0562131c39a816f021a11bc0b5853b0b6e11c44648741147e1d620b5c2f7021a100417b810d004a0da4217816a85ef043417b8a17004a10bc27242d5942e0b5408684e58782))) (q (ReplayFast.packedGroup 6 0x7241e28cae83933dac97f81c904ca2f340e482f1871227820e4d2ff04ae4c0c0888bd3071215c46ed8d19163a0ec4619809b01123a6c32e8e510f1a022435f84770e2e1c2c18c9185039108861cd8e4682f71e2c110817b05e246041b2c05d07410bc6012817b04420174420417b82f618741b285d7061e338c23383eb0c3a1e2c30d85c71d123d0c3bc839d0d46086c78b88f905e1175e3c5892d0c350d963c5861b0ef21c3c0bd878b073a3d0c39a846710b60fac2ef86dd084d05ee012861d02e222840bd918306ca08cc392917d1bc908863c5839d0c3a10f42eb8221114328040b8817b06d5175e21e85d7224a447c6dc45d7887a1e2c1ce861d140209a42eb4221887a107c110489fa49a3aca3d6c5d50f5a3b1244dc3e509161f2490f808c90ab01d442a48978dde12ea449c7f523b61fdc8fd80f31caa067428a88538afa17920f8c58903e10cce09a8853066522263c390fa90ff0e648a94877873227e20a9c56502a521c63a685650ec1218602e8d2b077a3362277c74b1e510e161a987530c5a22ec1c68345112a3cf43ae826104d225943ba84ef0c8a0e148f9485780ba333a429c73122ed213e61383211775210669683bd19b520563608e991dc21b8c8914809819601a23fec4571cb11fe65eb8bd308e6451a363c6bb080e3d2412b8a3925b6304c6bc84ab0d8e0a7c04092111a0e12723f8cefd17c63a5a3a1c4d70e86175429b8ec5204e23a23f1c73923151f8612c8b4e8a5b08ac46844f58a5a14a4125448d8faa2184526419780ba065c5b3440f891a13d420747d5893e121c34d47d18072018c96080cb20c102f605e80b506950b9617283448f9b02d446247c3816e13321a4c3491511192e8c1805304c2192c630479d96f20ef45b24755a4c62e345ce8ba917662cd426b8c528e3f0c8438b425f84be1e74768456d8ada45fa325c62f0eaa4a2c38f802e84bf1b14318825f0c951e763968ffb21e91e5e3cd85ec8e8f18ac62146b58b9a20222b0c9e1183113fe950837c866b2aa41d88b6485d71cdc35a87470da2175432c42dd866a39042b08dae827713fc09d82dd05d51dae3b28ae086b31d941ac4759817a1b9a3a0c5b91a79190694c86411ce516ae3c887fc89c30f145b144c58632131215cc2b905e50e9e20384fc86b313841ac83a689f30964169413b89fe04ea16ec5ab09f108963c7822485030a0416e46eb8e8a1baa0e1c6b703851cfe03d889282df3dac0b74599a4fa4cb214bc29712d105860f68160806f112401b44c5872a2b92098c05d1ce64a640988544867b0cf42cc4231898a01ac118471f82ae0e02047c0c9011d0ae602682b8826f23ec49a871f07da04da39ecc890c8d054e0a981868e6b08cc8cb472b8b7a126a391c2111a410ae6218884b016e0ae208ec72f0c5e18c408e46e38f162492299c5bf06490a0e6de8089184505260a487e084a3094462680bb05050afe15f90b90a6519de5548b9d01122cd20a4c1491ada052433b4695824204c40174689a44638ca341cba91c021a04703467da23a4bca33bc323180519c61388cfa8cd71adc35a8d348b5f19ac58785af15f119ae2de85b11b89107631089ee86830cf4361805d04ca0d0420e88db0c99199e0128de48ccb0a147a59348846b098411a45118a222f145d98537175108d662682348cbb0c8c38b463f9a8a0ed458145398a722b741d88cca8c6746a427e459f8632446a2b8cb1d0b7a376a2b7c7370fe1155e6118dbd01122c0a29cc3b5075a2b4a292c4b50aad0a5625a82948a4716e467444e98a46241218ac31518060c5427443318b7a02247aa42cb86620b2a258c4b1078a0f0465c44b1987e0ef462a42ef85de12c4725450d948e0f146518cbc89d30ed455b44b18d6a1aec6f04431a6c60bb21fcc56f1be216c458143e1a4de0ef41e08c4086934dfc4b14335a1d614e2199c5710a1a1ddc3af4315876e0ecc56e42ef8d6e1ad46ea42eb8b6e36fa162c0bd016a0d22030ca1f146e299c29b8a4480bb0e5402e8061009201b4500863e80c3197402ec05d072a0184114812d0b3e149c0c1405d942e0e540a7805c83470ccc61e8ad280bb017498e806080bb01848b68665072a068c02e836502260a341fc925680bb01740d1866505c6132c03082eb00a60d7c09082ef1d0a0b14626890b0bae495a177c39500c210d401388a1066a1494298867685d70e541b181130e5e0684146864883470174332839500c21d440d1836b06ca4a743978667061e1b8a0d1c05d0cca0184175862d05de014c1af826104ca3a140d142ef85d60b8c03091e908624aca175c2e31672107c33284cb0cd50b16135843480bb1994265839505d60dac1628f4b2496017427442c5872a0bac1b2836b05c6199403082c504d22a5a162c4cb083e0b12175c665072a068436e80190cca0b8c175839502620bbc7a5924b03420d7c09084cb00c23134274890b0bad0bbe1ca836302261cbc94b81a107d61922175c2e30cca132c1ca8061024204c4175835f062a01f4059801905de09943ba8b3907c205cc2eb43158c663cb40d19113048a492c18a851f0bad0bae098836306aa12c43b7807d00f20bac00c44b18862018202ec4b100b919963c680610cca1d5450646658d060e5419e85ff80322692146c5df051917ee73882650e5e4d1a2ebc8110443088422884450896) (q (ReplayFast.packedGroup 6 0x37c7dd905f0bee14a484784910dba06d40e081b91ff240b415f8a570b5742442be849f0b56293236ec0d71f76039c8498529211e124405c909501be417c2fb83ef018220743dd87bf0afe168c25c80ad062114a6070908d00ca0fbc07390931e4a0fac22b8435086614a445386f70e122182351c15f2021197e52b902c8bbf40b42cbd32b2121147e1f780d701b63e1c846882101ae036482f80db211a1ec43d1851f24961f1228fc0db211a039c24ac6f7212503ae1e982f707b226fa05cc06501ce424c7ac908f01723eec06b80db01b23e1c925908d20be235437b8954817301947ac908f0a420fbc073909301821244075908d01c23e1c28f8495213202e460e9091125623ca24ac4a3112d02e684780e72126124403283ef01823c9445380b92122127c25c85ef189d03ae0328f59211e039c849849101023c9429083ef06321bdc2ef845d1f0e03ac92584950c0e44f440184a32122426460e8597114d177e21c8c1710c2197c384406581ce424c05a80b7212e128403285f520be037c0a180e51f0e3eec84685df092b0fbc07390930182125437b8a5e8bbf019405a80b701ce424c84b85f520be050c7dd85a789120cb22c3c15d2021147e43184f587de227a0c8c7a91d65019684b806503220cb688a90908323039c84984a107de0644431924d05f6423406d80e1065a3eea24ac29d1d6106461f780e72126030425c84891f76036c488908c80cb039c8499097094200047dd80d701b6036484680651f0e417c073909307de0304035c05910c6217c92682d50006018a032c3ef01ce2444849400181ce424c84b84a107de030403880012022016c0fa87930f96217c2d384b909221224847909122aa15f42ed85150a2e237484a400181ce424c84b84a107de030405b80b30002417c06f89271f0e4234019806b12920192035c4f51f0d000603880e72126425c25083ef016e064428a849505aa01640008f8701c242340359091011e12a615d82c9058241fc55e908a80d701647c3806b055112561f780e7212603043d4885f09721244244908f21220aa422b931b1f0d064684b81eb00e2039c84984a107de030424a87930b0e217c2be84b90912064224ac20707de039c02c8f8700d627dc4fd85270c390fbe073909307de112c84a44819ff2110615f909087df039c849844f08823e1c84780e101ae037c46e8f59211a3eec82f85150a4e425c37b85f503d6404402d82fb01ce424c250807101821e942c384890afa06468aa90908207070443392c481d305b480840e781d20374071908d1f763e1c073829d1035039e0c8909901c63e1c073905f01ba3eec074908d020610f422890950d463fe41f7846f8a0e0fac95943ef8892423a081c0e720be07a43d591a301c63e1c073905f01ba3eec074908d016e040c7fc81c11e02235c1f785df20fd040e88a8102857f06d40dc902d01fe3c3a0ccc8f51de60aec16082bf20fd040e3d591a301c63e1c06e8fbb01d24234848810308a6492c847848b11a63b7477982bb058218e483f846f2115040e0c890991e4a06640158101020625620ccd09103321ebc2bf87ab2346038c7c380e720be03747dd80e9211a02d414e84810bde132472b8fa10bc2218481681b5064e06b446988bf263e423a240d0950322426407180e70902425482f818b170614bc2f99096890310e442b865f0ec22e0c29f8b8c8333066484886dd09510666074908d01ba3eec073905f01c63e1c0c8909903d21a8c7fc845902c640443d584810f5247ac01980b31e4a0fcc15484952296145428f88a72496050408080131cb6066483f46dd81ce417c06080e31f0e1ea402c895701d20bec84646a38f56468c0e08f0111ae0fbc83f82bb057f384c84541918322425415f84a9a12e18142908c4e857f039c82f81eb01ba3eec0718f87095203a484682bf211e01643f4924d11a90cb67598f8683230afc84780e9211a0bf40718f8700b203747dd803300e2039c82f80c1088e25143d48191212e12a40f587928323030407480e301ba3eec073905f057e423c7c38033088e25140c887ab2346423405b832d205a06e41f7808b0bbf422c15d8abc865b1ea4074908d01c63e1c02c80dd1f7601c4073905f05ee129c104c70d212106463d887a30f56468c926908d05fa3e1c02c828b20fe3c04779819105923fe424581b503720cb4848902d041203fc3f48f9f0952425a27ac29d21190afe074908d05fa038c7c380dd1f7600cc03880e720be03040598f2508a60fac98f914b0a2a0afc7ac85270a3e425c80884a903d60da44d7828b01da092c4d542bfa63e114c1f5914b01d2423417e80e31f0e03747dd803300e2039c82f8f25057e22d480884f5094e175e8ea909089eb079c28a83eb018202cc1b489af051603b427a89aa857f038c7c380e720be425428a80e9211a0bf402c80dd1f7601c406080b5212e17cc25481eb101a161c0da81b90afa0afc81644db90be1fcc06685f704320cac79b42b58f0a23ba113c5d7056a2bb47b584db044d175e0128c6312822bb22cfc39719e5148e2769287005d136e1dc84da856b0ad43a08d3289b7136c2918ce089b716cc26d45718e961d6a1eac211076a1dfc38583d50b3e429a14ac6b70529072668c81c9077a359a1cec26510790d060bf877a84cf0174133834087371ba45e641c99a32) (ReplayFast.packedGroup 6 0x57c7c340eb9caa294c81640e782ba417a070c5f70be2417c89e909681bf0aa484840d7888605dc7c340c199be404205cc17120bd02de18081ba816b0c3c10640ab81922304046408b8946128484c92a5212d01962488c5c807b122425c40018002147c7dd4001807a425c032905f03d6039c84985f509420fbc0608441097221942bf821501163fe4032905f000202d40da81b90cbd022e0739093007a425c032905f0bea12841f780c10076070406d908f01164884046408b8002039c84984890135019603280b5016e050c0728fbb211a08c404587b9016a02dc0a18fbb01be3e1c00080e7212622cc11d908f0137448c848408b816a02dc0a18fbb01be13d47c3400180ca15f4000808b205a026c7dd81bd1ff206e482f80e501be00f439883250eee14cc798872502ba0d7c0b9828b212a4c343af8510813700f403287310afa022c1928779205a00040da80d920be06dc7fc809b06be0d5415c408b80ca00040da87cc8003039c849803d212e12841f780c101723eec06b905f01be03947c3908d000217c484a80ab02d24044045932f01c240b2045c03300b201c43f287e7249a1eec2c08eb10636022a070c0e5211a037c7c383ef02061f02055c03d03ee425a000c0b91f7600f407080ab000103860739093007a425c25080b91f76035c82f80df01ca423417d819081b71244910881c81af00f484b81eb01ce424c2fa80c1042a00f484b80e721260fbc3fd85a30f8e1e0437482bd213102e60739093007a425c25083ef0182035c06d80d91f0e423482f80590bea0f641e982fb03561fcc07589a10c46275a01ec3ef01ce424c0f9905f03d200f484781011f0e1f4401c87ab234602e440e8248817302e48d382171f7607cc82f80e1205a06dc7fc804d00ca00f4847810107de039c7c387d10f521e4484980b30afa293484883f3252d038601e908f07de039c0f981011f0e1f443d4879101c2019484980b5021606b47cf8178842f00f484783ef01ce07cc0808f870fa21ea43c880e120be019484980b503720c4c8169091021606b4083c57d1499040607081f320be019405a80d71f76040408340e1807a423c0f9905f03d20fbc0739093018206d41be80e101ae42347dd8491103a1eec2bf83d907a6085c69085f708ba42521bec1b5007a423c0f9905f03d20fbc07390931f0e00e443e8249a5be3eec06d83d32119041e01e908f03e6417c0f480e72126030407080d7211a3eec40e87bb0afe161201ec03d1eb2425201ec1071f0e035c7dd806503e6417c05a803d036a04060dc88c5205900f60838f8702020fac01e410181ce424c0f9905f03d217dc0838f8701ae3eec070908d049220ca01ec0d71f760194392873101663c9401e803b20fe3fe408086bc820f07cc02f81071eb2062a189c1c10db9090e280902c820f019405c80b5020e0d4c0ad41f383e6423c05980b715b6423405a81431f76037c7c380e72126090c159c4890bad092603280b704630aec164823084870fbc75987ab2346019405b88f51de60aec118c2c120fe422c12482b283e702cc05b8adb211a02d40a18fbb01be3e1c03287250e620fbc073909301823c9424881f3205a21f447a81bd05760b247fc907f0202014c72d865307c618e476f41f3816a02dc0a18fbb01ce424c24880b315b6423406f8f8707de040c47a41798afa090a081c0650e4a1cc405b82bb058208c205cc06501ce424c28a80b9211e040c7c392c10f521ebc3d991eb0f2215fc2d185210a5e42548088e55205a4d4c0f9810b1ff205e482f826d94a615f42cd8243949a42420bcc5f71f421f540da8f9f2121040e05c908f0a2a01940739093018202d406b80df1f76417c290852f212a40442fb81e702063fe40bc87b90f7647ec2bf8e55155a40b40da88c482f3039c849881d036a06e4121902c817314540739093017202bc056849f21223d64297909520220df40bc83ef01c2037c22b83d9074105e603287250e620fbc0739093018202d405b80b31f0e05e482f814315b63eec846924b00661bdc189881f01e60aec160902d0463166484541799f0e039c84985f702f21ea43d791eb0afe1ef472a8fa101da254481641799f0e0fbc75988091f76036c92540b9816e02cc05c8fbb02f2417c06f8adb211a0bec0c881f30a5e40420c8cf8700b201c41f780c10f2606420bcc20704da3e1c07083d902f2148484a417984da3e1c070908d07a60bec0f480b91f760fbc07390930bee01c40bc89d5046226f2136c1e901723eec038851507de039c84980c100b200cc29090950bee0bdc4a287a90f5e47ac3c9857f077e395c7d08147205a06d4466901081730fbc07390930182035c06d80d91f0e423482f83d303d2148484a826d01720bde2fb8e61128902e6001805903d20bdc26d40658a523e1c0328fbb01b2417c073909301b642341f7924b0dee25544104065888202cc03280b70172417c56d908d0a523e1c1f784a911e9110607385a7212502e62948f87006602e484a806507de039c84985f7128a1eac3d787b3234615fc2d18e57205a120484784410912165a220c3ef01ce424c06080b51df6023425c8ff9093e1102240c5291f0e02e484a803307de25143d985a30f56468c07390930bee019405a8491103a1f5477d84808dbb0afc7fc45298172425403283ef01ce424c06080b501ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf40638f87211e42441f28005087a0d0c75980c309161ea447a8edf0f220aec31c863d20fe014c0ae8f3320be422c0dc82c1132240b4846909903fe254a021c0a300864252051c00508b2031a021d011000a031c29a80430a2a145c84b845b24ca062a021c005018e116c29a9011212200f484780c7087a3e1c01c804300d61ea48f58e55205a22f40c5406b9f0e019c759924b051e4adc7dd4043807a423c01c80c7087a06d41a18fbb03a6073c82f902d0a0a251201ec00508a6031a002d0930086425401e85f720be05740049011018e424c06d908f007a010c84a85f720be028c0029097035601aa051c43d015e028c25184ad095e022c84c908d08ae492c7c388210f561ec48d187a303320cbc0d98fba807b036c84780432126031c01e815d2022050c24f909108ae01fc045908d24961bdc5e187d9037700945e24143800a425c01e8143035714549324143807a01ae002909703fa036c8479093018e000422b8f870012033c05f82f519be22f4816403d81b6423c06384572126417c0698005212e036c8478043018e10f47c3812d02863eec759806903161ecc10185a3057e424424f803c80d3034c75987ab0f5e468c2bf8a7f1cae177a002c043212a424c063843d00d606d4002901102be3e1c067806920be07ac97288230fee4934759837b1f76051e83f810b908e492a034c587000b01ac0da90930942010c84a85f1018e10f40fa8517028e3e1c03491eb0216050482f80051591051e06d908f08ae031a035d0930942010c84a85f1018e01ac82f815d2022042c0bc80698a2e10f4034410b8a2e07d48f5888d035e176c816857d14a501a606784a10be21ea442f887900d212fc345854e80d7010c06d908f018e01ac1038457031501ae0f5909301a6010c84a85f101b6423c063843d0002057c7c3805900d61f1c37488db1f7601c40198eb305ee1ea41e681bb05a901ae0f580d310c62194035924d0afe3acc034837b0bc23eec18e907f256e423206dc043212a424c063843d0216425c2f884a10356417c06d901102be3e1c9608acf0f6606d42d180f70d35036e0f580d3094217c428b80db205a03cc0d782f90fbe06d42d180f70971036e06d80f70972218c1a691fb0792051a06dc1b5039e036c7dd41aba126042c84b84a1008642542f8815d2022145c0d581f5205a294c2be85db02e222447c3924d258106ae085909700864254849815d202206bc8a487af258205e60b88f868217042c82f81710086042c82f815d2022424c7c392c10f5247ac3c8826d205a395428a81788217042c8088203025714bc2f5410ba126010c84a85f701a6031c21e812b01ee042c81680ff04023e7c2d581ac821704ac0859093008642542fb8e5702e73eec0a1c0011095042e849812b01ee031c0858f87008642542fb80d3087a1fdc3fa87fb23f6468c2d184b90982128c24f86e9213242441f986f7211a1df410080bd068e40b415d8e55116614547dd843b256e04c2095c1e72126010c84a81b506221fd48d1881d1f76073c449902c821704f40218207020f017c0c54043a126031c21e85350ac605cc0bb816320be3e1c8088455211e4b043d487b10f221e8c0839097020640b4021908d24961bdc3e24107a5821ecc2d187af0afe034c2fa84a1155a1a6c0da80f6820727ac1009091020e179a021d2c10f56120c3d491eb001200e40f3805901a63c8c792807301e639541bc874902060b543c984a3093e426484888a907e60dc4085839f047200bc029812b20fe03dc021410b87ce0fa41e14103a5821ea48f58379007200041df8301264e06d40dc8fbb05b2472207bc0010922035e4258fba818f031c0a180c702ee3e1c085908f01ae040c22480f68207042c847800110963eec2488103212503de06b805d1ae21c8c56f40d7818e05dc7c380f70216423c0da81a12126035c43e8fba81af035c0da820700023c940e781d7205a06ac03981e510c205dc06980011f0e016401c92c125be1ea43d783cd0afe0854257879303770bd418f834b211906ae4378ab8834300042664105a49a4cc2081c00109164af43e191fd212103de063810b211e04d42bd817302ee417c7c380f70dd2040c063810b211e000406b8190820700e4065800100c61ecc2d181910a421f1c84b40f78216423c063813502ee3e1c01c817320be032c0b190110af6145429a82270222040c03187a90f5647ac2418ecd0f7a005407b81a10c72103427d84cb0d3e424c46790f905b9040e063810b211e000406b84d32125031e09a80c7212a150402e8a191a460f0408240c78002031c08181ef02f349947c585ea8207031c3ab90950216423c00085151d0e1e143c484d3212610fc0818f8725821ea43d791eb0b06153c2fb852f20be40440fe8e55046e072c81640c78eae000484b81791d0e1d343c280c701d707bc7c340c7a12e425406385f10996424a063d095212e1454085908f0072111c0d5905f0a9e057443c9011018e47ac07541ab8be616944a24179a12a042c84781ab20be05e41568438835705c40ae8f872022111c28b885682f3042c8478001055242440bc8f87088e2d142be8e4f0323133484941798216423c0af836f2022424c28b843f10ad050e0b9905e8217015409a8810810b02140c540dfa5821ecc2d187af0b06152c3ea851501bd040e00081ee8203) (q (ReplayFast.packedGroup 6 0x121c24f807701a617bc0028ff90002016c0f38ef51f7601e479a81b5101a013617a80be808f00fc8488575055100fe96091990fa900ce0028ff9211e0104849909509ee10fc019901101de011c82f861d03ce2a340db902d040200fa023c223000a3fe4019901101de423c8499095008e3e1c96087ab23763d3a023c2330456081c0199011211e424c84a843f000a3fe427b80410bde3c8c8a980250aa237b45d48d450c7e21ec28b8483212e183402386831c0e18e437a8ec7081e2002023cb030b9e3cd41418fba806700cc0b2908f2126425421f80051ff213dc2f78f8708ce037a019d08f2126425421f80051ff213dc020861d040600cc2e381db007f17b42be859b1d564242019d05f211e42540028ff909ee06340199153007b00945814033800a3fe400081c110b23eea002c005007e4044026908f006642540af8f87088e0152002c001007a00144258fbb0f5e15fc01f90110bde057482f8e57119a40b201fc121009a423c0199095000200fc21e844701d500fe09e8053205a07b4042808f1f0e011c82f804d211e00f400285ef000201b422d909301ee034c4258fbb007e06e441d408f8066041a042c04d211e00f40028001011e425c305909301ee05c47c3808501ad023e029902d006642540d791490f5e05e402ac03d011d014e45e8053006604f400280010c3a062c023832880a701ec09e805b009a423c019803d000208047cf8a57017e42442be82f500ee014c82f818b03ce011c036845b2126127c069921280a7013484780050bde182c0b89093091a3e1a01cc0391289013602985090ef201541f5804d084e21244ba408f9d6605ca029c08f00a63e1a047c08f2126114c02a800500023c946618549099d023e04b8fbb009a169c042408b844a02f2042c033212a113475987b30b461ebc2bf87ab2346030c01e80050bde12e425084a3093e425c84c90911f3e01fc0cc902d211a395c045905e80a70154000845700d9013601e800101ae03f480880ff205a07b4039805b00460fac019909500023c94026843d08ae114c7c3909301863acc04287a9037247ac82f81af1caa425c28a81fd115202fc84c82f510a1013607e901101fe40b40f680ed0066425400285ef264605048fd91490fee1ebc72b905f02e23e1c2288eb28067014c063808f000a05dc7c380971f7600cc06185ef009a424c30b860f0c0a417c84b81eb0172424425283e50916036c81680a30bc2039c082884c81cf0f34848803d1e4a11e42be8a5707a6423438082c48147030c05140db8372226a05cc00500a6036a026c05302ee3e1c02684a1093e425c9a69090811f025c7dd81771f0e0aec05c9093011e10f422a88f50922423a047c08f2122001406dc55f0551023e05c9093057600140bb8f87012e3eec01985ef093e023c026843d018f11bc84740b980020014792845913ba185204bc001007a212a029c5750009013601e80050bde03dc96091990d3500f600285ef036a00f47dd81d3039e417c81681e500a6423c026909301a608543fb924d25823e1c04b81772129025e002803d1f76014c847804d2126074c82f81cf205a07942f781b501a608543fd85a3087e02e404b91550972121c84840b980a6423c0269093007a3eec0e9905f039e40b40f280050bde06d406982150fee49349608f870fea476c2be932f0d45025e24f832c809b014c847803d1f76074c82f81cf205a079400281b50bde01347c380cb01460852026c03d1f76013400280011e4a116c04b8f21099d014e01e8fbb009a001400080c700a5026e8c88f8680a7000402982871f0d014e01e8fbb03a6417c0e7902d03ca00142f781b52126034c10a87f7249a017c029880906f6051a029c3eb212610f422690950a0e4aca01ec005036a17bc01e908f00a63e1c04d905f017240b403d80db212601a421e844d07d64254093842480d3030c75980690f5e425c2bf850281b700f48478055000a0004063c453263e045466180b1099d02e604d8081000a171c0ee409b80a600f484781b5000a072c816809b0b0d02be8498f87089a149c84a409b83da02bc3058617212e42540d787d723b64cbc2be8589013502be7c39093010b07b4019844f00863acc24487a9212200c4997857d2245014e05c8053000a00f4847800102ee081c30e8457116a0212029c03d211e00040bb846102be05c4042403d807a030c06280b91f0d00f60028053212a00f48088177036a17bc7c3887d2126185c82f8aad014704143fb403d807a014e02990110146040481680050bde111c75987af0afe395c07340a38396417c01f81b5000a17bc051808d0f7615fc0f4821480a714d401f81b5000a17bc02985150a2e425c05781cb20be2ab43fa91a3011a122c10440afa05a03cc0f68005007e06d42f780af011a1ed43dd80310afe0674556857d033e417a057c13d0922122c84990911236182c0c54053807e06d402987bb011a028e245832c80a706d400285ef229215fc72a8aad205a072c82f40439d66030c43a4005a22a010c002803d82c64252002c03d211e010c0af8f870072031c21e80051f76014c4a2806b03a6417a029c0051f760004021815f1f0e1ebc2bf8053040607ec84b905f25ca06d44254053800a3eec000884b0086057c01e80051f763e1c84781b503a6417c567812b212d0016004804302be) (ReplayFast.packedGroup 6 0x114180808f047d002e0189095212e081c02b9091000a3fe402d800b2022039c84980e9211e13dc24380f281cf016c808852f212a00147fc92e908b610cc8478eaf09ee27ca068d0970062081c00280d3018a03448498fbb211a01e44a9808f8406061a022c0d7213207a4018909500ae424403b800125e21e4c8d187f301fa3eec02287db03d2015c848807725e2468c3c987f301fa3eec90b8843101a023c18885ef211a424c49b846101ce423a07ec1e9000a3fe40e0801511ae023c10982bb211a0f3437f40f780b203fa06bc0f71f76005400280d7211e00c484b820725d2061a07bc0d7211e00c484b820700023c9407e843d0186424c07b928e81fb0c240f48057212201dc0028ff901fa3e1c02c8035019603fe8d0894481fb035c8478031212e081c00280e881ef277430484cc81db06d446d40e988ae02d206bc30903d200c484a8057212201dc0028ff907fa13dc01c8f8701ae016c005901101da3eec07480f3090e3cd484982c308b627ca079c05721220f940028ff90082102441f88450f2203e423c81190afa06d40db90b9205903b6245882c81af015c8488077006242540f4830900723e1c0028ff901ae03a47dd80c5091603ae9aa92f081d310f48c740d780ae424403b8031212a07a418480391f0e00147fc84f707fa425c06b80d3018a03448498fbb211a0114173845b05421a4c83f864d0a260eea073c05721220f940028ff912be18f4423907e81af015c848807703d20c2401c8f8707ca00147fc84f70082485c97888df0f2a210c91287f30812122c7dd80451e6a49840da82bb011e201c846801316ea24e4845403980b2111c06591a100710326078902c81874254002843d087e423c05ac8b5030d00c60189096815f2dd48454015800a3fe40e0801480ab4c1c4298a4c8067002400086f700a900c61038057212201dc0028ff900023d64290908f00820f94057909301a6127c2438033087a11747c3803f25823b7c2f787a90f6618f401887910b4641fc08188f304ee40b4340908d25c603c40f2827306d20d9c153908a8067000400280af0a423d6421983f5016a24a401940b58a4210cc0108005000201b46258182815f181422c84cc8157016c02c901100d305b47c340659e6a3c84930405788d20cb2021cf87212a424c22680051ff200d403187a923d64bb4808803b0f66168c2f884a1010900ee0028ff903f607fc121905e802b00147fc90930156005403280f1205a01ec061805701ae3e1c01d908d2496113c37b840b154e2e2c15d88b70826049a01dc0d7000a3fe403280ef2022005401d843d015e3caa01dc0d71f0e00540618057000a3fe403280f1205a01ec0779011001603b484980c9007600040218eb30912493484883ed215e11fc123909721161284034905f016a42640fb8854818702ac040800120fe030c15d814b0592491484640c3a12600147fc803b002a030c025806501de4044000806d02ca118c82f90950bee07a441940c38156030c7c380051ff20194077901101e240b484980810f82113484a816907fe2332061c2bb0102000406192450295035e00a808d80020a1a032c015212600147fc85d7019200ec24491ad0119005684980051ff200ec847887d103a3e1c3dc8795002a10fc0324015a126423c40e87b90f2a21f47c380051ff200ec00a8065a12a045c0028ff901de03a200ac81d0f721e5406484f7100e005403240aba12603240028ff90076035c84a80ab211e10fc27b881d00ca1ee400a89b28157035c84a86e9212600147fc803b23aa4244244849f089602aa06fc1652021035e84980d701be00147fc803b08ba148429390972022031c07787d7234646ec40e8119211e13cc025881081bf035c3749093019200147fc803b08ba0aa48488489093e02343da87bf0f22168c25e80df02fa3d6482f85f5212d037e2f7845d05524244849908f149a15f42f290970bea036e0be905e81af424c0028ff900763e1c43e908f01ae0acc02140d7a126113c7c340c7800a3fe428a852726b24042061cf8720fe4234145923c80d300147fc81c10bea01a205cd01101721e5405181e7000a3fe407781c1017a423c24588071dea42542f78465034102f628a931e817300147fc81c1018a00043dc87f71df62ab424585ef1cfe423a051c0051ff203bc0e0803b101e4b1204bc30f211a023e068858480a71e0484c4033800200cc143803307d6014c219408b891210840288fba80a7424c7c380cf000a3fe401a85ef000210f422a806322a61ea43d787b3001247ac2bf85a300a602142518805017e426436f8025061e423492586f717b102160048001097e244402ac6ef211a450c84c4053a12a17bc0028ff9008e425c30e92ed03f64042023c0051ff2080c0fe82012022417c81681b7155900ce2f79093000a3fe48478033008e078c0298f872582033c3d7857f00aa128484b86070402417c81681b7042901568498f8725821ecc2d185ef007e42440678443097e2444374908d01164552029c1e3211e17bc84980051ff21174154909100ee127c243817d20be05b40698ef520223eec02d8f35036a2ab440687f50ff64c1c2d1847b097a1b3c374927f2131011e019908f0bde424c023805302fa3e1a029c03f0659011e019908f0bde424c82f8053008e3e1a029c45d055203a484790932122))) (q (ReplayFast.packedGroup 6 0x3c9402692a91d6603347dd908d00761864035404d80ae4244252804d086600ac00a908f07ca002c82f87a90f2211e43e4857d205a07e40d6822b1689013602390930866008400a908f00ae42440008f25091601347dd404780ae424400a908f00623e1c960803f0f521eac2f7879100aa29342e89096802b0fac9918014808300946bf401580623e1c005905f00023c940209093008e40440298fbb002a114402fc7d3212900560028ff901de00c47c3800b20be000475987a923d605040fa801480a701440264047801200147fc80311f0e00d4005905f00ae424403b800103f622d4106909705ea12940fb804712a6423492580cd06d1011e0299096808300147fc80311f0e00d4005905f00ae424424f80cf089e018c42b87b30b46010480881fb116a149c04290970be24252020c0311f0e113c0028ff9006a033c03187a923d604f474081f5212e3d640c44031811a011c84a80312126015c84880051ff2423c02083e5087e121c27b84091d5621142be8583004a15442a685ef0a2a0382023c00b01b500c6005905f02fa4644005905f0062037a022c84501f2046a018c0051ff2425484784f700ae42441f2804108b6002c82f8001088a463c7dd848b081220fc8f592ed002b425c30584cc8017002c01890930bea034c00a8fbb008e423c000805f11b606d402285cd040e015c84880051ff20fac04584f30b922fc40ed8e912022477401a84e480bf00c400a8fbb008a017c02c84e480bf002c01890930bea034c02b9091094a07ac03b805f101a06d401880151f76011c847800111b5017e01880151f76011c8478051008a01e402f901100ca426417e807b211901961f5911f08661d4432d852b1495017e17a80310016424c2fa80d303d6000402f908d00d21ba403291fb0fee09bc10c4065800a3fe4023908f008a019203dc031002a3eec023908f00a20c0c0574069800a3fe407780310016424c2fa80d300ae424425281eb097a218c43291fb0afe04fc1df821880bf00147fc8047211e01140058031212617d406980572122129402f84bd10c647ec032d2c50a2a3caa02fc0310929011e0228031002a3eec00590930bea015c848803f09c901160058031212617d40698057212212940028ff9087a0114847804107ca121c01f84b91f0e218c22e884325aa4252022c43d006200547dd800b212617d40f580051ff2000422b8f8701da0112018c04708b200c2026c03b099a133c6aa8094807727743ee4031807600c484780572122002c25281eb00ee017c7dd8065009a3e1c02c8105242d019606584e480bf011c01d8031211e015c848800b094a07ac03b80051ff2031424580ab01d5013602380572122463c7dd816d0171011e02b90910062423c00580051ff24254026902d00be15f4748804680bf015c84880770062423c00584a503d600ec84a80391f0e116c84a80051ff2015c848800b0062423c026902d00ee12940f5803b00723e1c1f280011e4a011c03282ff111e4c1c23c848b00bd01960ff85cd00ae3c9428a890d086610e41fa89810a320cda02fc4cd099e01947dd404d81e206dc2c488071dee3aa201dc00100d2145401d8f8708b6391201dc2f50016013402f843d000a3fe40008459212a4bb40049011007602fa02fc031211e112402f80690a2a0bd4002800b040e00042198027017e060c01dc057212207fc97c803a80d30284018908f00d2404403d8f8700fa023c293844910ad023e1038005031901f60028ff90062423c020800b087a018c3d7858308b242542f98a1280f7116c034901105f6423417a80051ff201f4078902d00f607fc1ba407d860201a480882fb211a01f404783092131023e02b9091001612940028ff912a624dc0ff85ef205a06dc0f84069800a3fe4962804d1f0e028c92c8fba809b45243d780a100624cc48474031840e00140189191030500c601891911f0e114484a8527263d00c60189095012e40b403d808f03fe01a402b9091001600147fc800100b200d406580630f5201344ab408f800a3fe4808809b1f0e00d406580630f5247ac047409b8062425422f8057212202e47dd8e8d017a215c2ac855f0aca2b6405884ca812f00c484a800b00ae42440028ff90b1214047548f870fca47ec0b69011011f02f496240318062002c0f580051ff217cc04d8045806a25149278fa0806300147fc81b503823a347dd400b840e015c84880051ff2425c018800b093e424c022808f1f0e00d44a287a923d6025c8478453116a0fac80893232589025e10390970062015c848800b093e424c2539099008a42540028ff9011e3e1c01a89450f5e15fc3d584830f524974056800109ee0f94204848b08da11ac7dd850100f240b4100823f017e254c8458097211a06d411e912f20fd023e10390970062015c848800b093e424c0229095000a3fe422d80b5211e13dc02382030a5e20bc219913900563abc6c3811f02b5011e002896e808b4254002843d016a1114847400b8062425c103800b008a030c84940458062425400584511f0e01148c8908e808b00c484a84450017035c84c81e90062425484b8057212201dc0028ff90002002c7c380350196251407b87ab0f5e0bec18091a30afe423411f80fd008e08047dd85f7205a0b6484981b714f64a3c847400b81ae42640189097040e001400080d10016) (q (ReplayFast.packedGroup 6 0x36e4393872f0e42012c38185c52649012603186c10f160a84024870f099201b2031c05700aa465a02fce7b2545015e02f85ed00c61b043c5806500ae49b48b44057a2aa005c02a806307be015a032c0630d821e2c383926d0eb1018e02f80630f2e1b043c5870f0c020d02031c78b00aa4a3202fc6c10f164554004805f22d2455436080170c11017e3a891b10c5a44943608017085e420c753925b0499015e300878b1d9e1e6a02ac6c10f160154308877b102a005a02ac6c10f1601543058603198e1c3c382807f002e1bea02ac6c100aa1e2c0bd870480ab1b04371878b0c260d02029c7e11951014602e85c50ace46344724023804600c2026c7450baa135c29b873922321c6c0d284750cb207a406986cd09460c2447f851a808f09c400040438e9e47c201fc74f0ec20d4c3a78b7e8077199400040379cb234947744035806a37e401b8dfb0d162e8201bcba1006a37e401b8d3d0cea167c6fa4035807600d46f98ba1006e34f42cf866f1be900d601b8d3d0f1a1b0401d83911906167c9018c0f006900ee0128dfa806f0ef467440358ed20e5c01d40338062001c0a780090c9500c6003800b1b7249d489286c1083600c40198035051e1cf40ab8250806b00c400592750c6244946dc8007006a066c9408986806b00c45958025001644940e492750e4e1cb4003824f006a02ec54486e70dae163201ac00b224a49d43968727049e00cc6dc841b0e421cbc6268157070d00ce019800b224a1e346dc86c1224245a2019c0070062002c93a8631224a0a140cd828f1b721b0420d841300661cbc902856304364aec3cd8c4d0d2a0f5c88340318ac62cac012800b1b724494360841b00622cd493a893f189a44845ce8bd70d6224fc8b48777006a1c2419f8155025e44fc2e687f8806b1bf404882ec8067130c3c59168806300945958b9d00160b1c5d485b90e7249d45eb91250392189c018893f076e047455440318dae2e743588c43054a2d92005c02516564a44005803317ae2f645ce8b35085e072401a864d0ef225b45d4803108e624c432b8b65075e1f8a018c025165600cc5ce80350c9a1de44b68ba90b721ce4324862f17ae2f6421781c90d92002c59a8b69178a12d4745803116f100d6595802500662f5c5ec842f03921b24315800b166a2e7400483fd0836105c2098ba90e7200d401b8aa917b20d5c23488bf17962f1201bc4e7004a2f5c1c185c3189a3054185818f169e069c5b24035973a16e41fe8bd717b21b243158b35177a00d423984d907460c140408677126217340c788ab116222bc436877f0d3213f42498111178a076411782071dfe2de2019c42f00662cac0204033800e00dc3708032806f002c0038345225625742c6403380660a7414c8f8280673e3414d908680172cac01280071e5e3afc9a386c507fa106c20b862d03920c34005803307e210c201ad29117ae2f645ce84730d9210a4350403381024a4414f82d903362f5c5ec8b9d175227142dc88af0d32126c24e846908e612d445f8bc480171b1479782f2800f0024003800b0066106c2098175146500ce003800b02ea28ba018c6490e5e4a62005c00708ae25cc32440079656002c0038a19022600a601293888017002c011c42b222100561ca80148017115c0058049002b00ac0118bf68017158c1c5845b085e2cac00586c122d21e34333400b84ca10bc37084eb004600a45958361026600940e48d7f072a0d140a490c7217e3ffc27b80059c0e19d45d44001800200147fc80572122002c82f80311f0e00d400a843d006e423c22983eb2126033c00480630f5646ec01984891f76343c74481b503aa0144736902d01e20464279842700863cbc84b8523007d010e01b908f002a114c8498057212200cc2448fbb00a2002c82f8e6d205a00c47c380cf00761624021403f8016417c0198037211e0054229909300ae42442448fbb1d123c941f5805100623e1c21e80051ff200d406780630f5646ec0da8e6d205a03c408c84f3084e0a4c3d985a30012127c01d9095000207f430680bf010a453417a8537018100ce0188f87002a10f40028ff9006a00dc84784532126033c03187b30b46015c848849f00764254005905f097212ec2f8909703fa00ca01bc03b212a005421e80051ff200c47c3803500ae42441f284f7006e41fc01f87ab1d66019c0858fba807f00147fc803b212a13dc0188f8700ae42441f28015006a10f401b907f0016417c0008483237610242458fbb225e06d40e680c9100d00ee00a843d000a3fe40188f87006a002c82f8057212201dc22c84552126423c06792c1007e121c1f28edf0f521ecc31e87910b4641fc52688f304ee15f4340908d25c60ddc84b85d3016d00560188f87002a423c2248047212e00ec00a908f00623e1c005905f009a031c8a487af25821f4c849404d80760054847803100ae42440028ff90002425472e84f7031214c40268053090e0642029c889004a361a026c03b000a00547fc908f212a13dc0188189029a054402b9091008e425c25283e51f0e00d4005905f081220fc2d087910f6611e43e48eb30afa40b478a8fba808f00ec01880050a5e14840c4403b8016417c0239093009a00ec84b81fd12f901360239093002a423c0188f870016417c223805e8077011c8498433004200147fc80311f0e00d4005905f0002) (ReplayFast.packedGroup 6 0x11e2a189b900ee01cc03d80470a86296c1718a3511c2221443683c513124c0c98e811110ba290a023ca65072e167c1c88665125e064c023897a80f7150c5328a1b0b6a01ec48b85c30eca01dc03a8a8701362a2c2ee8c9714e61b0c7e3808712c1026e03b807100ea18d46838798810f0ebc4dc407b94ca01ec4b0808700ba286c04f8a8b013629cc26380a1871226e41e28988813701dc03886350caa16dc39b809a813f01ec4b080870b6e01dc0388a6d04ce28d45398145080e1cac32a809b879e0ec44dc408794361ac4543407b80f61afc50d407b876e16dc039807100ea0b8c51a873908ee1c2c38e81c7149e0b4a02fc35325fe0e2460c918680b70164767842280b3137c98b89d900b2104426f84190ef21424278928280b301640048411082e137c20c805b049610bc31b8a4a80b745c42aa813700b60534091810f238e07e422b818480b7002420884df083244b202cc7650ee6142c662404b8a6e435201cc3af00bd004e1d885b70baa1d1428a85ef0dd201ec02586b7096a026c05086d30daa01640e1843726020f4423a83c522e614dc1e383bd10e6209434b8699041e2a5402d80a30996004c0c781b902c2147431a84d509ba11a423e82af013e1f2c51089cf14b215b44bb40138baa16dc02586b7096a17bc28a87450762026c05086d30daa01640e183c522e60f1c1e8882508ea1a641078a950dd21a5c02d80a3260221cc29b8535086e06d40098635093a071c23483fd00720f9408888ff0a3a02ac23e84d5119a027c28782af14421f2a009c5d50b6e012c35b84b50bde14543a283b10136028436986d500b2070c1e29173078e0f4441284750d32083c54a86e90a7a1a5c02d80a3036a021c04480f7002602ac466836f1ef502ae1b78f7481470ec40da80a3011206e482c88cd203e004e70e879f23ae004c07a82ab0755028e24e8fe300723cd47cd405b8a2a33f462785eb0762080410180a3201a016c47f879f038e004c07a80891149028e0da81b7037205847f3884b1f4901661d8804b0d6e12d405086d50da617bc28a86e900b233f4051820f0bd6080410183c51dda058476940a38a2a17bc02c804b0dd233f425a92651e0901661d8804b0d6e12d405086d30bde17543748f6500b2157478540598bde082c265843d09a233bc07180dd1e8a3a0c75280591d6649343f440a180f61ba42db85d50e8a14542f78ec50cb21eb447588ed0e6e14f43d386db0df217f40508f711eca189437284d10c9e038c7418821053a162c3d840a1836a33f462785eb04023bb40db81b91d72212c74f409b8dd21b2c32c809b19fa163c7b4409b9ee205647b240978e6e10da025c097077a012a04bc0970136028c05083c5044231f42bc917e8143026c04b8a3b0961026e1d885b701420ef404d40a18142167c04b409b9a6a34843358737096e14f40d2404b812e16dc04d80ab1a4212dc29e804b1a7102ae2cf80a08137025c051809b21120ef469b409b812e026c05683bd0442270a04dc281078a0ef463a83911a5d025e1d8807b1436025c04d80a3039202b40558dbc815b0ec42db85d50e8a14dc056889911ce17e43c186ed078a0132056c86b1f3a3b243558c9c81370ec403d83bd00ba34ea04bc3b100f6286c2db85d50dd217bc6ea82ef0e6e0bac04b83c5086e072444c8c811b8a01346de83591aee0b7404d40ab876216dc96b80ab032a2aec365807b1bbd02ae1d2811f1b89028e1d885b70da22cb417588e71106371c03d8743014637146ea92d71b79028e36885b707620bac59688e70e86220c6e3908901460ef469740a385021e846e040a181420ef402e8d20814319cc1de805d1a6d026e29e85f8812f1cdc3ff403f871a00fa04acd430d022daa01bd1b108aa00da047c08f09c22d32047c02517b20e4431d8b76811b0e4c0a9408b882e097a042c5b9074d01fe2d6825480fb00ac165407b8a7e1baa03cc269046901b60b7805c80d70e6444340378d8246c42198415006d01a612b83d480bf1ae423a405580be0154660859f1a0a0e5c5ad8391188e019e332804680ab01541a740659e5e018e15c85fa80ab015408f8d0a80ab01541c680631c8e340c1c6874f091e34243348d0480c72d6c02a838d0e9e123c684832b079a269c2638b2b070a19d4682405580ce0194034806300aa3412034cd0919a61a345ad40679a16334c3478b5a80cb340c669868716b5018e669867b16b5017e0128d0a80af0e6419940558f0a0ab48d8845507d610cc6e48b6c80a70ef46b6404b8d961eb2024c05317cd007e314856e80371b04371801b0ad615dc2af80630d82007c390864500920094916873b07fa14d4058839d062a30dc02f404980c6017200fc01b0ad6018c360804b0c8a4564024801f0842009c3238db314fa005c4b840498d82012c00d856b00c629f43238e5f0abe012402a80170e660d7c0c186c10c8a45643c5839d06a64e0c0ef815a80371b0400d8056803f4ae4323401b8042006c00f82690d2a3adc323405790fe0094360804b0c8a0ff43c5805700aa187c2e280630b8e1874255839d00ca361c5758d77181a1ce4501406580c601746f286c10f16015c02a861f0b8a018c02586450ee6171c903839d00ba0c54210802722b2397c2d48c6115021d5433d81c88097018c317862d08690126031805700aa1b043c580490c8e)))) (q (q (ReplayFast.packedGroup 6 0x23341c0400d801a095c645807a801b01141da807b001e01c403a800d011e0c8416688170d2e43f4200400d917601ea001c09b0006011c05f400380f61e1c022800d00e601dc03a8011115e1b64051800300b616c4470859500de0ed438c8fc70d62283a037c07b0f0e003c0438047138e02744e5405b801a011c03b807513a229241da8fc70b7a2822001c00d008a01ec3c38011115e1b64051869911621c2c32b80470036016c4e88a550006282202dc01b001a011403d8787002222bc36c80a30bb2003c043804700de01cc03b85b111c216542c98713014217142b4808b00b615c442b80b90ce6064a050c9c714620ed435683d0802301ec3c3800d00e601dc03a801101461e6435480a10326006c2b88a550ad2238451840a380e601dc52885b111c216542c88a2d0e2a28f2050c07300ee01d46e786a91492064c470874b22c228a2008c07b00ee01d436c801101421e64354866109de064a050c00d008e27945288a6b076a16c439b84750d762852008c047016201dc03a86a9002102762e2805a81370114023809b07620ed44c7409b8b6e003403d804700e601dc038809b13a233c4445870b038e04448f980a68137011c00689e301761faa048c7371fd5003602380b1001a011403d80470172024404d898f078a22ec04e409b8b6e0ef404d86b1132d024604883bd090a275a048c48500a900469368192801b01dc03a800d0f3222c445786570e161a64008804500060242022c00f008e23dc1de88fc802302b402389c2801b011c05840038d5a0044006800300e601dc0388075076a16f439587e318ca3f1c0e384b3008a103204fc53722b5026e03b8075076a278c3f6870b0cae028a048c047001e23f42de86b100f6021c03b807100ea1e64365809b115e275c34c87870b7e059c632849b1d9e272c25584b313fa276c3a2861b0c521ad203dc9b9008e0ef44f6400f801e01ec7b5898880f701ec007c0470142027c1c6809f001e01cc03b80711f9e0244822409f813e029a007c00f014e003c04fc3bd013d01461de8942801f01440078ee50e9e3dbc037807300e247cc092838d06a6322c7d483fb22223ad2028c00f1dca01cc03a8051014a029e060898e80a3003c77283bd00a201cc03a80a5872640c2051c6a70e2211da048c1cf23e5003e048800f039e028c8f9809c801f003c05180b50139028e1e092ae813b25ac1de8966801f0244007927d0146167406182528123003c0488f5d056d024603980752076003c751807300ea266481b80bf0bea409406c8f66801f01dc05e80710156003c0638fde801f02bc05580bd001e145403b807103023a447d180751f86024404e80a900ee01c4327866305623ef2007c0ab00e201dc05e8181015e3a447d180b71fba031428b8fdb001e15e421c400f80e201dc007800d014a029c32786631f7a0dcc44e827a818f02dc3c08fdc81871d343a58c1c817b02bc8aa40b7815e02ac05b820122aa060205bc0af0bd102d6038807507263f02057c7650b864d9c06180bd015e02d405b40c593960ef44cf40ab818a1b0c98780ab1ede1e144518227017e02ec43480c7141227444d18a23075a1ce41e886b114a1031e3c280c7131e271c1e284d9101625aa063c3bd0782265c4cd896716261d3c8be8992818b02ac05f84050172030c06284b5015903160398075206e0b647d790410de2416a061c98f1ed603061e2896a817702ec4e883bd134502ee440807300ee33c2055c0ab0f0a02ec05fc9d7017b0ef402a40bb815e02d405cc9e9016f0ef44da40b5813602c64d883bd13c902be4e180ad877a265a055c1cf03a239e41748dee814301cc03b80750f0e171c0508e791c2202ac17482e1222a40d40e78dee815702ac88a80d4815715dc88a807700e239e470882db1f9a1e1c2e382bb0156187c30d8ff7043e23647ef809d001e01dc03892eb04ea3ef2055c07100ee44540c08e791c220b7c7db82db1f9a171c9b382bb0bde06d41008299040a3ecc116860b047e3f647ef86f3011d028e87690f72311028603b807100ea02847b7927d060e3a52050c047015a15dc0968e110d5606d40398075052e028405180b124c202bc0558f61207240cc2238f76815f171c05781cd055a206448087dc816304b429640af8b8e07349ab88188147028c20f40ad825a38442b98bc1025a38442e380ad04560782056c573036a0274006807300ea498405681cd01563d847f4903920661f3c7bb40ad8ae6171c40c806f0fba4cfc0108399037d02ae04e800d00e601dc8298f791fda1f3c82740a38f0e190c1cc93690eb902860388075137e252c0cb89f513e20ecc19084990fc5027e4c780518782259a023c047130a0142043cf6d1edd0146023807700ea2a1c04f808714e6006c5458051146a0284457879880a3011c0438a73013e0142043c09f150e021c48b8dcf11621db405580a312c102ae6e788b10e3a1abc055893c813f1de43b886ab150e021c48b804700ee01c403a893d013e29cc1c7801b12c22a2c1db87990646204a04fc93d0d562a1c04389171b9e22c438e80ab12c21b0c04f40ab80e201d41db84f8814726e40438917008e1e3c039807100ea0ec41d5835113122eac1c48895260606c41ed92b705ae3e9a050c0470f1e01cc03b86d911c2249452d409f8d022a2a043c0470142327a03dc3c51371) (q (ReplayFast.packedGroup 6 0x1e345c2404b8956138a021c389004100ee6898043263a00ea021d02b1ac2012c65493030712010c2dd80071a263dac58c81b1032a412c50b85e480870134021804b1951010e8158d6126060e2497f805100861e3c19c84fe808740ac6b0930325fe0e2470c8043009e2c62028d02b1ac2289c97f838926060d4c0218b1914ea01442df8c31048a13b403e876a80a340ac6b092ff07124c0c70c804f9a2638e40098e4b0f1a158427f404d80964c74654404b878a344a022c36d00ce0722021cd131ed600ee1e28ca8806300946a6400b8d1a0132003c031000e002c990403180ba00c45958031008648bc00385730ed2354c3c3918116de00ec62d4043800e00c42f280431a8e353c2ea801d073215e4025802c808742240184007800e3dac0484031804a001c68083c51ed6326a005cf6b000f0194035908900d600740288043009e01d40358065006248bc0038045044e01bc39b83c117f2483402d800b0e2e34c2037cb4317c2316c64883210676084461a404580de324a018c075000e00c40228d50806300c4038803100ea0f043378c94806300c403ac06b14760192027c06b000e2a745848ad507822afc45d86811619010e0358065000e010c5db8b091b82013c649806f0076389a037c59f07823542027cbb7072222ec6a88e290656013c327921b00de14d4292404f917638a45db86751c4d010e021804f00ea023c3378e2c80eb1a043348bb880e319bc6a9404f80d6019402783991ee5013e035804f003a172a027c6c3009d010e03580650e9648bc0218ac30d86172c027c17f1571010e0358065245e04ec2cf805100862bbc5c88d311b8636fc108804e808701ac032922f0e6e01d404a8a9d011e2ed414a8535008601c204ac06b00ea1a040358065078228ec64c40758b3e2dbc3408d5680d7001c01280511c561cdc0358d59012a2c546e286bb079e194403a82e31be21a243638e3080eb00946e280071c561cdc5de8b0f1852096403a89c8812b00940358d59098a00940358d59000e38ac0328095067a1a2204ac025000e38ac5de8c2904b21cdc58787171b8901d668082a51c6101ae01283bd1a010196026802500ca001c7158687177901961cc804d00ca01ac33f808f056a01d2039c687009901ae026868700cb001c02e8d51002e01161e08c92801701ac0394007800e1b141328064800f00940288007012a026c52e8c29161e2ef471980450d720c8c1fc8df10e720f2c33a886d039218846e2871704ae002c8f483fd082618cc94b91fe813702540039089013a28ec04d409d812a02745b786750e52354a04ec095077a0f0451d8c44812b017400b8007012a026e64c83c11aad025602e804d012a1a345b74095802e0134346807081230f0498a407187822d0a018cb4307822dba003c025005e001c00b805d2371001e012802f177a006c58a8b0f185201440228df10e722904003878d1ab20c840384007804a00bc58780451be21ce400d8e251852371468b80890b962c54360809f1a02382c1de8031000e35648ab8279192d0146505809507622d6465f80911a020e44028859f0ce23112048c09507622d64048868519f102565058091153a2b5458480950d0a2c3a04aca9d072201442cf8abf04e22c2a048ca0b01220094132809507622b540d48b0e812b32fc0d48d008123024455783b117d902461d783b7159502361e28a0718cd021e12c871e809f3b1c3bf8090809b005c1b24047853e1d1a01bcf2f04ca17ec323862f0d2900be3c28241005e1d8c21c402f806e0ab2016c02d005e34fa016d26f008e00b46a0402f805e0252023c02f1a8619d45b5402f808e35140178d410cf22daa023c02f1a822dac45d803b18ad00be27780251a8900b600b838b0041000e001804c8043225431680211bfa49cc322877511de1de43b88ee1023e0024016827d222a198c0178087008d00be216804f22ae00bc39f87ee810f1dd450283dd068e0394968404782920b94858909b216642ec7e5848b0d3a377a016c62d004219143b8889500121d4c1ad8027885a4442010c753112a115c0a784130012106c94589650c5a115488881091b39005e02383f700420d4c013802d07e6005c2f1802b07ea29e421c404787163d0421a84331cf20d4c733804706fd01ee02b840304ba1dba02bc26317d5007602b8135104d005600e801480ef23bc3ba8ee880eb1a1c3368bb880e7213c6ab40719c4a37746ac406f9c4e48bc711406ba3f21a445fc405b8e9645f201dc271073200ea028c3970b3e00ea023c52b129d011609c8da3126620a44b1891914ba28741a48a7080731ce441840119eaa1f8c35287a72335003e3598c58801b1ab42384003804a011c00680a7008a011c001800d128e0edc03d807300e243f41c989d70b6e00440e281c7040e044404689cb131e004c0074011801a011c03d8877138e1ce434b804521fa275c2db83930006251c4c78039001f125c4f4400d80060144007800d07822472007c045076a01cc03880750642003c00882d10ece071434b88392599003e0078257001a011403d821100d6016c1dc805480b701ec007825700b501ae4bd805b8f0e15dc035401184b620dc966400f808a0c841da807100ea0b3440b869713c6003403d8399078220ac4bd400d800601ec007804700e61d3c00686e9064e0d141c68353207e) (ReplayFast.packedGroup 6 0x19bc10e40058732000e00383bd00060014503809a800f0014001808d0169001617180038026001c02e8389002a0084069800f001a0044063800b0dd200dc33a80050066019c0018a1703750056003801325fe0d4c1c4800d001600ec60c86691862034a009c00d0022002c0098145002a01f402b8059009219740564015878a003a009c01301a6001c006805d003210741ca8015004e0d8a009c00b0cea003c1e280588023001c1ca9247045204b418b899d108e0f62007c007001e01543c78317000e002c006809500de025c045873900e2197433a82570262034a007c00b00261b2c04587390022003401b85ef001e22e423880c7003e006a007c00d012a002c0378323006e003c37c401f80de001c02e83951ed6023c2178024803717bc005801100261b2c04580b7001e0292008c093000e2b1c113400d801a0114006806b00a2002c00d8011000e00dc97f930304ca044401d931d00ce135c334808501a61a7c23a806d019d0036005801f24da003200fc0d3003e00ec334800a803f04a4003401180161ce40a280df00a1003e02a84b5012d002e003800b0f1a00dc008800f003e008c1b58111005201440dd8511017e019a014c00700ba0a4497f801906c609fc01d802d085a1902011c00b0022003c00382910bfe001c148804d000e0174148801f2606044401580070f1a00dc05c80bd00c202fc05d401f800e017400a801f004600cc9ad401f800e0a4402f85fe8017002c00f80a70762024200fcf6b01b100461ca8006801f285c003400b8152004c027800b007605ac12b800702622f34005c04f0e7200dc05485b9000e003c008809f00160cc416780a704ae491a008c00704ca4bfc06c400f863200dc0278739015216e41e78657000e0174008800f01220f1402180788017002c009400f813e003c0094011802600dc362926d04ca034c020804705d9003e069800f00170a940484007800e002c0298090801b1a0401d400b801a002c055400d80c6002e06180130022007c006806f001619d421780d2801b00dc39c80dd0196024c00688350d9622e405b87450f6e196402a85cd01a20cac0058ec700961be200fc0b50023004c01b800701ba024c06580390e160f141de80a300ea0194008829f054a0ea406a8c6d038e02043408ec1007500463f186570d961ce45ef89c50076034c936809d018a004200dc0510b7201aa001c3c50005001e00d802900760514018808b016a037404980cb00e2001c2038096800f00dc23a869f08ee022c36183c1011e31b403f800700aa01a400f40318062030a014c6c3005100c606d8013003600c401d803504ae05ac06e80ca806b289433340318d86016a003c0cd0f16001c775402d8cde034a00dc03701a2037404980c9003600ec0a2802d006202ac04e840704b2007a018c0dd00620ef40384031806e0374064809300360514068803b01c211dc38e83bd01120a8a016c0af014200b4043803c8037037406480d1006e006c01880a1005a00f406b80350642038c10887f101321e6c74d83d71d1d00c606e80d1006e039400d80c90182028c00b80b100060e2c019803081cb006c064873901c2038e0498471106a0ef4966807104220152060c36d0ccd00de01b80c080c70ef404b405b9e5e09941f88062806f016c07280e3012d00a6014803681cb036c071c6b1002503861de809481bf19d493680d2803f007c00940dd9ed6199a06dc3bd0155036603c83c50121022604a8089012d001e2df8006819b1d9400340bf8b6614ea001c5b30005029629b87ac802316e40084093819a024c1ae80be813702d41e0808e808b01641e2806e8027026c00983bd0149009601280448077009401d408d804a023206bc0250aad014e0128052809300940244005804a001206ac0251b99034e01281c881a300943ce40cf804a0cd2066c0250b5d032e01285388193009418a40c7804a068a062c0250291024e01280928187009495140c1804a30da05fc025235d02f60128a668177009452240b9804a28da05bc02519e902d60128cca816300946ad40af804a36f2056c025190102ae0128d3a815300946f040a7804a2c82052c0251ad5028e0128c6681430094611409f804a30e204ec0251805026e0128d1c812f00946734095804a2fd2048c0251a3d023e0128c5081170094676407d804a2f9a03cc025196901d60128adc80e30094569406f804a2d92035c0251739019e0128bb280cb00945bc4059804a2d3a02bc025158901460128ba8809f00947034013804a34740098e0500ca4aaa009c025009e004c71f805b00a22c7c02e8d1d00ae001c54480590116387c04b803a80cb009402780131c7e016c68e8057000e014458f8195076201745448739135210dc2e68e1f0ab64bfc513930304ba2a144814013804a01440328d1d0bde004a032c0251a3a013c1e282f11965016e0129291004a099c33e4057809e0a440128d1d00a21d9402780130f1e16fc767855280270094729805d009e004c1e2826525fe32ca028c025009e01747b5839523ee2f5c659804500ae1512027c0250a8e014402785c080a30094027803b17ae19bc0e4404f804a00541ca8bd700ba2a2402781c9008a19d46598e5300f24bfa027c025072a017401085468027009458f8e3f0026387c217839a80570984693802b00f209aa026d2ff2606))) (q (ReplayFast.packedGroup 2 0x741f08007005e087400584e9000a131c4a6800d0af20d1428686650a6e0434000400d800623bc3ba87fc800f087448780730006001c72380fa801720ac0014005800a000c005800d0e4a1cbc3ae877506d6020c059828d0c8a005c02e821d00e6243a006d1770005002e001887102ee44e421c4007921e) (q (ReplayFast.packedGroup 1 0x150c001803f0006001c00088ef00ee18b43ba826104d2002414486448003000c003802f00023b0c1a2807b07d639f2000c21d0002199492540018006) (ReplayFast.packedGroup 0 0x183990006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39808 : (runProg 6 (evenMask 217) (s39808,get4 s39808 0) p39808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h103 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7132 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4496,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5244,Z1723,Z1723⟩,⟨Z2482,Z5777,Z2482,Z2482⟩⟩,⟨⟨Z247,Z3733,Z7500,Z247⟩,⟨(R (R Z964 u67 67) u84 84),Z4704,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z5462 u102 102),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R u52 Z2679 52),Z6016,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4080 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5018,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2164,(R Z5564 u93 93),Z2164,Z2164⟩,⟨Z2920,(R Z6312 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u76 Z592 76),Z4351,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1390 u95 95),(R Z5130 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2299,Z5667,Z2299,Z2299⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6796 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3548,Z7287,(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4557,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1760 u102 102),(R Z5273 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2504,Z5814,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R Z7647 u28 28),(R u7 Z305 7)⟩,⟨Z1027,(R Z4915 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z5491,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2740 u61 61),Z6084,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4136 u84 84) u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1193,Z5054,Z1193,Z1193⟩,⟨(R u99 Z2220 99),(R Z5587 u102 102),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,(R Z4388 u93 93),Z625,Z625⟩,⟨Z1452,(R Z5150 u84 84),Z1452,Z1452⟩,⟨Z2344,Z5695,Z2344,Z2344⟩,⟨Z3325,(R Z6907 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7348,(R u1 Z44 1)⟩,⟨(R u1 Z828 1),Z4612,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1830 52),(R Z5421 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2596,Z5850,Z2596,Z2596⟩⟩,⟨⟨Z334,Z3835,Z7723,Z334⟩,⟨Z1079,Z4960,Z1079,Z1079⟩,⟨Z2056,(R Z5514 u93 93),Z2056,Z2056⟩,⟨(R u126 Z2809 126),Z6168,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4196,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1228,(R Z5093 u84 84),Z1228,Z1228⟩,⟨Z2250,Z5612,Z2250,Z2250⟩,⟨(R u57 Z3022 57),Z6516,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4424,Z663,Z663⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5173 u84 84),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2380 126),(R Z5726 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3690,Z7418,(R Z162 u12 12)⟩,⟨(R u90 Z899 90),(R Z4660 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1857,Z5438,Z1857,Z1857⟩,⟨Z2657,Z5930,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z3879,Z7808,(R u71 Z366 71)⟩,⟨Z1112,Z4992,Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R (R Z5535 u93 93) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6244,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4247,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u90 Z1328 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2276,Z5641,Z2276,Z2276⟩,⟨(R (R Z3121 u116 116) u122 122),Z6664,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z704 u94 94),Z4452,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1658 u94 94),Z5214,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2434,(R Z5750 u102 102),Z2434,Z2434⟩,⟨Z3441,Z7027,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7169,(R u1 Z7 1)⟩,⟨Z761,(R Z4523 u102 102),Z761,Z761⟩,⟨Z1734,(R Z5254 u117 117),Z1734,Z1734⟩,⟨Z2488,(R Z5792 u117 117),Z2488,Z2488⟩⟩,⟨⟨Z267,Z3739,Z7553,Z267⟩,⟨(R Z969 u67 67),(R Z4716 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨(R u52 Z2683 52),Z6032,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4096,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5030,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2180,(R Z5569 u93 93),Z2180,Z2180⟩,⟨(R Z2927 u116 116),Z6336,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),Z4363,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u90 Z1421 90),(R (R Z5134 u84 84) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2310,Z5672,Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6817,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7303,(R u65 Z31 65)⟩,⟨(R u76 Z796 76),Z4567,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1764 u102 102),Z5290,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2512 57),Z5825,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3803,Z7674,(R u7 Z310 7)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5497,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2745 u61 61),Z6100,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4152 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1199,(R Z5061 u84 84),Z1199,Z1199⟩,⟨(R u99 Z2226 99),Z5593,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 Z2959 121),Z6432,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z638,(R Z4400 u93 93),Z638,Z638⟩,⟨(R u31 Z1461 31),(R Z5155 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2348,Z5700,Z2348,Z2348⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7358 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),Z4627,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1834 52),(R Z5425 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5858 u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3859,(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨Z1088,(R (R Z4968 u93 93) u102 102),Z1088,Z1088⟩,⟨Z2076,(R Z5518 u93 93),Z2076,Z2076⟩,⟨Z2826,Z6184,Z2826,Z2826⟩⟩,⟨⟨Z519,Z4204,Z519,Z519⟩,⟨Z1232,(R Z5097 u84 84),Z1232,Z1232⟩,⟨Z2259,Z5618,Z2259,Z2259⟩,⟨(R u57 Z3034 57),Z6532,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z678,Z4432,Z678,Z678⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5179 u84 84) u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u126 Z2393 126),(R (R Z5734 u102 102) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6981,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3707,Z7440,(R Z166 u12 12)⟩,⟨(R u90 Z910 90),Z4675,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1871,Z5444,Z1871,Z1871⟩,⟨(R u52 Z2667 52),Z5960,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3883,Z7847,(R u71 Z370 71)⟩,⟨Z1121,Z4999,Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z5544 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6264,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z579 76),(R Z4316 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5116 u84 84) u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2280,(R Z5647 u117 117),Z2280,Z2280⟩,⟨(R u62 Z3192 62),Z6685,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4459,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u1 Z1669 1),(R Z5222 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5757 u117 117),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3447,Z7056,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R Z7217 u28 28),(R u1 Z14 1)⟩,⟨Z774,(R Z4532 u102 102),Z774,Z774⟩,⟨Z1740,(R Z5259 u102 102),Z1740,Z1740⟩,⟨Z2493,Z5799,Z2493,Z2493⟩⟩,⟨⟨Z287,Z3753,(R Z7591 u28 28),Z287⟩,⟨Z976,(R Z4906 u84 84),Z976,Z976⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R u52 Z2690 52),Z6044,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z440,(R Z4108 u117 117),Z440,Z440⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2187 u122 122),(R Z5574 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2935 57),Z6352,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z603,(R Z4372 u93 93),Z603,Z603⟩,⟨Z1427,(R (R Z5140 u84 84) u102 102),Z1427,Z1427⟩,⟨(R Z2319 u61 61),Z5678,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,(R Z6843 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3610,(R Z7333 u28 28),Z35⟩,⟨(R u76 Z802 76),Z4579,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1805 99),Z5304,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2542 121),(R Z5833 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3809,(R Z7689 u28 28),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),Z4931,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2041,(R Z5503 u117 117),Z2041,Z2041⟩,⟨(R u62 Z2780 62),Z6120,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4164 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1206,(R (R Z5069 u84 84) u117 117),Z1206,Z1206⟩,⟨(R u99 Z2235 99),(R Z5600 u102 102),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4407 u93 93) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 Z1510 62),(R Z5162 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),(R Z5709 u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,Z7383,(R u65 Z68 65)⟩,⟨(R u65 Z853 65),(R Z4635 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1838 52),(R Z5429 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2617 52),Z5866,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3866,(R Z7760 u28 28),(R u7 Z342 7)⟩,⟨Z1100,(R Z4976 u93 93),Z1100,Z1100⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5524 u93 93),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u63 Z2830 63),Z6212,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4220,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u57 Z1248 57),(R (R Z5102 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u12 12),Z5626,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z3058 121),(R Z6568 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z687,Z4439,Z687,Z687⟩,⟨(R u31 Z1609 31),(R Z5184 u84 84),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u63 Z2404 63),(R (R Z5739 u102 102) u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3415,(R Z6996 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,Z7463,(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,Z4684,Z926,Z926⟩,⟨Z1877,Z5451,Z1877,Z1877⟩,⟨(R u52 Z2671 52),Z5976,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4052 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z5005 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,(R Z5552 u93 93),Z2131,Z2131⟩,⟨(R u52 Z2885 52),Z6281,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4328 u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1353 31),(R Z5121 u84 84),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u76 Z2284 76),(R Z5656 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3197 126),Z6705,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4471 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z5766,Z2459,Z2459⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R Z4544 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1753,(R Z5263 u102 102),Z1753,Z1753⟩,⟨Z2500,Z5805,Z2500,Z2500⟩⟩,⟨⟨(R Z297 u102 102),Z3759,(R Z7596 u28 28),(R Z297 u102 102)⟩,⟨(R u52 Z983 52),(R (R Z4910 u84 84) u102 102),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1948,Z5485,Z1948,Z1948⟩,⟨Z2731,Z6060,Z2731,Z2731⟩⟩,⟨⟨(R Z462 u12 12),Z4116,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R Z2210 u35 35),(R Z5579 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z618,(R (R Z4380 u93 93) u102 102),Z618,Z618⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2334,Z5690,Z2334,Z2334⟩,⟨Z3321,Z6874,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7339,(R u1 Z39 1)⟩,⟨Z811,Z4596,Z811,Z811⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5310,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2560,Z5841,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z3827,(R Z7694 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4952 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2052,(R (R Z5510 u93 93) u102 102),Z2052,Z2052⟩,⟨(R u62 Z2787 62),Z6149,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4176 u84 84) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1217,(R Z5089 u84 84),Z1217,Z1217⟩,⟨Z2244,(R (R Z5604 u102 102) u117 117),Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,(R Z4415 u93 93),Z654,Z654⟩,⟨(R u31 Z1554 31),(R Z5167 u84 84),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 Z2365 62),(R (R Z5713 u102 102) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,Z7389,(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,Z4641,Z877,Z877⟩,⟨(R u99 Z1849 99),Z5434,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2631,Z5894,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z362 71),Z3875,(R Z7767 u28 28),(R u71 Z362 71)⟩,⟨Z1105,(R Z4987 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z5529 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2837,Z6224,Z2837,Z2837⟩⟩,⟨⟨Z538,Z4235,Z538,Z538⟩,⟨(R u121 Z1276 121),(R (R Z5107 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2272 76),Z5630,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6628,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4444,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5190 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u63 Z2415 63),(R Z5744 u102 102),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3425,Z7022,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,Z7483,(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,(R Z4696 u117 117),Z942,Z942⟩,⟨Z1893,(R Z5457 u102 102),Z1893,Z1893⟩,⟨(R u52 Z2675 52),(R Z5992 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4068 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1135 7),(R Z5010 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,(R Z5560 u93 93),Z2157,Z2157⟩,⟨(R Z2902 u64 64),Z6300,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4340,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1375,(R Z5125 u84 84),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z5663,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3207 126),Z6773,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5239,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),Z5771,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7133 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4504,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5245,Z1724,Z1724⟩,⟨Z2484,Z5780,Z2484,Z2484⟩⟩,⟨⟨Z259,Z3735,(R Z7502 u28 28),Z259⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4711 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z5466,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u52 Z2680 52),Z6017,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4084,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5019,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5566 u93 93),Z2171,Z2171⟩,⟨Z2924,Z6328,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z593 76),Z4352,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,(R Z5131 u84 84),Z1391,Z1391⟩,⟨Z2304,(R Z5668 u117 117),Z2304,Z2304⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6805,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,Z7289,(R u65 Z28 65)⟩,⟨(R u76 Z791 76),Z4559,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1761 u102 102),Z5275,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2505,Z5817,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R Z7648 u28 28),(R u7 Z306 7)⟩,⟨Z1028,(R Z4916 u84 84),Z1028,Z1028⟩,⟨(R u7 Z1987 7),Z5492,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2741 u61 61),Z6088,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4140 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1195,(R Z5058 u84 84),Z1195,Z1195⟩,⟨Z2222,Z5588,Z2222,Z2222⟩,⟨(R u121 Z2956 121),(R Z6409 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z626,(R Z4391 u93 93),Z626,Z626⟩,⟨Z1455,(R Z5151 u84 84),Z1455,Z1455⟩,⟨Z2345,Z5696,Z2345,Z2345⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7349,(R u1 Z45 1)⟩,⟨(R u1 Z830 1),Z4615,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,(R Z5422 u93 93),Z1831,Z1831⟩,⟨Z2605,Z5854,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z3840,Z7724,(R u7 Z335 7)⟩,⟨Z1080,(R Z4962 u117 117),Z1080,Z1080⟩,⟨Z2073,(R Z5515 u93 93),Z2073,Z2073⟩,⟨(R u126 Z2813 126),Z6172,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z516 u12 12),(R Z4199 u93 93),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R Z1229 u84 84),(R Z5094 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z5614,Z2253,Z2253⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6520,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z675,(R Z4427 u102 102),Z675,Z675⟩,⟨(R u31 Z1564 31),(R Z5175 u84 84),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u126 Z2384 126),(R Z5729 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,Z7430,(R Z163 u12 12)⟩,⟨(R u90 Z907 90),Z4663,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1859,(R Z5439 u117 117),Z1859,Z1859⟩,⟨(R u99 Z2658 99),Z5942,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z367 71),Z3880,Z7833,(R u71 Z367 71)⟩,⟨Z1114,Z4994,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5537 u93 93) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6248,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4248,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5112 u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R Z5643 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6672,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z705,(R Z4453 u117 117),Z705,Z705⟩,⟨Z1659,Z5215,Z1659,Z1659⟩,⟨Z2440,Z5753,Z2440,Z2440⟩,⟨Z3443,Z7028,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,Z7173,(R u1 Z9 1)⟩,⟨Z762,(R Z4524 u102 102),Z762,Z762⟩,⟨Z1735,Z5255,Z1735,Z1735⟩,⟨Z2489,Z5794,Z2489,Z2489⟩⟩,⟨⟨Z268,Z3741,(R Z7568 u28 28),Z268⟩,⟨Z971,Z4723,Z971,Z971⟩,⟨Z1931,Z5474,Z1931,Z1931⟩,⟨(R u52 Z2684 52),Z6036,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4100,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),(R Z5570 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2928,Z6337,Z2928,Z2928⟩⟩,⟨⟨(R u76 Z597 76),Z4364,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5135 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2313,Z5673,Z2313,Z2313⟩,⟨(R u126 Z3304 126),(R Z6829 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7306,(R u65 Z32 65)⟩,⟨(R u76 Z797 76),Z4571,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1793 99),(R Z5294 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u57 Z2518 57),Z5826,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3805,Z7675,(R u7 Z314 7)⟩,⟨Z1046,(R Z4923 u93 93),Z1046,Z1046⟩,⟨Z2030,(R Z5499 u117 117),Z2030,Z2030⟩,⟨Z2772,Z6104,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z477 76),(R Z4156 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1200,(R (R Z5062 u84 84) u102 102),Z1200,Z1200⟩,⟨(R u99 Z2230 99),Z5595,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u121 Z2960 121),Z6436,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4403 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1472 u61 61),(R Z5158 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2351 62),(R Z5702 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7359 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4628,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1835 52),(R Z5426 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2611 u122 122),Z5860,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3860,(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨Z1089,(R Z4971 u93 93),Z1089,Z1089⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5519 u93 93),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u63 Z2827 63),Z6188,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4207,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1233 u84 84),(R (R Z5098 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2264 u12 12),Z5622,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3046 121),(R Z6548 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,Z4435,Z679,Z679⟩,⟨(R u31 Z1574 31),(R Z5180 u84 84),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2396 u102 102),(R Z5735 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,(R Z6982 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3708,(R Z7448 u28 28),(R u76 Z185 76)⟩,⟨(R Z913 u84 84),(R Z4679 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,Z5447,Z1873,Z1873⟩,⟨(R u52 Z2668 52),Z5964,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨(R Z1123 u94 94),Z5000,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5548 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u52 Z2879 52),Z6272,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u76 Z580 76),Z4319,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5117 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),(R Z5648 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3193 62),Z6688,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4460,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5224 u93 93) u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5758,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3451,(R Z7058 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z7227,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R Z4535 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1741,(R Z5260 u102 102),Z1741,Z1741⟩,⟨Z2495,Z5800,Z2495,Z2495⟩⟩,⟨⟨Z294,Z3754,(R Z7592 u28 28),Z294⟩,⟨(R u52 Z977 52),(R (R Z4907 u84 84) u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1945,Z5482,Z1945,Z1945⟩,⟨Z2722,Z6052,Z2722,Z2722⟩⟩,⟨⟨Z447,Z4111,Z447,Z447⟩,⟨(R u71 Z1171 71),Z5039,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u122 122),(R Z5575 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2936 57),Z6356,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z606,(R Z4375 u93 93),Z606,Z606⟩,⟨(R u76 Z1430 76),(R (R Z5141 u84 84) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2320 u61 61),Z5680,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7335,(R u1 Z36 1)⟩,⟨(R u76 Z803 76),Z4580,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5305,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R u121 Z2547 121),Z5835,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3820,(R Z7691 u28 28),(R u71 Z318 71)⟩,⟨(R Z1072 u117 117),Z4932,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2042,(R Z5504 u117 117),Z2042,Z2042⟩,⟨(R u62 Z2781 62),Z6124,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4168 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1207,(R Z5070 u84 84),Z1207,Z1207⟩,⟨Z2238,(R Z5601 u102 102),Z2238,Z2238⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6456 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4408 u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 Z1515 62),(R Z5163 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),(R Z5710 u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z6940,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7384,(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R Z4636 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1845 99),Z5431,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 Z2620 52),(R Z5869 u117 117),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3868,(R Z7762 u28 28),(R u7 Z343 7)⟩,⟨Z1101,(R Z4977 u93 93),Z1101,Z1101⟩,⟨(R Z2081 u103 103),(R Z5525 u93 93),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u63 Z2833 63),Z6213,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4224,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5103 u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2269,Z5627,Z2269,Z2269⟩,⟨(R u121 Z3059 121),Z6608,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨(R u31 Z1614 31),(R Z5185 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2405,(R Z5740 u102 102),Z2405,Z2405⟩,⟨Z3417,(R Z6997 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,Z7474,(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,Z4687,Z938,Z938⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨(R u52 Z2672 52),Z5980,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R Z5006 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R (R Z5555 u93 93) u117 117),Z2136,Z2136⟩,⟨Z2888,Z6284,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z585 76),Z4332,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u31 Z1358 31),(R Z5122 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2285,(R Z5658 u102 102),Z2285,Z2285⟩,⟨(R u126 Z3198 126),Z6708,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4473,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5232 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨Z3469,Z7067,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7256 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),(R Z4547 u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1754,(R (R Z5264 u102 102) u117 117),Z1754,Z1754⟩,⟨Z2501,Z5808,Z2501,Z2501⟩⟩,⟨⟨(R Z298 u102 102),Z3760,(R Z7633 u28 28),(R Z298 u102 102)⟩,⟨(R u52 Z986 52),(R Z4911 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1949,Z5486,Z1949,Z1949⟩,⟨Z2732,(R Z6061 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4124 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1183,Z5048,Z1183,Z1183⟩,⟨Z2212,(R (R Z5581 u93 93) u117 117),Z2212,Z2212⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4383 u93 93),Z620,Z620⟩,⟨(R u76 Z1439 76),(R (R Z5145 u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,Z5691,Z2336,Z2336⟩,⟨Z3322,Z6875,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7340,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4603,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5418 u93 93),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u52 Z2572 52),Z5844,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3829,(R Z7696 u28 28),(R u71 Z325 71)⟩,⟨Z1076,Z4953,Z1076,Z1076⟩,⟨Z2053,(R Z5511 u93 93),Z2053,Z2053⟩,⟨(R u62 Z2789 62),Z6152,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4180 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1222,(R Z5090 u84 84),Z1222,Z1222⟩,⟨Z2245,(R Z5606 u102 102),Z2245,Z2245⟩,⟨Z3018,Z6492,Z3018,Z3018⟩⟩,⟨⟨Z655,(R Z4416 u93 93),Z655,Z655⟩,⟨(R u31 Z1555 31),(R Z5169 u84 84),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 Z2367 62),(R Z5714 u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,Z7391,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u26 26),Z4643,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u99 Z1851 99),Z5435,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2651 99),Z5898,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3876,Z7803,(R u71 Z363 71)⟩,⟨Z1106,Z4988,Z1106,Z1106⟩,⟨(R u57 Z2095 57),(R Z5530 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2839 63),Z6232,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z545 u67 67),Z4236,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1277 121),(R (R Z5108 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z5636,Z2273,Z2273⟩,⟨(R (R Z3118 u116 116) u122 122),Z6656,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z701 u94 94),Z4447,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5208 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2423,(R Z5745 u102 102),Z2423,Z2423⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3726,Z7485,(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,Z4699,Z943,Z943⟩,⟨Z1894,(R Z5458 u102 102),Z1894,Z1894⟩,⟨(R u52 Z2676 52),Z6000,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u1 Z405 1),Z4069,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5014,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2159,(R Z5561 u93 93),Z2159,Z2159⟩,⟨Z2908,Z6304,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z589 76),Z4343,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1376,(R (R Z5127 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2289,Z5664,Z2289,Z2289⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6776,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4485,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2477 u64 64),Z5772,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3475,Z7114,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7158,(R u1 Z5 1)⟩,⟨(R Z754 u95 95),Z4508,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1726,(R Z5247 u102 102),Z1726,Z1726⟩,⟨Z2485,(R Z5784 u117 117),Z2485,Z2485⟩⟩,⟨⟨Z263,Z3737,(R Z7512 u28 28),Z263⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4712 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5467,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u52 Z2681 52),Z6020,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5021,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2173,(R Z5567 u93 93),Z2173,Z2173⟩,⟨(R Z2925 u116 116),Z6329,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4356 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1392 u95 95),(R Z5132 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2306,Z5669,Z2306,Z2306⟩,⟨(R u126 Z3301 126),Z6807,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7295,(R u65 Z29 65)⟩,⟨Z794,Z4560,Z794,Z794⟩,⟨Z1762,Z5277,Z1762,Z1762⟩,⟨Z2506,Z5821,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z308 7),Z3799,(R Z7651 u28 28),(R u7 Z308 7)⟩,⟨Z1032,(R (R Z4917 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5495 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2743 u61 61),Z6089,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4144 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1196,(R (R Z5059 u84 84) u93 93),Z1196,Z1196⟩,⟨(R u99 Z2223 99),Z5589,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u121 Z2957 121),(R Z6412 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,(R Z4392 u93 93),Z629,Z629⟩,⟨(R u31 Z1458 31),(R Z5152 u84 84),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2346,(R Z5698 u117 117),Z2346,Z2346⟩,⟨Z3328,Z6912,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7356 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1832 52),(R Z5423 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5855,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3854,Z7727,(R u7 Z336 7)⟩,⟨Z1082,Z4964,Z1082,Z1082⟩,⟨Z2074,(R Z5516 u93 93),Z2074,Z2074⟩,⟨(R u126 Z2816 126),Z6176,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4200 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1230 u84 84),(R Z5095 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z5615,Z2254,Z2254⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6521,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z676,(R Z4428 u102 102),Z676,Z676⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5176 u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2386 126),(R Z5730 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6977,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z164,Z3692,Z7433,Z164⟩,⟨(R u90 Z908 90),Z4667,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1862,Z5440,Z1862,Z1862⟩,⟨(R u99 Z2659 99),Z5950,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z368 71),Z3881,Z7834,(R u71 Z368 71)⟩,⟨Z1115,Z4995,Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6252,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4313 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5113 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),Z5644,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6677,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4455 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u103 103) u127 127),Z5754,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3445,Z7033,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7183,(R u1 Z12 1)⟩,⟨Z772,(R Z4528 u102 102),Z772,Z772⟩,⟨Z1736,Z5256,Z1736,Z1736⟩,⟨Z2490,Z5796,Z2490,Z2490⟩⟩,⟨⟨Z269,Z3750,(R Z7578 u28 28),Z269⟩,⟨Z973,Z4724,Z973,Z973⟩,⟨Z1935,Z5475,Z1935,Z1935⟩,⟨(R u52 Z2685 52),Z6040,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4103,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5033,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R Z5572 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2929 u116 116),Z6340,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4369 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u90 Z1424 90),(R Z5136 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2316 u61 61),(R Z5676 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3305 126),Z6838,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R Z7322 u28 28),(R u65 Z33 65)⟩,⟨Z799,(R Z4575 u117 117),Z799,Z799⟩,⟨(R u99 Z1794 99),(R Z5299 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2535 121),Z5829,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3806,Z7678,(R u7 Z315 7)⟩,⟨Z1047,Z4924,Z1047,Z1047⟩,⟨Z2032,Z5500,Z2032,Z2032⟩,⟨(R u62 Z2774 62),Z6108,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4160 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1203,(R Z5065 u84 84),Z1203,Z1203⟩,⟨(R u99 Z2232 99),Z5596,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R Z4404 u93 93),Z647,Z647⟩,⟨(R u62 Z1504 62),(R Z5159 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2354 62),(R Z5703 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6928,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R Z7361 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4631,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R (R Z5427 u93 93) u117 117),Z1836,Z1836⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5863 u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z3861,(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨Z1097,(R Z4973 u93 93),Z1097,Z1097⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5521 u93 93) u102 102),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2828,Z6192,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z523 76),(R Z4212 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1234 u84 84),(R Z5099 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2266 u12 12),Z5623,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3047 121),(R Z6552 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,Z4436,Z680,Z680⟩,⟨Z1606,(R Z5181 u84 84),Z1606,Z1606⟩,⟨Z2401,(R Z5736 u102 102),Z2401,Z2401⟩,⟨Z3412,Z6986,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3710,(R Z7449 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z917,(R Z4680 u117 117),Z917,Z917⟩,⟨Z1874,Z5448,Z1874,Z1874⟩,⟨(R u52 Z2669 52),Z5968,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R Z1124 u94 94),(R Z5002 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5549 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2881,Z6273,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z581 76),Z4320,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,(R Z5118 u84 84),Z1341,Z1341⟩,⟨Z2282,Z5650,Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6692,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4463,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5227 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u103 103) u127 127),Z5759,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3455,Z7062,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R Z7238 u28 28),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R (R Z4539 u102 102) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,(R Z5261 u102 102),Z1746,Z1746⟩,⟨Z2497,Z5802,Z2497,Z2497⟩⟩,⟨⟨(R Z295 u102 102),Z3756,(R Z7593 u28 28),(R Z295 u102 102)⟩,⟨(R u52 Z980 52),(R Z4908 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1946,Z5483,Z1946,Z1946⟩,⟨Z2723,Z6056,Z2723,Z2723⟩⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R (R Z5577 u93 93) u117 117),Z2189,Z2189⟩,⟨(R u57 Z2937 57),Z6360,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z609,(R Z4376 u93 93),Z609,Z609⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5142 u84 84) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2321 u61 61),Z5688,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7337,(R u1 Z37 1)⟩,⟨Z804,Z4583,Z804,Z804⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5307 u117 117),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u121 Z2548 121),Z5838,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R Z7692 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4934,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2044,Z5506,Z2044,Z2044⟩,⟨(R u62 Z2783 62),Z6128,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4171 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨Z2242,(R Z5602 u102 102),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6472,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R Z4411 u93 93),Z652,Z652⟩,⟨(R u62 Z1516 62),(R Z5165 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2362 62),(R Z5711 u102 102),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,Z6942,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7385,(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4639,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1846 99),(R Z5432 u102 102),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 Z2622 52),Z5874,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3873,(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨Z1102,Z4983,Z1102,Z1102⟩,⟨Z2083,(R Z5526 u93 93),Z2083,Z2083⟩,⟨(R u63 Z2834 63),Z6216,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z532,Z4228,Z532,Z532⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5105 u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2270,(R Z5628 u117 117),Z2270,Z2270⟩,⟨(R u121 Z3060 121),Z6616,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z693,Z4441,Z693,Z693⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5187 u84 84) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R Z5741 u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,(R Z7000 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,Z7475,(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨Z1885,(R Z5454 u102 102),Z1885,Z1885⟩,⟨(R u52 Z2673 52),Z5984,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u1 Z401 1),Z4064,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1129,(R Z5007 u102 102),Z1129,Z1129⟩,⟨Z2147,(R Z5557 u93 93),Z2147,Z2147⟩,⟨(R u52 Z2890 52),Z6292,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u76 Z586 76),Z4336,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u31 Z1359 31),(R (R Z5123 u84 84) u117 117),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u76 Z2286 76),(R (R Z5659 u102 102) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),Z6761,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4475,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5233 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2463,Z5769,Z2463,Z2463⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7283,(R u65 Z21 65)⟩,⟨Z787,(R Z4548 u102 102),Z787,Z787⟩,⟨Z1758,(R Z5265 u102 102),Z1758,Z1758⟩,⟨Z2502,Z5809,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z302 7),Z3762,Z7637,(R u7 Z302 7)⟩,⟨(R u52 Z989 52),(R Z4913 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1950,Z5488,Z1950,Z1950⟩,⟨Z2735,Z6080,Z2735,Z2735⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4131 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨(R Z2215 u35 35),(R (R Z5582 u93 93) u117 117),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6400,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z621,(R Z4384 u93 93),Z621,Z621⟩,⟨(R u31 Z1449 31),(R (R Z5146 u84 84) u102 102),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2339,Z5693,Z2339,Z2339⟩,⟨Z3323,Z6897,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7342,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z4607 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5419 u93 93),Z1818,Z1818⟩,⟨(R u52 Z2576 52),(R Z5847 u117 117),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,Z7707,(R u71 Z330 71)⟩,⟨Z1077,(R Z4955 u102 102),Z1077,Z1077⟩,⟨Z2054,(R Z5512 u93 93),Z2054,Z2054⟩,⟨(R u62 Z2790 62),Z6156,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z493,(R Z4183 u84 84),Z493,Z493⟩,⟨Z1223,(R (R Z5091 u84 84) u102 102),Z1223,Z1223⟩,⟨Z2247,Z5610,Z2247,Z2247⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6496 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z657,Z4421,Z657,Z657⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5170 u84 84),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 Z2368 62),(R Z5715 u102 102),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,Z7394,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z895 90),Z4644,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u99 Z1853 99),Z5436,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2655 99),Z5906,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z364 71),Z3877,Z7804,(R u71 Z364 71)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R (R Z5532 u93 93) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2848,Z6236,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z573 76),(R Z4240 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u90 Z1316 90),(R (R Z5109 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2274,Z5638,Z2274,Z2274⟩,⟨(R (R Z3119 u116 116) u122 122),Z6660,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z702 u94 94),Z4448,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5209,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2428,(R (R Z5747 u102 102) u117 117),Z2428,Z2428⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,Z7490,(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z4700,Z958,Z958⟩,⟨Z1897,(R Z5459 u102 102),Z1897,Z1897⟩,⟨(R u52 Z2677 52),Z6008,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R (R Z5562 u93 93) u117 117),Z2161,Z2161⟩,⟨Z2913,Z6305,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z590 76),Z4344,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u95 95),(R Z5128 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2295,Z5665,Z2295,Z2295⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6793,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z740 71),Z4491,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨(R Z2478 u64 64),Z5774,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3488,Z7123,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7163,(R u1 Z6 1)⟩,⟨Z758,(R Z4516 u102 102),Z758,Z758⟩,⟨Z1729,Z5253,Z1729,Z1729⟩,⟨Z2487,Z5786,Z2487,Z2487⟩⟩,⟨⟨Z265,Z3738,Z7521,Z265⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4715 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨(R u52 Z2682 52),Z6028,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4092,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R (R Z5568 u93 93) u117 117),Z2177,Z2177⟩,⟨(R Z2926 u116 116),Z6332,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4360,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1393 u95 95),(R Z5133 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2308,Z5670,Z2308,Z2308⟩,⟨(R u126 Z3302 126),(R Z6808 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7297 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z795 76),Z4564,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1763 u102 102),Z5289,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2507,Z5823,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3801,Z7663,(R u7 Z309 7)⟩,⟨Z1034,(R Z4918 u84 84),Z1034,Z1034⟩,⟨(R u7 Z1993 7),Z5496,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2744 u61 61),Z6092,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z473,(R (R Z4148 u84 84) u102 102),Z473,Z473⟩,⟨Z1197,(R Z5060 u84 84),Z1197,Z1197⟩,⟨(R u99 Z2224 99),Z5591,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z632,(R Z4396 u93 93),Z632,Z632⟩,⟨(R u31 Z1459 31),(R Z5154 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2347,Z5699,Z2347,Z2347⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7357 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5424 u93 93),Z1833,Z1833⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5857 u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3858,Z7729,(R u7 Z337 7)⟩,⟨Z1086,(R Z4966 u93 93),Z1086,Z1086⟩,⟨Z2075,(R (R Z5517 u93 93) u117 117),Z2075,Z2075⟩,⟨Z2825,Z6180,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u12 12),Z4203,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1231 u84 84),(R Z5096 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2256,Z5617,Z2256,Z2256⟩,⟨(R u57 Z3032 57),Z6524,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z677,Z4431,Z677,Z677⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5178 u84 84),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 Z2390 126),(R Z5732 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6978,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3696,(R Z7434 u28 28),(R Z165 u12 12)⟩,⟨Z909,Z4668,Z909,Z909⟩,⟨(R Z1870 u116 116),Z5441,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2661 u116 116),Z5956,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3882,Z7845,(R u71 Z369 71)⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R (R Z5540 u93 93) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6256 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4315 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5115 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2279,Z5645,Z2279,Z2279⟩,⟨(R u62 Z3191 62),Z6680,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4456 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5220,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2449 u103 103),Z5755,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3446,Z7048,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3522,(R Z7192 u28 28),(R u1 Z13 1)⟩,⟨Z773,(R Z4531 u102 102),Z773,Z773⟩,⟨Z1738,(R Z5258 u102 102),Z1738,Z1738⟩,⟨Z2491,(R Z5798 u117 117),Z2491,Z2491⟩⟩,⟨⟨Z270,Z3752,(R Z7589 u28 28),Z270⟩,⟨(R u52 Z974 52),(R Z4904 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1936,Z5478,Z1936,Z1936⟩,⟨(R u52 Z2686 52),Z6041,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z436,Z4104,Z436,Z436⟩,⟨(R u71 Z1165 71),Z5034,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u122 122),(R (R Z5573 u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2930 u116 116),Z6348,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z599,(R Z4371 u93 93),Z599,Z599⟩,⟨(R u76 Z1426 76),(R (R Z5138 u84 84) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2318 u61 61),Z5677,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3306 126),(R Z6840 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3609,Z7332,(R (R u65 Z34 65) u67 67)⟩,⟨Z800,(R Z4576 u117 117),Z800,Z800⟩,⟨(R u99 Z1799 99),(R Z5303 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2541 121),(R Z5832 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3808,Z7681,(R u7 Z316 7)⟩,⟨Z1049,Z4929,Z1049,Z1049⟩,⟨Z2038,Z5501,Z2038,Z2038⟩,⟨(R u62 Z2777 62),Z6112,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4163 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1205,(R Z5068 u84 84),Z1205,Z1205⟩,⟨(R u99 Z2233 99),(R Z5598 u102 102),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4405 u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 Z1509 62),(R Z5160 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),Z5705,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z6931,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7371,(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4632,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1837 52),(R Z5428 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2613,(R Z5864 u117 117),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3863,(R Z7759 u28 28),(R u7 Z341 7)⟩,⟨Z1098,(R (R Z4975 u93 93) u117 117),Z1098,Z1098⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5523 u93 93),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2829,(R Z6196 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z525 76),Z4216,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1235,(R Z5100 u84 84),Z1235,Z1235⟩,⟨(R Z2267 u12 12),Z5625,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3048 121),(R Z6560 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,Z4437,Z683,Z683⟩,⟨(R u31 Z1608 31),(R (R Z5183 u84 84) u117 117),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2402,(R Z5738 u102 102),Z2402,Z2402⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3713,(R Z7452 u28 28),Z194⟩,⟨Z919,Z4683,Z919,Z919⟩,⟨Z1876,Z5449,Z1876,Z1876⟩,⟨(R u52 Z2670 52),Z5972,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3914,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z5004 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5551 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z2884 52),Z6276,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z582 76),Z4324,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u31 Z1352 31),(R Z5119 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u76 Z2283 76),(R Z5653 u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3195 126),Z6700,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4464,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u65 Z1694 65),(R Z5229 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5761,Z2454,Z2454⟩,⟨Z3456,Z7063,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3533,(R Z7251 u28 28),(R u1 Z17 1)⟩,⟨Z782,(R (R Z4540 u102 102) u117 117),Z782,Z782⟩,⟨Z1752,(R Z5262 u102 102),Z1752,Z1752⟩,⟨Z2498,Z5804,Z2498,Z2498⟩⟩,⟨⟨(R Z296 u102 102),Z3757,(R Z7594 u28 28),(R Z296 u102 102)⟩,⟨Z982,(R Z4909 u84 84),Z982,Z982⟩,⟨Z1947,(R Z5484 u117 117),Z1947,Z1947⟩,⟨Z2729,Z6057,Z2729,Z2729⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4115,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1177 u95 95),Z5044,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2196,(R Z5578 u93 93),Z2196,Z2196⟩,⟨(R u57 Z2940 57),(R Z6364 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,(R (R Z4379 u93 93) u102 102),Z615,Z615⟩,⟨(R u90 Z1433 90),(R (R Z5143 u84 84) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2332,(R Z5689 u117 117),Z2332,Z2332⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7338,(R u1 Z38 1)⟩,⟨Z808,Z4584,Z808,Z808⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5308 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2556 u117 117),Z5840,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z3824,(R Z7693 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4935,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2047,(R Z5509 u93 93),Z2047,Z2047⟩,⟨(R u62 Z2786 62),Z6148,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4172 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1212,(R (R Z5088 u84 84) u93 93),Z1212,Z1212⟩,⟨Z2243,(R Z5603 u102 102),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6476,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,(R Z4412 u93 93),Z653,Z653⟩,⟨(R u62 Z1520 62),(R Z5166 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),(R Z5712 u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,Z7388,(R u65 Z71 65)⟩,⟨Z864,Z4640,Z864,Z864⟩,⟨(R u99 Z1848 99),Z5433,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2626,Z5878,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z361 71),Z3874,(R Z7765 u28 28),(R u71 Z361 71)⟩,⟨Z1103,Z4985,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z5527 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2836 63),Z6220,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z535,Z4232,Z535,Z535⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5106 u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2271,Z5629,Z2271,Z2271⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨Z696,Z4443,Z696,Z696⟩,⟨Z1649,(R (R Z5188 u84 84) u117 117),Z1649,Z1649⟩,⟨(R u63 Z2413 63),(R (R Z5743 u102 102) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3424,Z7012,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,Z7479,(R u7 (R u1 Z207 1) 7)⟩,⟨Z941,(R Z4695 u117 117),Z941,Z941⟩,⟨Z1888,(R Z5456 u102 102),Z1888,Z1888⟩,⟨(R u52 Z2674 52),Z5988,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4067 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1132 7),(R Z5009 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z5559 u93 93),Z2151,Z2151⟩,⟨(R u52 Z2897 52),Z6296,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z587 76),Z4337,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u31 Z1360 31),(R Z5124 u84 84),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u76 Z2287 76),(R Z5661 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),Z6767,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4477,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5236 u102 102),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2472,(R Z5770 u117 117),Z2472,Z2472⟩,⟨Z3471,Z7078,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7284,(R u65 Z22 65)⟩,⟨Z788,Z4556,Z788,Z788⟩,⟨(R Z1759 u102 102),(R Z5266 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2503,(R Z5812 u117 117),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z303 7),Z3763,(R Z7646 u28 28),(R u7 Z303 7)⟩,⟨Z1023,(R Z4914 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5490 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2738,Z6081,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z467 76),(R Z4132 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1191,(R Z5052 u117 117),Z1191,Z1191⟩,⟨(R u99 Z2217 99),(R Z5584 u93 93),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z623,(R Z4387 u93 93),Z623,Z623⟩,⟨(R u31 Z1450 31),(R Z5148 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2342,(R Z5694 u117 117),Z2342,Z2342⟩,⟨Z3324,Z6901,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7343 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z4608 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R (R Z5420 u93 93) u102 102),Z1829,Z1829⟩,⟨Z2585,(R Z5848 u117 117),Z2585,Z2585⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z3833,Z7711,(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨Z1078,Z4958,Z1078,Z1078⟩,⟨Z2055,(R Z5513 u93 93),Z2055,Z2055⟩,⟨(R u62 Z2792 62),Z6160,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4184 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1224,(R Z5092 u84 84),Z1224,Z1224⟩,⟨Z2248,Z5611,Z2248,Z2248⟩,⟨(R u57 Z3021 57),Z6512,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z660,Z4423,Z660,Z660⟩,⟨(R u31 Z1558 31),(R Z5172 u84 84),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 Z2377 126),(R Z5725 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z6971,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3689,(R Z7413 u28 28),Z141⟩,⟨Z897,Z4655,Z897,Z897⟩,⟨Z1855,Z5437,Z1855,Z1855⟩,⟨(R u99 Z2656 99),Z5910,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z365 71),Z3878,Z7805,(R u71 Z365 71)⟩,⟨Z1109,(R Z4991 u102 102),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R (R Z5534 u93 93) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2858,Z6240,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z574 76),Z4244,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u90 Z1322 90),(R (R Z5110 u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u76 Z2275 76),Z5640,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3120 u122 122),Z6661,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z703 u94 94),Z4451,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5211 u102 102),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2431,(R (R Z5748 u102 102) u117 117),Z2431,Z2431⟩,⟨Z3430,Z7026,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3732,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z4703,Z961,Z961⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5461 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u52 Z2678 52),Z6012,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4072,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,(R Z5563 u93 93),Z2162,Z2162⟩,⟨Z2914,Z6308,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z591 76),Z4348,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1389 u95 95),(R Z5129 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2297,Z5666,Z2297,Z2297⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6795,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z742 71),Z4495,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,(R Z5243 u117 117),Z1713,Z1713⟩,⟨(R Z2480 u64 64),Z5776,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3489,Z7127,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39808 ok39808)
