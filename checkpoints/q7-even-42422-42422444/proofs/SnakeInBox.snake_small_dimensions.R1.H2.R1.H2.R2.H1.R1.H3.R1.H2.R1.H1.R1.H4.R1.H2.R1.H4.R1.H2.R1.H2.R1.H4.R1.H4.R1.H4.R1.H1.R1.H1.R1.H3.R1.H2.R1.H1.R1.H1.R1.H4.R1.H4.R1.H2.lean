import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s24874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900818891721736244) (lf 90117) (lf 90117)) (node (lf 15637815463) (lf 918844287360761910) (lf 15637815463) (lf 15637815463)) (node (lf 6510223439) (lf 765703202024013862) (lf 6510223439) (lf 6510223439)) (lf 3162391)) (node (node (lf 774698310208405636) (lf 837768490630152220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 954875284074168384) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3195211)) (node (node (lf 117108257235077) (lf 900818893063913524) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 9150621005030519259220) (lf 855786745484361882) (lf 855786745484361882)) (lf 1153045214430625952) (lf 100059182235655)) (node (node (lf 10805829783) (lf 8043600170231632674868) (lf 10805829783) (lf 10805829783)) (node (lf 126458200129730) (lf 1071933684510818316) (lf 126458200129730) (lf 126458200129730)) (lf 1728691) (lf 1008911876090232839))) (node (node (node (lf 873787397950750852) (lf 112162669527098) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102815948431523) (lf 954863185017077814) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 1044931877553242160) (lf 1728595) (lf 1728595)) (lf 3178785)) (node (node (lf 1695883) (lf 1116992771199516700) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 9150593972437638709312) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305051) (lf 3359067)) (node (node (lf 819742003801809042) (lf 112162669690938) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106115691405487) (lf 7010429355525432049672) (lf 106115691405487) (lf 106115691405487)) (lf 16040911015) (lf 116559775957003)) (node (node (lf 10625756967207516225564) (lf 8265006135112823734324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15638077641) (lf 8781505944386189901844) (lf 15638077641) (lf 15638077641)) (lf 16577781943) (lf 126457528541286))) (node (node (node (lf 13221601413) (lf 981894680130830408) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 7822320309438543102010) (lf 846771849111306380) (lf 846771849111306380)) (lf 1531272257522516036) (lf 3211569)) (node (node (lf 10805715085) (lf 105561572507676) (lf 10805715085) (lf 10805715085)) (node (lf 12282290327) (lf 963880279876485192) (lf 12282290327) (lf 12282290327)) (lf 69825364451407) (lf 3285391)) (node (node (lf 50031738724379) (lf 1117002670294368328) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1044909887320686600) (lf 1597507) (lf 1597507)) (lf 16712016073) (lf 981883680853491723)) (node (node (lf 11476967587) (lf 8043735278220454035508) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 8191210135125922136086) (lf 14698537163) (lf 14698537163)) (lf 1720444884563509310) (lf 1117015860944044043))) (node (node (node (lf 13490135177) (lf 116558434123860) (lf 13490135177) (lf 13490135177)) (node (lf 16040468655) (lf 954865384040333370) (lf 16040468655) (lf 16040468655)) (lf 16577716439) (lf 3506491)) (node (node (lf 12013707411) (lf 981902372551442460) (lf 12013707411) (lf 12013707411)) (node (lf 2040001) (lf 1117012568046501978) (lf 2040001) (lf 2040001)) (lf 1004422578034032798) (lf 3359103)) (node (node (lf 1279039888305635348) (lf 1008923975818674262) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747322053) (lf 675616915825278988) (lf 117111747322053) (lf 117111747322053)) (lf 909361) (lf 1116992771199516683)) (node (node (lf 12148121765) (lf 7379535399074901999670) (lf 12148121765) (lf 12148121765)) (node (lf 7449747535) (lf 882790195266093082) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 126454038577180)))) (node (node (node (node (lf 155659) (lf 981883685014552628) (lf 155659) (lf 155659)) (node (lf 15637815461) (lf 8486403093894271664182) (lf 15637815461) (lf 15637815461)) (node (lf 123709085573325) (lf 792726998811541546) (lf 123709085573325) (lf 123709085573325)) (lf 3293463)) (node (node (lf 647185) (lf 954862082686615580) (lf 647185) (lf 647185)) (node (lf 12148170915) (lf 1117004870659801152) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275530) (lf 3211601)) (node (node (lf 954862087049461892) (lf 981883686356729908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559213) (lf 9150621006130030886998) (lf 12953559213) (lf 12953559213)) (lf 1900708) (lf 109960491499548)) (node (node (lf 12819095707) (lf 7084387492795500675124) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 7010456383720266088468) (lf 57729796874309) (lf 57729796874309)) (lf 8121147495) (lf 1116998270033264704))) (node (node (node (lf 2483101701) (lf 1008908581313708090) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 9150593966940080570422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 999903577189843006) (lf 14430150867) (lf 14430150867)) (lf 3195173)) (node (node (lf 927837191354318986) (lf 112162668757020) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846776247694688404) (lf 981896882375311432) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101305037) (lf 3539291)) (node (node (lf 88520954929301) (lf 1008908582655885370) (lf 88520954929301) (lf 88520954929301)) (node (lf 864796144299327646) (lf 720650713075810312) (lf 864796144299327646) (lf 864796144299327646)) (lf 8121032807) (lf 126455380754443)) (node (node (lf 123708011454617) (lf 918844287226544180) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455598217) (lf 8781587009179482718228) (lf 114912455598217) (lf 114912455598217)) (lf 206716307161192) (lf 1035944469373550603))) (node (node (node (lf 7231862348606289805445) (lf 109961364357192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 9150485882748046737466) (lf 3288719399) (lf 3288719399)) (lf 117112149942421) (lf 3375413)) (node (node (lf 11879456905) (lf 1035937872303685660) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 981894678385999944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 105785658223678075989245982) (lf 3424627)) (node (node (lf 85232590957989897410068490) (lf 119860459044954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1614019) (lf 6051198665889813790732) (lf 1614019) (lf 1614019)) (lf 15973564586) (lf 1035926877187244043)) (node (node (lf 12013887651) (lf 9150548929844295155764) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 999881586957287446) (lf 114912724082829) (lf 114912724082829)) (lf 17248821441) (lf 126452293746699))) (node (node (node (lf 221195) (lf 119856969007194) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 981886981804605498) (lf 12819226791) (lf 12819226791)) (lf 1108007568553951382) (lf 3277119)) (node (node (lf 14161207443) (lf 1035947767908483100) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1117019165116268646) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3506559)) (node (node (lf 1302559) (lf 1008926174841929818) (lf 1302559) (lf 1302559)) (node (lf 13490495621) (lf 7010483400919983849484) (lf 13490495621) (lf 13490495621)) (lf 860241) (lf 900822189384204346)) (node (node (lf 56628540203047) (lf 8264979114614571089974) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 1071941381092212762) (lf 14027448523) (lf 14027448523)) (lf 3293449) (lf 100067102097462)))) (node (node (node (node (lf 1204357) (lf 98966248079412) (lf 1204357) (lf 1204357)) (node (lf 1908913) (lf 981896881167351862) (lf 1908913) (lf 1908913)) (node (lf 123709085556881) (lf 936842186887659562) (lf 123709085556881) (lf 123709085556881)) (lf 3244315)) (node (node (lf 647199) (lf 98964502642716) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 8486457142587358347328) (lf 12282388627) (lf 12282388627)) (lf 122610245066907) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 900819992575541302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956091) (lf 9150621008329054142554) (lf 69823350956091) (lf 69823350956091)) (lf 1892455) (lf 136347495137291)) (node (node (lf 14966841503) (lf 8043618184630142189620) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 738671708655091732) (lf 57729259970569) (lf 57729259970569)) (lf 8523800663) (lf 1117002668079775816))) (node (node (node (lf 4630618117) (lf 112163072180288) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 7379562422871689527354) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 999910174259609674) (lf 14698602707) (lf 14698602707)) (lf 3227943)) (node (node (lf 3288473613) (lf 1116994970222805020) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 7896161336625625464904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690034767) (lf 3318163)) (node (node (lf 10268893321) (lf 963875884916981824) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 792708307113869320) (lf 1581121) (lf 1581121)) (lf 16712016103) (lf 819754091852234763)) (node (node (lf 1008911880453079184) (lf 8486403092794760036404) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1486230763019452426) (lf 693636811892932630) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 140754200477928) (lf 1117010363385823243))) (node (node (node (lf 1122313) (lf 123158993764448) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 981896881435787322) (lf 4228243499) (lf 4228243499)) (lf 117112082825364) (lf 3522869)) (node (node (lf 14027202705) (lf 126457528238108) (lf 14027202705) (lf 14027202705)) (node (lf 1581239) (lf 1117002667207360584) (lf 1581239) (lf 1581239)) (lf 123710025162959) (lf 3424633)) (node (node (lf 981871590588432522) (lf 13691617406) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1728707) (lf 7010429357724455305228) (lf 1728707) (lf 1728707)) (lf 8523735087) (lf 98964502642699)) (node (node (lf 160531180961796) (lf 981883683269722164) (lf 160531180961796) (lf 160531180961796)) (node (lf 990906280989769924) (lf 720660608680460314) (lf 990906280989769924) (lf 990906280989769924)) (lf 3195139) (lf 100065759117340))) (node (node (node (lf 1269899) (lf 98967589650460) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1116994970625966138) (lf 1450033) (lf 1450033)) (lf 53332287348809) (lf 3440961)) (node (node (lf 1220629) (lf 1117015860944044060) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 9150548947436481200212) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1585320401457250336) (lf 102264783069242)) (node (node (lf 6375612447) (lf 1117019162968784998) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 765688908372852748) (lf 14295801989) (lf 14295801989)) (lf 974947) (lf 981886979388424203)) (node (node (lf 88859811120685952352403462) (lf 7379562420672666271798) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 792721501253402656) (lf 1695947) (lf 1695947)) (lf 3244301) (lf 13691617432)))) (node (node (node (node (lf 1597579) (lf 954863186761908278) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 112162400878646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 941365585509941392) (lf 882802289893998640) (lf 941365585509941392) (lf 941365585509941392)) (lf 3391773)) (node (node (lf 1302673) (lf 112162400288796) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 8265123235300205346880) (lf 1482805) (lf 1482805)) (lf 999920078253867162) (lf 3359063)) (node (node (lf 118207768879251) (lf 1008906383632629814) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576148527) (lf 1117019159881777254) (lf 34638576148527) (lf 34638576148527)) (lf 16040927463) (lf 102266124582923)) (node (node (lf 53328528777233) (lf 7379562419573154644020) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101532535098593321028) (lf 7674638249566820237332) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 16712130791) (lf 117661435084811))) (node (node (node (lf 11074084997) (lf 105563317846080) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 8265006138411358617658) (lf 103915460010125) (lf 103915460010125)) (lf 14698569875) (lf 3195179)) (node (node (lf 5435957257) (lf 954868679756480540) (lf 5435957257) (lf 5435957257)) (node (lf 12282388631) (lf 9150539933640156676168) (lf 12282388631) (lf 12282388631)) (lf 69825498701903) (lf 3490145)) (node (node (lf 720660063086346376) (lf 954873083708735560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047604256) (lf 882780299661443080) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16712016103) (lf 864790093830291508)) (node (node (lf 2885984291) (lf 1008918478797406260) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 747680007421476886) (lf 13893214411) (lf 13893214411)) (lf 17181671612) (lf 1035947767908483083))) (node (node (node (lf 1188989884648439812) (lf 981901277200597076) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449600047) (lf 7896161328929044070458) (lf 7449600047) (lf 7449600047)) (lf 52232775720983) (lf 3522871)) (node (node (lf 1812111379) (lf 981901273039798300) (lf 1812111379) (lf 1812111379)) (node (lf 16711606425) (lf 116561923784788) (lf 16711606425) (lf 16711606425)) (lf 1008928926708973774) (lf 3539321)) (node (node (lf 18143888236565) (lf 1035944474071318612) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495683) (lf 666609716570521612) (lf 13490495683) (lf 13490495683)) (lf 16040911023) (lf 900819990360948790)) (node (node (lf 11611185285) (lf 9150620987438333214772) (lf 11611185285) (lf 11611185285)) (node (lf 990906280989720716) (lf 792718202718519322) (lf 990906280989720716) (lf 990906280989720716)) (lf 3449251) (lf 13691453468))) (node (node (node (lf 9887580933094851559428) (lf 119858310889500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769429) (lf 3178821)) (node (node (lf 46732801187861) (lf 136347898544156) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 9150566961834990714964) (lf 105015911211163) (lf 105015911211163)) (lf 1013431976714698912) (lf 136349643374603)) (node (node (lf 4228112407) (lf 7084369478396991160372) (lf 4228112407) (lf 4228112407)) (node (lf 14430101699) (lf 909804096448970764) (lf 14430101699) (lf 14430101699)) (lf 679987) (lf 102263037575179)) (node (node (lf 1035927981531652258) (lf 8265006136212335362102) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1958095) (lf 792723700276658212) (lf 1958095) (lf 1958095)) (lf 3244303) (lf 136350985814136))))) (node (node (node (node (node (lf 155653) (lf 112162266873908) (lf 155653) (lf 155653)) (node (lf 1368201) (lf 7822320307239519846454) (lf 1368201) (lf 1368201)) (node (lf 6510223433) (lf 909818390100131878) (lf 6510223433) (lf 6510223433)) (lf 3211543)) (node (node (lf 918813498284261508) (lf 864790088797028380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 981896881838440512) (lf 3959857203) (lf 3959857203)) (lf 52232909905995) (lf 3244363)) (node (node (lf 117110136283269) (lf 112162267037748) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559227) (lf 1117009264277127252) (lf 12953559227) (lf 12953559227)) (lf 6913024035) (lf 100059182235659)) (node (node (lf 12819112095) (lf 8264961099116549947444) (lf 12819112095) (lf 12819112095)) (node (lf 126458200178888) (lf 7010438369321756573716) (lf 126458200178888) (lf 126458200178888)) (lf 16510501042) (lf 1008911878976176192))) (node (node (node (lf 1089541) (lf 954865385785163834) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 8265123229802647207990) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 882809986475393086) (lf 5839167571) (lf 5839167571)) (lf 3211553)) (node (node (lf 1433759) (lf 100064014286876) (lf 1433759) (lf 1433759)) (node (lf 169328347742228) (lf 9150620994035402981440) (lf 169328347742228) (lf 169328347742228)) (lf 14832853205) (lf 3391835)) (node (node (lf 963857191877664914) (lf 954865387127341114) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115691405471) (lf 666607517547266056) (lf 106115691405471) (lf 106115691405471)) (lf 16577781927) (lf 117659287601163)) (node (node (lf 10625756967207516225552) (lf 8486367063997741006900) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399305) (lf 882786896731209748) (lf 14027399305) (lf 14027399305)) (lf 16577650871) (lf 136353133035531))) (node (node (node (lf 11074183301) (lf 1008916277895102536) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 7896107285733515526202) (lf 846773498580074636) (lf 846773498580074636)) (lf 1531272257522515988) (lf 3244337)) (node (node (lf 11879456909) (lf 112163608395804) (lf 11879456909) (lf 11879456909)) (node (lf 16577388711) (lf 8265123239698251857992) (lf 16577388711) (lf 16577388711)) (lf 69825364451359) (lf 3309935)) (node (node (lf 50031738740763) (lf 109962706534472) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 16040681643) (lf 981883684142137396)) (node (node (lf 12013838499) (lf 8265096207105371308084) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 882787996242837526) (lf 14698504387) (lf 14698504387)) (lf 1720444884026638398) (lf 1117015862219309152))) (node (node (node (lf 900803498022609028) (lf 1117010365533585494) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452199) (lf 8043744288718243676218) (lf 11745452199) (lf 11745452199)) (lf 14967038103) (lf 3522875)) (node (node (lf 14161191059) (lf 1008923970718318620) (lf 14161191059) (lf 14161191059)) (node (lf 16711688345) (lf 119860458668122) (lf 16711688345) (lf 16711688345)) (lf 1843297) (lf 3383707)) (node (node (lf 1279039888305635340) (lf 1035945573582946390) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13758963909) (lf 6272586616372495335436) (lf 13758963909) (lf 13758963909)) (lf 7449944145) (lf 100064014286859)) (node (node (lf 11611185285) (lf 918836590779252790) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 909811793030365210) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 136349643374620)))) (node (node (node (node (lf 286731) (lf 1008905282778824756) (lf 286731) (lf 286731)) (node (lf 1351817) (lf 9150485880549023481910) (lf 1351817) (lf 1351817)) (node (lf 123709085573321) (lf 855777393594843178) (lf 123709085573321) (lf 123709085573321)) (lf 3326231)) (node (node (lf 253963) (lf 981883680853491740) (lf 253963) (lf 253963)) (node (lf 12148170899) (lf 112163071967296) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275482) (lf 3244369)) (node (node (lf 954862087250813060) (lf 1008905284121002036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058221) (lf 1035945570495938646) (lf 12685058221) (lf 12685058221)) (lf 15570862244) (lf 13690437643)) (node (node (lf 14966579355) (lf 7379535397975390371892) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 693635712381304852) (lf 44535120437257) (lf 44535120437257)) (lf 8121147479) (lf 105561572507659))) (node (node (node (lf 4630585349) (lf 1035930179077980218) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1008906380545622070) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1044939574134636606) (lf 14698586323) (lf 14698586323)) (lf 3227941)) (node (node (lf 1187857) (lf 954865381221548060) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1035940077903855688) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3162463)) (node (node (lf 10268893333) (lf 1116994973712973882) (lf 10268893333) (lf 10268893333)) (node (lf 864796144299262110) (lf 738665111585325064) (lf 864796144299262110) (lf 864796144299262110)) (lf 7047274569) (lf 136350985551883)) (node (node (lf 864779649745617040) (lf 7822320306140008218676) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035209) (lf 999880487445659668) (lf 128107132035209) (lf 128107132035209)) (lf 206716307161176) (lf 1117009263874179083))) (node (node (node (lf 73735) (lf 116561923997780) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 900822188511789114) (lf 4228259887) (lf 4228259887)) (lf 121510330671253) (lf 3391797)) (node (node (lf 14026940553) (lf 1117002666804314140) (lf 14026940553) (lf 14026940553)) (node (lf 1499317) (lf 9150593976835685220424) (lf 1499317) (lf 1499317)) (lf 123710025195735) (lf 3252619)) (node (node (lf 120407194820755) (lf 123158993928288) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 1654954) (lf 1116991671687872519)) (node (node (lf 801734203301724323) (lf 8265123228703135580212) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 112713566560397) (lf 1044917583902081046) (lf 112713566560397) (lf 112713566560397)) (lf 141303889002688) (lf 136347898544139))) (node (node (node (lf 352267) (lf 1117015863091724384) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 9150593969139103825978) (lf 16040452263) (lf 16040452263)) (lf 53332287348821) (lf 3350935)) (node (node (lf 12013756563) (lf 1117012562409111580) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 126457528434790) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3539327)) (node (node (lf 2214846491) (lf 1117012565899018330) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 720652912099065868) (lf 14295867589) (lf 14295867589)) (lf 860209) (lf 112162668757003)) (node (node (lf 10846928735012479320070) (lf 8486340043499488362550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712335) (lf 738678305724858400) (lf 1712335) (lf 1712335)) (lf 3326217) (lf 102266125353018)))) (node (node (node (node (lf 1597573) (lf 837769596450062390) (lf 1597573) (lf 1597573)) (node (lf 1908873) (lf 1008918478931623990) (lf 1908873) (lf 1908873)) (node (lf 123709085524113) (lf 999892582073565226) (lf 123709085524113) (lf 123709085524113)) (lf 3277083)) (node (node (lf 647215) (lf 837769590141796380) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (lf 122610245001371) (lf 3424597)) (node (node (lf 10256777044238822162438) (lf 112162401255478) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356211759) (lf 1117012562812010586) (lf 35738356211759) (lf 35738356211759)) (lf 61029942616103) (lf 136348770959388)) (node (node (lf 1318945) (lf 8264979113515059462196) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 747678907909849108) (lf 48933703852041) (lf 48933703852041)) (lf 8523800631) (lf 109959619084299))) (node (node (node (lf 2483200005) (lf 954868684320047168) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 918839889582620730) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1071967769371279434) (lf 14430134467) (lf 14430134467)) (lf 3260711)) (node (node (lf 5435957261) (lf 102263037575196) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 8043735289215570313288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701915) (lf 3342687)) (node (node (lf 10805780629) (lf 981890283426496576) (lf 10805780629) (lf 10805780629)) (node (lf 35738356162593) (lf 8781442887394336833544) (lf 35738356162593) (lf 35738356162593)) (lf 15638257865) (lf 837768490630152203)) (node (node (lf 1008911880453030032) (lf 9150485879449511854132) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1486237360290619402) (lf 8191048005539336503318) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2105565) (lf 117656200593419))) (node (node (node (lf 1188959098322862084) (lf 126457528647782) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 1008918479200059450) (lf 7449468971) (lf 7449468971)) (lf 990909030104334484) (lf 3359031)) (node (node (lf 7674638256168252833928) (lf 136353133035548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688375) (lf 981901280690258004) (lf 16711688375) (lf 16711688375)) (lf 123710025162911) (lf 3449251)) (node (node (lf 981886983952621706) (lf 963886880033259604) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 7231790286609372577804) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 837769590141796359)) (node (node (lf 11611185315) (lf 8486511179185817124916) (lf 11611185315) (lf 11611185315)) (node (lf 936861435992506508) (lf 738675007189975066) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260675) (lf 102264782405660))) (node (node (node (lf 1400971) (lf 100067101294620) (lf 1400971) (lf 1400971)) (node (lf 1369129474381430800) (lf 918844288031850560) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 66526963769431) (lf 3506497)) (node (node (lf 46731190509587) (lf 123153758814236) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414162721943142426) (lf 963886876946251860) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1585320401054597152) (lf 109961364463688)) (node (node (lf 2080595991) (lf 126455380951142) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 792710506137124876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974931) (lf 1035930175722176523)) (node (node (lf 12282290339) (lf 918839889314185270) (lf 12282290339) (lf 12282290339)) (node (lf 14966972619) (lf 855771896036704288) (lf 14966972619) (lf 14966972619)) (lf 3326221) (lf 116559776514132)))) (node (node (node (node (lf 1335443) (lf 100065759707190) (lf 1335443) (lf 1335443)) (node (lf 1342097980609806346) (lf 8043735279319965663286) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1008921229322190992) (lf 909823887658270768) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440925)) (node (node (lf 1433745) (lf 954863182198259740) (lf 1433745) (lf 1433745)) (node (lf 29140480991253) (lf 9150566950839874437184) (lf 29140480991253) (lf 29140480991253)) (lf 999920078253801626) (lf 3424599)) (node (node (lf 118208171548823) (lf 1116992774689718326) (lf 118208171548823) (lf 118208171548823)) (node (lf 69823216705591) (lf 5460866824533992112136) (lf 69823216705591) (lf 69823216705591)) (lf 16577798375) (lf 105564659515403)) (node (node (lf 53330676293661) (lf 918839889179967540) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 792714904183635988) (lf 14027399365) (lf 14027399365)) (lf 16712130775) (lf 119860458373131))) (node (node (node (lf 13221568645) (lf 112163609051208) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123812) (lf 8486367067296275890234) (lf 846773498580123812) (lf 846773498580123812)) (lf 8043744303020015894674) (lf 3244331)) (node (node (lf 3288604689) (lf 981890277923356700) (lf 3288604689) (lf 3288604689)) (node (lf 12819292327) (lf 954873080621727816) (lf 12819292327) (lf 12819292327)) (lf 69825498701855) (lf 3514795)) (node (node (lf 1269787) (lf 963880282963492936) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 909801897425715208) (lf 175926222913568) (lf 175926222913568)) (lf 16712016073) (lf 112162266054667)) (node (node (lf 2886000675) (lf 1035940076561678388) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 765694405930991638) (lf 120410282221763) (lf 120410282221763)) (lf 69826438225983) (lf 1117012562409111563))) (node (node (node (lf 1188989885118226438) (lf 1008922874964869204) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879702699) (lf 8043735281518988918842) (lf 11879702699) (lf 11879702699)) (lf 12618104422856315822162) (lf 3359035)) (node (node (lf 1812127763) (lf 1008922871206674460) (lf 1812127763) (lf 1812127763)) (node (lf 1581237) (lf 1117010369023246422) (lf 1581237) (lf 1581237)) (lf 1008928926708973726) (lf 3187075)) (node (node (lf 18143888236557) (lf 1117009267364134996) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 8191020978444014092300) (lf 117111747289283) (lf 117111747289283)) (lf 131407076245678) (lf 112162400288779)) (node (node (lf 1417381) (lf 1035926878798266420) (lf 1417381) (lf 1417381)) (node (lf 1695823) (lf 7231979445490303877146) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 116558433779740))) (node (node (node (lf 9887580933094851559428) (lf 126455380754460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 8486403099391829803072) (lf 12953460881) (lf 12953460881)) (lf 66526426865737) (lf 3227973)) (node (node (lf 46732801122309) (lf 819754099771097140) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844221098) (lf 981901275455766612) (lf 855787295844221098) (lf 855787295844221098)) (lf 1153045214564941984) (lf 136349643530360)) (node (node (lf 6375596055) (lf 7379517383576880857140) (lf 6375596055) (lf 6375596055)) (node (lf 15503909059) (lf 936825694213242892) (lf 15503909059) (lf 15503909059)) (lf 1666396739890462770) (lf 900825487919087680)) (node (node (lf 1368229) (lf 8486367065097252634678) (lf 1368229) (lf 1368229)) (node (lf 16040845519) (lf 855774095059959844) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 11543969918))))) (node (node (node (node (node (lf 286725) (lf 954862087250280500) (lf 286725) (lf 286725)) (node (lf 1908903) (lf 8043681236124437119030) (lf 1908903) (lf 1908903)) (node (lf 12396644407632502259728) (lf 999890383050309670) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927)) (node (node (lf 918828891447050372) (lf 900818886352863260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 1008918479602712640) (lf 3959873587) (lf 3959873587)) (lf 52232909905947) (lf 3342667)) (node (node (lf 810731505810817156) (lf 954862088592457780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107373) (lf 9150593984532266614870) (lf 12685107373) (lf 12685107373)) (lf 15637979301) (lf 102258473926667)) (node (node (lf 14966595743) (lf 9150404814656219037748) (lf 14966595743) (lf 14966595743)) (node (lf 126458200178882) (lf 675621313871790100) (lf 126458200178882) (lf 126458200178882)) (lf 2023543) (lf 1035933474257109003))) (node (node (node (lf 872488965) (lf 963872585039921210) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 9150566945342316298294) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 909831584239665214) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 1695903) (lf 864793387331960860) (lf 1695903) (lf 1695903)) (node (lf 12148170901) (lf 1035933475868033088) (lf 12148170901) (lf 12148170901)) (lf 14832853197) (lf 3440987)) (node (node (lf 963870386419859607) (lf 963872586382098490) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7084410014100092207262) (lf 675614716802023432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1108016365787996326) (lf 119858310889483)) (node (node (lf 123705863954585) (lf 9150449850652492824628) (lf 123705863954585) (lf 123705863954585)) (node (lf 15638012041) (lf 909808494495481876) (lf 15638012041) (lf 15638012041)) (lf 2039929) (lf 136353133191288))) (node (node (node (lf 13221666949) (lf 1035937875659374664) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8265042167208377647162) (lf 1433647) (lf 1433647)) (lf 1531270608053633044) (lf 3260721)) (node (node (lf 14026940557) (lf 954873077803057180) (lf 14026940557) (lf 14026940557)) (node (lf 16577388695) (lf 8486484168583169130568) (lf 16577388695) (lf 16577388695)) (lf 105784551419033653416149022) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 116561924161620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 5682263784414951669772) (lf 6644342851) (lf 6644342851)) (lf 1949898) (lf 1008905279020367879)) (node (node (lf 11476983971) (lf 9150539922645040398388) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 909809594007109654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17249018081) (lf 1117019159478976523))) (node (node (node (lf 1138699) (lf 1008926173499752538) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 9150548933142830039098) (lf 12819226795) (lf 12819226795)) (lf 135804653068439) (lf 3162431)) (node (node (lf 10403111059) (lf 1117010363385823260) (lf 10403111059) (lf 10403111059)) (node (lf 2039961) (lf 1117015866581385312) (lf 2039961) (lf 2039961)) (lf 53332690018385) (lf 3408255)) (node (node (lf 1279038238836817932) (lf 1117010366875762774) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295834821) (lf 7010456379322219577356) (lf 14295834821) (lf 14295834821)) (lf 7449944113) (lf 864793387331960843)) (node (node (lf 1368103) (lf 7822257256844736544822) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 936833390794637338) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 10201579548)))) (node (node (node (node (lf 286739) (lf 1035926880543096884) (lf 286739) (lf 286739)) (node (lf 1908901) (lf 900819989488533558) (lf 1908901) (lf 1908901)) (node (lf 123709085556937) (lf 882798991359115306) (lf 123709085556937) (lf 123709085556937)) (lf 3162395)) (node (node (lf 385035) (lf 1008905279020367900) (lf 385035) (lf 385035)) (node (lf 12550856883) (lf 8043735284817523802176) (lf 12550856883) (lf 12550856883)) (lf 1558297154224209946) (lf 3342673)) (node (node (lf 1237015) (lf 1116991675178090548) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8486511200076538052698) (lf 1564735) (lf 1564735)) (lf 1605796) (lf 119852807454727)) (node (node (lf 12819095703) (lf 918836590645035060) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 7010483405318030360596) (lf 57730333745221) (lf 57730333745221)) (lf 8121147447) (lf 1035937872303685639))) (node (node (node (lf 1409392645) (lf 1116994972370796602) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 9150620988537844842550) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916739) (lf 909834882774548548) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 1140957193) (lf 981886979388424220) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1117004871196672072) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3244383)) (node (node (lf 88520954929289) (lf 900825490133680192) (lf 88520954929289) (lf 88520954929289)) (node (lf 864796144030826654) (lf 765686709349597192) (lf 864796144030826654) (lf 864796144030826654)) (lf 66527500755017) (lf 136350985707640)) (node (node (lf 1008894837821472912) (lf 8043681235024925491252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1044949476249731208) (lf 1071938082557329428) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 206716307046488) (lf 116556688949259))) (node (node (node (lf 188423) (lf 117661435625558) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 954875283671515194) (lf 7449485359) (lf 7449485359)) (lf 120960574963908) (lf 3424565)) (node (node (lf 11879587985) (lf 109959619084316) (lf 11879587985) (lf 11879587985)) (node (lf 12282405017) (lf 1008916276150272072) (lf 12282405017) (lf 12282405017)) (lf 123710025195727) (lf 3375481)) (node (node (lf 120409073868947) (lf 126457528811622) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 1116991671687872523)) (node (node (lf 1351717) (lf 8486484157588052852788) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1071939182068957206) (lf 114912724033677) (lf 114912724033677)) (lf 3162371) (lf 11543969820))) (node (node (node (lf 614411) (lf 123155503890528) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 9150620990736868098106) (lf 16040583343) (lf 16040583343)) (lf 48934106603593) (lf 3375425)) (node (node (lf 14161240211) (lf 119855223881756) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 136353133084792) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1585320401457315920) (lf 11543969803)) (node (node (lf 2214846487) (lf 119858311184474) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 738667310608580620) (lf 117111747289221) (lf 117111747289221)) (lf 663601) (lf 112162669420602)) (node (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 747685504979615776) (lf 14966989007) (lf 14966989007)) (lf 3178765) (lf 105564660236352)))) (node (node (node (node (lf 1204363) (lf 864791194214334518) (lf 1204363) (lf 1204363)) (node (lf 1044931881714614408) (lf 1035940076695896118) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1008921229322191048) (lf 1071950177185234986) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3326235)) (node (node (lf 81605370723245044590002182) (lf 864791188308672540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 954868682575216704) (lf 12550824083) (lf 12550824083)) (lf 120410684874907) (lf 3490133)) (node (node (lf 10256777044239291965446) (lf 954863188104085558) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956087) (lf 9150621011627589025888) (lf 69823350956087) (lf 69823350956087)) (lf 13208400242012188368994) (lf 98967589650443)) (node (node (lf 35736342749213) (lf 9150422829054728552500) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874249) (lf 765693306419363860) (lf 57729796874249) (lf 57729796874249)) (lf 7986798679) (lf 109960491941960))) (node (node (node (lf 4630814725) (lf 981890282084319296) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 7822284280641524072506) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1071971067906162768) (lf 14430134419) (lf 14430134419)) (lf 3309863)) (node (node (lf 2214731785) (lf 900825483422728220) (lf 2214731785) (lf 2214731785)) (node (lf 12819292339) (lf 8265096218100487585864) (lf 12819292339) (lf 12819292339)) (lf 53332690034719) (lf 3408225)) (node (node (lf 10268876937) (lf 1116998272247857216) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028272) (lf 855758701897170952) (lf 175926223028272) (lf 175926223028272)) (lf 1908967) (lf 837768496066019380)) (node (node (lf 1335331) (lf 900818889976905780) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 720658409657204758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105533) (lf 117657073336406))) (node (node (node (lf 9740205138888510980100) (lf 136353133297784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1117004870257147962) (lf 4228243495) (lf 4228243495)) (lf 120960574849172) (lf 3408183)) (node (node (lf 1204243) (lf 13691240476) (lf 1204243) (lf 1204243)) (node (lf 1499289) (lf 1035944476218802260) (lf 1499289) (lf 1499289)) (lf 122610245099727) (lf 3473785)) (node (node (lf 981886983751221386) (lf 981901278542774356) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1459205866317692932) (lf 7453151215494289850380) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13503584176538181550126) (lf 837769590141796363)) (node (node (lf 1351843) (lf 9150593965840568942644) (lf 1351843) (lf 1351843)) (node (lf 990906280989769868) (lf 747682206444732442) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293443) (lf 105563317338140))) (node (node (node (lf 1663115) (lf 109962706092060) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 7822320312737077985344) (lf 11879702701) (lf 11879702701)) (lf 66526426882121) (lf 3522881)) (node (node (lf 46732801122323) (lf 1117019159478976540) (lf 46732801122323) (lf 46732801122323)) (node (lf 11584834533905444192282) (lf 8265123246295321624660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123710025113761) (lf 116558433779723)) (node (node (lf 4228112411) (lf 136350985601144) (lf 4228112411) (lf 4228112411)) (node (lf 14430052547) (lf 855760900920426508) (lf 14430052547) (lf 14430052547)) (lf 974899) (lf 1116994970222805003)) (node (node (lf 15503581351) (lf 7822284278442500816950) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 882793493800976416) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 117659288141910)))) (node (node (node (node (lf 1597587) (lf 864793393237590074) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 8265096208204882935862) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322158224) (lf 936845485422542896) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3490077)) (node (node (lf 1695889) (lf 981884780365135900) (lf 1695889) (lf 1695889)) (node (lf 169328347856932) (lf 981890280339488832) (lf 169328347856932) (lf 169328347856932)) (lf 990912328639266970) (lf 3490135)) (node (node (lf 118209782161559) (lf 100067101884470) (lf 118209782161559) (lf 118209782161559)) (node (lf 96114251527134608856825886) (lf 630578720528236552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15638257831) (lf 109962706092043)) (node (node (lf 53330676293649) (lf 7822284277342989189172) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638012101) (lf 8781442893991406600212) (lf 15638012101) (lf 15638012101)) (lf 16712130743) (lf 119860458774618))) (node (node (node (lf 10000375941) (lf 954873082366558280) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 9150449853951027707962) (lf 792728653582860428) (lf 792728653582860428)) (lf 1744981) (lf 3260715)) (node (node (lf 5436088337) (lf 1008911876090232860) (lf 5436088337) (lf 5436088337)) (node (lf 12819292311) (lf 8265105225299742343240) (lf 12819292311) (lf 12819292311)) (lf 52232909938767) (lf 3539297)) (node (node (lf 50029859676187) (lf 1008916279237279816) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575601) (lf 936823495189987336) (lf 12953575601) (lf 12953575601)) (lf 2040041) (lf 954862082686615563)) (node (node (lf 6644129827) (lf 1117004869854494772) (lf 6644129827) (lf 6644129827)) (node (lf 13758980291) (lf 792716003695263766) (lf 13758980291) (lf 13758980291)) (lf 1720444884563640414) (lf 1117012563684425818))) (node (node (node (lf 9731907717) (lf 1035944472729141332) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 8265096210403906191418) (lf 11879702695) (lf 11879702695)) (lf 14967038163) (lf 3391803)) (node (node (lf 10134659219) (lf 1117009263874179100) (lf 10134659219) (lf 10134659219)) (node (lf 12953493657) (lf 117661435412566) (lf 12953493657) (lf 12953493657)) (lf 1008928926708908190) (lf 3219847)) (node (node (lf 15944730714125) (lf 116559776301140) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 8559955859918876213260) (lf 13758931139) (lf 13758931139)) (lf 909417) (lf 954863182198259723)) (node (node (lf 1482917) (lf 1116991672091082804) (lf 1482917) (lf 1482917)) (node (lf 5436465227) (lf 855768597501820954) (lf 5436465227) (lf 5436465227)) (lf 3547567) (lf 119856968712220))) (node (node (node (lf 1206973497100812292) (lf 136350985551900) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 864788446912544912) (lf 9150485886046581620800) (lf 864788446912544912) (lf 864788446912544912)) (lf 66526963769417) (lf 3408201)) (node (node (lf 117108257235091) (lf 837768498280611892) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844155546) (lf 9150593983432754987092) (lf 855787295844155546) (lf 855787295844155546)) (lf 9445746397716005126304) (lf 11542953995)) (node (node (lf 6375858207) (lf 918834391621746740) (lf 6375858207) (lf 6375858207)) (node (lf 117661570236610) (lf 999876089399148556) (lf 117661570236610) (lf 117661570236610)) (lf 2023635) (lf 112163071459339)) (node (node (lf 15637733541) (lf 9150449851752004452406) (lf 15637733541) (lf 15637733541)) (node (lf 1712209) (lf 909817290588504100) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 837768496938434612))))) (node (node (node (node (node (lf 548869) (lf 963869286505037876) (lf 548869) (lf 548869)) (node (lf 1450149) (lf 8265042165009354391606) (lf 1450149) (lf 1450149)) (node (lf 114912858317001) (lf 1044926379995103270) (lf 114912858317001) (lf 114912858317001)) (lf 3277079)) (node (node (lf 253969) (lf 112162266054684) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 1035940077366984768) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3178833)) (node (node (lf 954862087250813074) (lf 963869287847215156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953559221) (lf 1008923972731666518) (lf 12953559221) (lf 12953559221)) (lf 1900740) (lf 102263909990428)) (node (node (lf 10671579287) (lf 819754096684089396) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 5903651739295679725588) (lf 1646665) (lf 1646665)) (lf 8523817079) (lf 1116998268757737483))) (node (node (node (lf 1409359877) (lf 981886983549435962) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 981884782781349942) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 936853182003937342) (lf 6107619411) (lf 6107619411)) (lf 3277089)) (node (node (lf 1695919) (lf 900822184887795740) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 1116998269160849472) (lf 99517816152213) (lf 99517816152213)) (lf 15101305045) (lf 3490139)) (node (node (lf 963870386419851410) (lf 981886984891613242) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 864796144299327662) (lf 693629115311538184) (lf 864796144299327662) (lf 864796144299327662)) (lf 1908841) (lf 123156845821963)) (node (node (lf 123705863905425) (lf 864790092957876276) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035269) (lf 936830092259754004) (lf 128107132035269) (lf 128107132035269)) (lf 1693419988264484952) (lf 981901276328181844))) (node (node (node (lf 13221798021) (lf 1117002668952191048) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8486403096093294919738) (lf 3288719403) (lf 3288719403)) (lf 1531272257522401300) (lf 3309873)) (node (node (lf 10805715081) (lf 1008916274136809500) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841255) (lf 9150566955237920948296) (lf 105015642841255) (lf 105015642841255)) (lf 105785658228184424395685918) (lf 3391859)) (node (node (lf 85232590831888008332066826) (lf 117661435789398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 5903624713299868942348) (lf 6644392003) (lf 6644392003)) (lf 1949866) (lf 1008905281906409524)) (node (node (lf 12013854883) (lf 954862085505450036) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 936831191771381782) (lf 114912724082885) (lf 114912724082885)) (lf 17249018049) (lf 1117019160754192486))) (node (node (node (lf 106507) (lf 1117012564556841050) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 9150566947541339553850) (lf 16040452267) (lf 16040452267)) (lf 16577650839) (lf 3244351)) (node (node (lf 12013723795) (lf 1008926169741606940) (lf 12013723795) (lf 12013723795)) (node (lf 1116998272919437464) (lf 123158993551456) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 53332690018337) (lf 3441023)) (node (node (lf 1279039888305586188) (lf 117659287928918) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111478853765) (lf 693631314334793740) (lf 117111478853765) (lf 117111478853765)) (lf 7449747505) (lf 864793392365174842)) (node (node (lf 56628540137507) (lf 8043618185729653817398) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 999883785980543002) (lf 7449862223) (lf 7449862223)) (lf 3260681) (lf 98967590469684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991673835913268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 954875283403079734) (lf 1450121) (lf 1450121)) (node (lf 114912724066449) (lf 909820589123387434) (lf 114912724066449) (lf 114912724066449)) (lf 3195163)) (node (node (lf 385055) (lf 1116991671687872540) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 8265096213702441074752) (lf 12282388643) (lf 12282388643)) (lf 1558295504352788506) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 98967590256692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (lf 15570862244) (lf 126450682527755)) (node (node (lf 14966579351) (lf 7822257255745224917044) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 720657310145576980) (lf 48933166948361) (lf 48933166948361)) (lf 8523800679) (lf 1035937872303685643))) (node (node (node (lf 2483134469) (lf 102264782962746) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 1116992771602710582) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 936859779073704010) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 2214731789) (lf 1008908577555300380) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 112163608838216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034775) (lf 3277151)) (node (node (lf 10805780631) (lf 954868685662224448) (lf 10805780631) (lf 10805780631)) (node (lf 860289795624386718) (lf 7010555456314998652936) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121032777) (lf 11543756811)) (node (node (lf 1008911880453079192) (lf 8265042163909842763828) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 7010456384819777716246) (lf 1663051) (lf 1663051)) (lf 17249018089) (lf 1035945568885194763))) (node (node (node (lf 319495) (lf 119860458881114) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 963882482926272570) (lf 3154468903) (lf 3154468903)) (lf 120960574963860) (lf 3506485)) (node (node (lf 14027071633) (lf 116561923440668) (lf 14027071633) (lf 14027071633)) (node (lf 16711606453) (lf 1035937873914544200) (lf 16711606453) (lf 16711606453)) (lf 123710025195679) (lf 3408249)) (node (node (lf 837756402512576650) (lf 136353133461624) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 6493920523659648335884) (lf 1663171) (lf 1663171)) (lf 8523735143) (lf 1116991672963498036)) (node (node (lf 1315079680977813508) (lf 9150566944242804670516) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793800333) (lf 7010483408616565243930) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 98966247473180))) (node (node (node (lf 1155211) (lf 136349643423864) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1035930177333149754) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526426882133) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 1035951066443415580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 8265105231896812109908) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1585320401457315872) (lf 98966248185908)) (node (node (lf 4228128799) (lf 1117015864433901664) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 747674509863337996) (lf 13758931077) (lf 13758931077)) (lf 7047094321) (lf 954865381221548043)) (node (node (lf 10847144912193109417990) (lf 837769594705231926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040730831) (lf 765699903489130528) (lf 16040730831) (lf 16040730831)) (lf 3195149) (lf 109962706747464)))) (node (node (node (node (lf 1335435) (lf 900819991233364022) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1117004869988712502) (lf 1400875) (lf 1400875)) (node (lf 8265082710607389065360) (lf 855780692129726512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3375389)) (node (node (lf 1187979) (lf 900819985864507420) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 8043744292016778559552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 999920078253867210) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 981884785868357686) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956079) (lf 1117015861346893920) (lf 69823350956079) (lf 69823350956079)) (lf 135805726957799) (lf 100067101294603)) (node (node (lf 53330676293663) (lf 837768495193604148) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745161) (lf 7010555462912068419604) (lf 57730333745161) (lf 57730333745161)) (lf 7986798647) (lf 116561923440651))) (node (node (node (lf 10000343173) (lf 1116998270905679936) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 8043645209526441345082) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1071984262045827160) (lf 14698569923) (lf 14698569923)) (lf 3162411)) (node (node (lf 3288473609) (lf 112163071459356) (lf 3288473609) (lf 3288473609)) (node (lf 12282388647) (lf 8486457146985404858440) (lf 12282388647) (lf 12282388647)) (lf 69825498701911) (lf 3440993)) (node (node (lf 10805780617) (lf 112163609215048) (lf 10805780617) (lf 10805780617)) (node (lf 175926223028256) (lf 8781505937789120135176) (lf 175926223028256) (lf 175926223028256)) (lf 136904835915977) (lf 864790088797028363)) (node (node (lf 2617548835) (lf 981896881033134132) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 738672808166719510) (lf 120410416455883) (lf 120410416455883)) (lf 1810621) (lf 1008926172627337306))) (node (node (node (lf 9740205138888510980100) (lf 13691453566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 112162669314106) (lf 7449468967) (lf 7449468967)) (lf 1761367) (lf 3424567)) (node (node (lf 1543675923) (lf 963886874261880860) (lf 1543675923) (lf 1543675923)) (node (lf 2039991) (lf 1117009269511618644) (lf 2039991) (lf 2039991)) (lf 122610245099679) (lf 3506553)) (node (node (lf 8043618172539877081226) (lf 1008922876307046484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 7674512144379207122956) (lf 117111478853827) (lf 117111478853827)) (lf 16040911055) (lf 864791188308672523)) (node (node (lf 11611185315) (lf 1008905281033994292) (lf 11611185315) (lf 11611185315)) (node (lf 990904631520952460) (lf 765696604954247194) (lf 990904631520952460) (lf 990904631520952460)) (lf 3318163) (lf 109961363914780))) (node (node (node (lf 1155085) (lf 13691617308) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8043681241621995257920) (lf 11879686289) (lf 11879686289)) (lf 53332287332425) (lf 3547567)) (node (node (lf 46731190509573) (lf 126452293746716) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276699) (lf 8486484175180238897236) (lf 105015911276699) (lf 105015911276699)) (lf 1153045214564942032) (lf 126454038577163)) (node (node (lf 6375596059) (lf 6863008549512073887796) (lf 6375596059) (lf 6375596059)) (node (lf 15503909065) (lf 882782498684698636) (lf 15503909065) (lf 15503909065)) (lf 811059) (lf 1116994971498381370)) (node (node (lf 15503646887) (lf 8043645207327418089526) (lf 15503646887) (lf 15503646887)) (node (lf 1827023) (lf 909815091565248544) (lf 1827023) (lf 1827023)) (lf 3211535) (lf 119858311397466)))) (node (node (node (node (lf 1597603) (lf 900822190256619578) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 9150539923744552026166) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229187940496) (lf 999895880608448560) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3522845)) (node (node (lf 1302667) (lf 1008906378532012060) (lf 1302667) (lf 1302667)) (node (lf 169328347856916) (lf 8486511185782886891584) (lf 169328347856916) (lf 169328347856916)) (lf 999919527894007962) (lf 3227993)) (node (node (lf 118209782210711) (lf 900822191598796858) (lf 118209782210711) (lf 118209782210711)) (node (lf 96114251522628260181950494) (lf 5682263782215928414216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16577847527) (lf 13691617291)) (node (node (lf 10625756950164884652048) (lf 8043645206227906461748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495625) (lf 855765298966937620) (lf 13490495625) (lf 13490495625)) (lf 16577781975) (lf 126457528238091))) (node (node (node (lf 11074117765) (lf 963880281621315656) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 864793391492759610) (lf 846773498580123788) (lf 846773498580123788)) (lf 48933972254741) (lf 3178801)) (node (node (lf 9731940489) (lf 1116998268757737500) (lf 9731940489) (lf 9731940489)) (node (lf 16577454263) (lf 9150548940839411433544) (lf 16577454263) (lf 16577454263)) (lf 69825364451415) (lf 3457383)) (node (node (lf 50029725442067) (lf 1035937877001551944) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575585) (lf 999873890375893000) (lf 12953575585) (lf 12953575585)) (lf 1908937) (lf 963869282075574283)) (node (node (lf 11208532131) (lf 112162266660916) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 855766398478565398) (lf 14698520779) (lf 14698520779)) (lf 1720444884563640382) (lf 1035951066443415563))) (node (node (node (lf 13490069641) (lf 1117009266021957716) (lf 13490069641) (lf 13490069641)) (node (lf 12819243183) (lf 9150539925943575281722) (lf 12819243183) (lf 12819243183)) (lf 14430134423) (lf 3440955)) (node (node (lf 10403094675) (lf 116556688949276) (lf 10403094675) (lf 10403094675)) (node (lf 1581209) (lf 1035947774753685594) (lf 1581209) (lf 1581209)) (lf 1008928926440472734) (lf 3416479)) (node (node (lf 18143888187405) (lf 981902378054402134) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 8781316788803793485836) (lf 14295802051) (lf 14295802051)) (lf 909393) (lf 1035927976698888203)) (node (node (lf 1351813) (lf 7084387493895012302902) (lf 1351813) (lf 1351813)) (node (lf 6376005711) (lf 8191210137324945391642) (lf 6376005711) (lf 6376005711)) (lf 3383707) (lf 123155503644700))) (node (node (node (lf 112711552868493) (lf 819754091852234780) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 900825487046672448) (lf 1466419) (lf 1466419)) (lf 12691900407449987498056) (lf 3162443)) (node (node (lf 117110136283283) (lf 864790096044884020) (lf 117110136283283) (lf 117110136283283)) (node (lf 846779546229620890) (lf 1008922873220038740) (lf 846779546229620890) (lf 846779546229620890)) (lf 1153045214564843680) (lf 98959536390155)) (node (node (lf 10805829787) (lf 7822239241346715402292) (lf 10805829787) (lf 10805829787)) (node (lf 126457663258818) (lf 1044912086343942156) (lf 126457663258818) (lf 126457663258818)) (lf 2023603) (lf 954868683447631936)) (node (node (lf 1450151) (lf 864791192469504054) (lf 1450151) (lf 1450151)) (node (lf 53331750412361) (lf 999889283538681892) (lf 53331750412361) (lf 53331750412361)) (lf 3326223) (lf 864790094702706740))))))
set_option maxRecDepth 524288 in
private def p24874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac436146298d821aba313c6c10c4d174636e85d08ba71b74314400f8ba6003a2e8c5d1001d17362e6800e9a57013c6b04cf581b6013467a4d0787d6358a64ac073192932260398c8898d3033c63443c580ea0f12042c06f010908a60398228810701bc041408180de0202624c071189105460388150829f01c40a7415580e20552639c34f18e5190e0c0812f024104a60c0812919dd016e275839300b517962f286cb0c8609ca671c0b71a0d315e2e48c568ccf166c2d8462b8c5618ea320c24b0176199a31cc6410c7118162e4830918ad087603482eb04aa06ec10e863b0d961814342c175009e0ab469c4667866609ca318c4310939184e6958612863f09540ba82eb19c60c7c31886cb0ccd18d633586848c1b1b6c306407980ce02c401780788c571b2c31581d08bab003c2ea86349ae7035c0874d718302316e16081208bf70604054403b8076316a0f6c04f03d902562fd80949adf013c1568cde9adb03446ac4d5d81a23572681cd0300f935ae1368d1c9ad304bc0d54d6787f202a26b2c1ab09f5358e1d0851d070534b669681a299bf337c04a4d61849e338a6afc0d10be91a0636e86808beb01cc12d80a880af012c04a85f50db6178402b80050d8d13262dd84c89abb0fb40544cf7812a33dc08846878d0e101268bc25d0151016e02d8d170345356e1568cec9ab30fac0544d5780ea0fa406880a89aab009403e4d5389c6131a10cc069043117fe2ff80949aa316ec18f4d4f812a17d436d85e100ad353602581109a9734543454ce58bea0252363cce503d915ee36f86c70af5352628883829a87012c6a14d4786920df26a2c04b00b5350e01480529a8302d41248cec99ff012c015839100a933b60258cff0d6218d40f5800d000a33b267fc04b0bd2182467f4cdf99be07ba334c6c10cd134fe67c861099e3003c04a8cf10ba119ee365867a9a07340c04a45f78bee025269ecd29067534ee68a85f09a73036c087421985d6086269bc427095e122a69ac25f065534ce03582189a630c4419a4d2f8dca197636f865c9a5b33e43124d2b8d8218f2694c6d10ce1175635885d48bb7176c34a4d278b0e16a265bc6e50d471b7c351465b996e196a368c6d30da117f62fe80948d3b1a7435d86e88d231b7c3484d2585060a7a65fc335197e196a691ccc9053934862c884b70b81347e141829c8dc70a1418d82ee8dc31b8c3708ccc9a3b0fbc0544cdd8132027c66e4d118506344268dc21b012a33c431c46378db618da68cc6cb0c61345e3128d158d961792683c04f1a0d344e026809519ee045a688c29d195a0bba687c6e30cb5343604d81aa9a170b541934d09999216a2683c02700a5332e66585a88bdf1b742f74d058dba18e266fccdf0c6134060278d009a0717d436d85ec8bf317e404a4d01837607b267fc0530006043a320c6dd0c8133f603a83e9015133ee67b80948c8f191c04a4cf98d96181267bc60519bf1b2c2fc46478bf631f408745d78bae191a300c6db0c0118fe029809519be17822e7c2730c7e173c31b821a99d31b04309462d99d218b267ac173021d33ce36d862c8c1f1b743074cf18dba17da677c0dd0241181e30386c10c6533b6087805319d71804674c6db0bc1339e2eb863499cb18d404a85d70bf9054e038815299c706ec0f54ce184e6025431f8cdf8db617d266ec03d0101314662685a682af01c40ab43298b0e3142193c32901460c9a648c47d080614bc648436186c21966255844c8bbb177432c4cad995a196a0e3c1c70b0514de29b85b099b7110c66cc6950b56176e2ed86d699af32e42efc5df0dc1335617785790915334e2c4852d0b4d33460a08160999f1a5414185db0c9e0a7a666c5870b81327e64f865a99970a7c664c6cf0c971b7c32545d98da2176433883348bbf177c36685aa998f165422d4cc58af20a7a661c5870b5533060e18020997f177c3364cbd8d26110a65dc425091532e62c985c0996f177c3368336996b0cdc158866d0ca71b8c3294cb389da1a4436f86b49963066c19b464d8c9a0cdc2ec8670995f1b84656c6e30c9132ae140829e8d931b242bd46938da61a4a350c6a10dc6185a654c0ed194f03ac2c14ca58d4e1aec3304ca38d1e328637186a0993f1b8c3664c9d8bb2195c1584c9b88b61a3c34cc6e30d31326630d8c978da6193264ac2650451324e25283bf07a132462d3841f89da1b4436986b6882b105404e841e991f164c18a82ae991b11b4645c423088132260e0822f0451321e231845d01dd31961a78c64990b04a406e810499070c1417f46658db61992640c3090b7131fe1bf859f06f931f6360860698f70dfc63cc51b0b0531de05080208387070c2c14c758b3e0fc41bf4c7387e20df2638c0c7030204b40d54c6f87f602a2636c4a907a91aae36d86aa836712a41ec41af836602640d74c6b926a0c1451e4c6989ea0fb420e4c6784c2156a632c07507e20f12631c4690b3e318262cc07506963162630c3eb0736136e1a4837e89b3136c05284d898bf061427a83ed09b931761f583a306fd316e06583a900c531661e383e90789315e25485b898ab148461f4c538816104c0544c518b52313e2df8c4d8d9a312e37186e0989303b40a84c478b1a16aa622c42d085e0082621c57505393106142830f05d930fe0e2826303f130f62578c3b884e122261cc40315c9) (q (ReplayFast.packedGroup 6 0x1a40368df31c0e1ee4251845306d61e7a66dc36b08a52dde66d878f0f92161c5bb87bf08fa16aa66dcb770f7e00dc3e485870b5611e423987a90f5e0d94618c42908a12dde5bb879e985b153425685bc981b0a0418a82b097c310a42274b77806e12a46ff8b770f1e11ec3d4836b08a92dde3e483630a0e149c6934307860e16e23b9c36b0a1900de078806900ce00dc70142878cbe325c69240378c2e01a414387b900da32842478bdf0f52108401b87bf1bce186c36887c90b0e37a224ac22519050eb62378cda850f03c40348067050e108421584310f521ebc23784430d2e187c7014287806e1efc25080f1050e37ac24b428789421f242c3806900d612b424a86e50b820a1c3b983110f0a17242dc8307075a1d246ef8616850f1f242568587092a1b942e0830d00d2019c38781650c36185c64b8d0f050e2ddc17d82250e512dde6ed8728850f09fc1438df8806f03c401b86cf092b18641d64389894a0efc24b40378f9200dc3d484791985071634884b706c100de01b87c9038a10ac2148df30f721ebc35184b308e60d8635a84ec838b03c403480670e1e059430d86d1038a37fa110c5a3023a11a20e2c47d038a1e3a01bce010f5200dc239847d0f5e1e3c21481c586c21e7a05fc3650a0d00de3e48587006e169c3678619092a1c3a01bce010f521f24032806700d600dc1c487b916ee12b425b84e90f5e02fc251842b0932125c022834b01be00841108b7116d607240e28dc10b062dbc17c85a316ea1d7c09482ad16c1088606f80450796020c04c80c1029e089c5f740bf80ca01a4036806700d602fc1104b778f92161c70485aa892b03c4034806702c90eb603480671c050e263e4858700d201b42598dd3091908866068c2d16ee2f84226803d01be12546228c4902aa088466e40bf80d2019c25184ab16ee2f8401e808301be02640a840378a4e38043d483fd00da019c1a983890f1e0eb401b8c31089a0d842518c6516f202fc0414c3189c61f24036842b06a210a43dc84d9070a12cc1f88c309c131b3462585630b79381e259848c9be701a40368421085637ca702c06900da2f7c2128cbd997a1a92700c0f100d2019c70086cf0c32380e0b2870e9c0311e46ffccc30f9137f61b183d89bf7099419546b78d6a1adc34886d1088615cc2d54df59bea0a7a6fcc29f0e9137de1de80209beb15d42d54ddb80d201ac182830b1bb537ce24787b89be334a419b4de99bd216a26f7c6610e921c3c30e8ded81f205926f5c3bf0f3d37a6297878f06ca11326f3c06900da128425387b917be1ea26f2c4ab0f3d378e68786169bc308942a34ddf8506343c1794ddd844a0bea6edc7730e92376614182f29baf01a40338dd58336058a6e9c6a51ba31b442d542f5850a0c6c17a4bdf884a123a5e0c06f018202a25d9c4a509392ebe0208082966f2ebc0b98b36975f2ecc5d7817b17bd2ece0bc817502fa2eca0d8c0cf03612cde0bb817517812cce0bf84fe965f2cdc59782591665373e01580b7072201526e6c0310da52cde126824b166d372e26a8431092d37260c380e5029d13fe2488c4889f313fc2d984f89b8f048c16a81269b8b05e4156810e9b8710c425084cb092d370606f817f029d36fe0a7815301da125a6dec459022d36ee28f85829b73028c0d54db79a020bac6d9862e9b6b0d442c14db39a0a34ca6d8c62d03d91a1615686850c0e07aa6d7cd3906e536b61f5837e8d8b0ab43624dab8852113262ec51118b936a621284889b4f06dc6a1862d03d536962e981d09b470fdc1c24da1873a0dfa6cfc12b02091b1602786c50c12339c69546dd815a1b726c7c0ad1b1d3676175817502890c8e19180a89b37097c0c88d5c98df06446374d99833e189c0074d9788520d826b5c18d1ad536561558d2a80f7067c03d85ef0c45364e1fd8d7298df09b46374d918c0e07ba6a5cd4b0809363e01280529b1b0a0c1764d8b8956113a6c4c3eb06f9361e14e864b0cde0cd26c2cc7d001d360e04d80990655360611c85b89aff0e5c6a24d7d87263512672c19119c935ee0888d3f028d35e61a483849aef06ec679863703d634cc15582e9064935d622b85110709136e1fc84da9ae709b42ad41b189ea06c26b8c2e906620c9236ec0250db9358e68a8d448b9f01ac0dc85ce8c5706e4019862a9ac333ac0294d55805e35360dc862b8c56086a6a0c675066d34e61a685829a07014c6758cf499cb09b41964cdf8ca6192263acd1500a51b7e35984ec8dbb014c2f185ef00f51b6e682821a80b7012c02d45cf848e173a369c0671a051b1e02786c68d97013c66f46c998ea11a218fc04f063d13261f384c88d8b05b46b946c382da3532360c16d1a811afe0338d5480a7012c02940598096016202ac04b00a90516034814483d7013c0f5407d80ce01f210dc06b0435051e0348146829301a40a443b180da0ec20f8c04f03e107be02781ee822f013408b4111809a0442089c04d022504560268114821f013408743b380da0eca03dc06700f50ed603683b48d7704bc6b846b98da61b2234dc6d30d35195e36986568c331b7c30c469f8d961a7a33fc6db19c9173636d85cc8cef1b6c33f46758cee19d2331c6770cc5194633b86508c3f19dc30f46b38d761ae2353c6bb0d4d1a5635d86948c3b1aec30e46b18d8a1afa335c66b0d651a36335868c8d5f) (ReplayFast.packedGroup 6 0x39760bb8e5c9c8712947214dbd82f636f2702c25f1c09051606d81449db7094410c44c982fa1322761c3dd1d853ace0c58eb29bdf09ac6f74ed9862a32e20d8c18503611afe05686be8923062c24844ff831613fa76bc06900d6376276ac3fb1da7099c0544ed18a6216c2767c29d0af2110272ccceb00a913761fd819109b938660dd8e58971b2e345ee415f82be38645e84ecd894e113a765c5950b16164458c449181da1242764c60702293b1e0db825503d5042e0c5810a816702cc1f086d298a3161c62885bc9d8b0d246c44ec386860ed2760c5191cc53afe1de85449bcb009c6f24ebd837e07e275dc225047534fe69f81489d73010404041ad835a32040d54eb7884a110275ac6910d6a13ca2efc5df0b7917662ec85ac9d5308447544eb389260542758c16d017633da757c2ab0f7d057e0af815916cd3ab666d83729d1f092405b8e8e9d5709247474ea9840e1422753c1791d093a9625283d49d4708c40404ea1855a1b0274fc5e100a53a76262866b0c153a6e0db81ea9d33176c2d64e978a9e0c547044e958b1616aa749c0b7049219fc67b85e10006014a748c1bb0d8d34061278d009d1f05e46ad4e8d8dc2349a745c58d1d1334246554e878c9632aa742c2551ab53a0e2a785bc9d0310a46c54e7f8b0e16f273ec3bf0a8939ee15682550f8939e60db8e669cef0c446664e1382e6384a73ac64d1a49361e1408d869ce707c430381169ce3170436fc6df0dd139be18a8cb91cdb0cd4735c6750dd539a6325829e9ccf09243634cb582e605d465a4e65836e095c0f64451988a114233dc67b0d0531de63b837e9cc70fe41bf4e618796397e1a583c4892312440ab4e5d890e05226a8c17d04b2354272dc17301b6045a72cc24f03e1395e0bc81169b9712941db8dca9af705cc06d81591af539561b880430a19394e34986709ca3033c27d4e4f8cc21a9c24546a189161a840b14303860616e2726c4291c97168c2c14c818b923202724c5a308d138a62b985751c51391e0c18de69c8b161c2d346f78a961bdc2a24e43877e0f5a6edc5090a0e011c6ed4e41843e151a145c28b01fe0aa271fc021188a113c07e81aa9c7b12cc244436986b20da40104e3b862a0cda6d8cdb100a938e629985069c6f10342804e358a9a16fa719c29f0ca21b642d54e31894e2f82717c31b065138b6367864b1a3d38ae21284429c3b01d403884a31c3938a62218e27853e389632886969c3b10ac24e4bcf895a122a5b4cb69179d386e2c68e24971b2e7c0ae8b7496d3386c5c6815d16d1327664e86e6979f38745e74e25856216ac2ee86d89c4712cc2454d3b804a015469d86be99bf1634142829f19be0ac2710c58d050a0c3c65a4e1f80ea01cc2a54e1d9712057c5b24e1b82b2056c5a84e1982ba2daa0e4c1c90b05385e35186b509dd106e26f80990835385602781b70b9936861a48da09c27036c67b4e1180da0f8c33f4e0f84aa05f42fc4e0d89ca131a705c18905f2053a704c58f0b7d381606681830151380e0668185015138061fc83829bff096c11581c1838208a201cc03900c51b8637086cc9bf337c46234cb7996e122a6f9c0cf01822d5a6f7c52103f137ae2e285b89a1b0cfc0c18d0d0659358606d81731ac204426f4c0b907ba33da6f3c07304ca02a26f2c0b700a5178e06b80db168917461a185d10bc533de0268cf6828b05cc0a28d3f022133ee023802099af16842c1423f84f20c2403f823e8c73091c13986391a65322612381b9043530460c380e5024d1f261fb83828b5f0fc42d747c582da33ec08a47bf83120be413283248f73325c33847af8636335a3d4c42308d6110a3cfcd210f1f13bc3c2c6b30dd1171e2e385b88ebf129c226472988621262085c0df029d041e0858011020d0f661b18506806f0f6401b87c50a76141c1b1879e8e1f10ac22646f784ce32221ecc0370f8a0f6429e85068b5f0d3c1bf44158a7a16c21ecc79f07b20dac3d443d98f3e1ca41ec80f10f1e10543df84771c0a37941df87b8882b1d7c01b87c50b8a1ebc2dc43d987b21e3c37b87a90f921efc23b80670b5e377c2018b7b078e10522d7c3d90f1e1bdc3d487c90f7e11dc6f2879e87b31e3c37b87a90f921efc39484770ebe00dc3e2806d00d61e7c1ec8c0f07ae08c429e850e87b31e3c37b87a90ebe1f243df84770e521ebc201879f006e1f1403385af07b216e41f485c70f0a10740678b6b03361c3a2d7c3c9006e1f140358c11046216e42d7850e9bcb01b40338b79079a100c6174ddf80820f2c6edc34b06e51f263c786f70f521d7c01b87c50b8a16e439487af80d2019c6ed830b1bdd1d7e3af87bf09521e7a3afc06900da1d7c5ef87ae8ebf1d7c3d7c7b9094a1e7a3afc6a30d6a11dc3e484b3080613b237bcde519b61ee43e4844f085237cc3d786a70b2212fc37480370f8a1bdc16c875f05c61e1418a85c09ba712cc2774cdb894610ac2274b77877e370a3a4c4230d22110201bc0370f922ddc36786cd0d221a8c62587490f7e379c3cf8dd30f72336c3d48c2d077e1084218854b0a8a1ebc133855b08de0fbc22083531925336e6f98cda9ba701a40368bdf091e1ea42108cda9b8310ac2294cdd86220bc23a4cb770d9e1a8c01b8cdd0f521864387806900ce375c0b2878501f21bdc16e8748985b12942c383bf092e30b42a24cdd8f92))) (q (ReplayFast.packedGroup 6 0x409e0678d1ca04b334464ccc991a4937c66f885a8a047098470147b98f723fb2370c6e11c8940862598cb8a03f2c9c5ee8bd51d0a2ec280ec06f00ea0f5a80dc07100ea127280ccfef08d1405e0fd82c8a02b3f7c7f2501386221932808c36b0a0d403e2d081f71ee140361af8506a0170c444c541cb83aa07cc14781caa01307cc0e54ecb8b0e3b2a803c4ad09f53b861888812940f281c770500583ae1422801cc9f14893e662d18f98a003132c3944fff899613ea7fec35f085a114a7fdc5750b813c2e2cf8f0a9f7701d47dd4ff986220bba7fbcfdf1c953fd618789869c9710c472544178132105a7f9c18702453f9e02385069f770d2c0104a459f76291423d8a5c9f7711e47f34abf81ae0442503cabf08fa281a326c64d0539121632e857b090a0bba765cecb1f753fc65ec833317a13fbe1fb837e981b164c6064fed86220cda7f5c3c30a893ac606d8eb0940f280c503847914153f3e2d08fdf0b050bc67e782f09fd30c444f04fe788fa29027f2c5a31e153f8e49e847912713f7e1478fde9fc325044b7847712b53f7e14880209fbb20f423c8842989f161c62745df8b0e177a749c04f1d253f6e2b9844085e328f418d89fc85530c442e08d2f05e10a2e14582a9051200827ecc3691faf168c21a82910b05331e21384bf198d3e1e7ec8fd71f0d3b961888ee505e13b867708a1e93b7276c53e8a9308ee2a824edc9db08f611e453c4fd995a22c0c23b8b169faf11ec23c8acc9f9b3cd47e685be948711ec5214fd5901212fc4034fd3861e20ba7e8ca35063627d27e7c3151f9b0c444f64fcb953612cc5504fc981c2038c2c14fc79c5a349a7e2c3111c1126be2d48d27135d3f0e2018aa89de73bcc73f432386420c8a7e0c7f308f61fba3fac7f308de1fd27dfcfbf08f611bc49d4fbf92a611d449c4fbd88da201a7ddc58f16113ee604d809906593ede1a483809f6b12b476c4fb3862a0cd27d8ce6b0b7d14de2cc85c50a6d32de2c884bf084e32dc2de4faf884a109c5784411882210240544fad8d1e110a7d5c35b08a53ea64cd8d9713313c062c38f009ba334846e886e69f4f11cc23c89529f4b328465d4fa39c4a1112646cc8d0c913e8604a862909893e7e2c88427097e32dc2e0478f8f1e17023dcc7b9053d103e203840e987b328461e4f9d9b6a0e12627cc4f0b55105e05284169f3714ec3334f998866160a646cca10915071623b81c519193e5e6598eb69f2b12dc741467986a63ada2e6c5cd0cf20d527c9c28105613e462568e7e9f1f12cc79c8e3c9f1b163466c8eb6883f107c2d54e23884a388a7c5c47908f6210a7c4c5930b7d3e1e57f847d15753b86514847714152c16140858d055d04a60948c6293b72c1454749af8b12276a4d5c9ab1366275423b89c4935726bc770847d135526be4d7847b13852c1623e8a74957f287423d8a06957b21ac423847710bd2ac655e8abf15623e1a577c29305f52af65778abd16092bbe5778afd08ea2ad255ec46f08f62af2582cacb08da2c127c3caf108e22ae27c2c1d50a193e0e29789ae85fb01c403982fc85270a4c14a80209bd301b46f44f818a7e141a7bfc2930b053df62b9848e895f12bc79c8c3c9ef733142454f79896e11cc36f8e7e9eef16840fb85350a493dd613f829c9ee712fc73f4f718a4a3dbe1fc837c9cdb3cd418a8e6c98a312dc2398c509edb0d9471c4f6b897e16f27a1c4271e853da60c983388e1f128c3874f67833613ba7b2c28d1c993d8e0ea850895d7161c2c48aea9ec3167c2c14f5f883e39127aec3151b0d3d6e10b82409c4f066c78c46d59c4e111a358c4b70b79145629684750b561b5435885149a47348c6234f598336202a042c03f01093d5e140829c9eab0fd40544f5388f23d4607c8ee29e9f09c411d4f4d88f23b8a7a5c3e909ed3b8e7148ee29e330c5478c4f498872053424c4d419a821baa471c46f11c5054664182fb03120542691c2811a453d1e2b08334999333242d64f458b7a157c2764f43897e12227a0c5730b813cfe32f8dd18b0e37422e3c3090b8d3cf620184f29e770c546fc4f398d460d82207c40f01513cde0c983369a7b34f42d54f358b260c542df4f338d4e1ba42de4f31995a363264fc3111a4e327c6c64f2f9a4a3cb66648d269e5714a47418ef39de61b9a794ccaf0b7d3c9e29785a69e4b0d8c71c4f2386a6141a790c18701ca0542771c5ab0d9e192c3488ee29e3f07341a9850c9e3b348c2d64f1b8ad60cd278cc64d19553c5e29a85069e2b14f42874f138d2a3c4a741c58f1d053c4e23b8442975315b42b08ba89e2303e43f24ab188e611f45584f0f884a38f2786c021052a3c2e21a85829e1303e43ea4f0789663a32782c7b906750eb621183ac9e07325c3524f018dc216aa3cfc4b708d60c440cd879e9d6b11ac07c819b1d6a1ea277fc40d09ed0eb607c83ac9dfb0d8c2864efb8a6a14221d6c58b0759394e72987a89df30dbc77bc1e30a193bd62ae85be9de71b446934e098a9e3822778cc9719551f1602687c49ddf076c286450f83b6143a776c47708f2232a775c1db0a113ba60cd8160957f11dc23c846b157d3b9e18d86e31dcb34bc2df4ee3998a110a770c47708f226ca76fc479101d3b762358c288f5f164c3d7407b815e01ea02dc0b900b5383e0278e0e88370fb420d4e0d87be3832342c2550d09) (q (ReplayFast.packedGroup 6 0x2d7a87fc179009a0ab473985f91a26346400681f09ce700240058e729ccf01ac0dd8e66a1fb115c7ce50fb9b262d7a87cc3dd07be2d545ad8fd320cd43de19e8ce49ae3091c84a8d711a6543d62318b5a994f159c5ab4bb38322150c5d984e0892707ec5a4449185f212440c890f516aa31cc2498461194e055a87ad0f505f212441fb81911bce2d64055804d07ba01b404a862700e613ac0d183311c161efc008801d1f9d43d67f7801d1c15399622b825701960fac0e78e650a2643b20e7c62f0c6634142e98c7d022a0444156800301b6178c5a8820b0312379c5a481cf1699399673290f384162d22878c00d03d943be288855a819303240545023826243ba7f9c3dd07be0f845aa8b5b16be01d483390231fe62d3a6afc249049e2d3c6af8b4ca1df0b045a58b1b023a0aac04483db16b20b1415c82bd16a243c45ab83931a8a3e742f0851121dd43c608e82ab01120f6c0988b1b05820b1415c8b4b1f3a36d42888d8907360e845a98b5d19fe1784877ccf3154933ee69c8cfaa1db084c5ae50eb87c22d7a874c0b900a9439e2b78b4ea1cb15bc871c20f169d09f60bf8b4684570274132822b04f93a460358e90a1572d343df8b449d3f07bc3658cf300023a7a1f6c19107da032c6f390ab18dd43862898db11dc1437e5a380d302de31bc5a84db18002002c6d84ff38a322d747f98c6921bd3fce0c283f706ee137c27a90de825b021c0bc8b4308c63fcc0968d451635437e2b78b569ab7356c5a14fdd86662d42686cfdd168e190c09780e5168a05d46868b509fbb05ac0b88b4516b630462318c109aa7387c2b1856516ae2d3c12f8d6c850f115c2318b5b083a0f9c2dd817d1aa5073e0dc81cf1a660a1c81d45178a2e160a7c5c39d1d812af655e8fdd1f1611f442d49fb8fb61f7c23c87e293d727ec18a831113d53f4e22e8461038d206e40a8fd31071205640a881a99070c1464150dd88f2268423c80f91179436e54988bf01f2269286ccf1110c1435e23385828fe7047c72447cd8fe61f3407c87e6a1ab02dc68150d398fa003a868c6031a0a3b6a69dc0ad1a75042601e8108a19f1a041d850cd808a0422770c25700ad320e641818905f506960d284fa902b3b8440a4f119e22204265ec425197a1222865c0eb029d3fa618a8fe8a1932884530830f1529431e0ad807aa18b066c66850c388523d82860c39b0a0d4216211846f0885057e0af9084a03b12ac1b5901ca17f0d946d54e6b9cd63b6285ec1fb04793296652848e8f730a0c3dc4ef780e601c41468c829767137c250849c8b67056c0cf44cd8b66199a1dbc01d086e2ecc8398496852b0edc2668496829b007411282951bc2152c64183f5029a0f1275dc3711ded030e11283051d76020e12080c3010542ee0eb8772a173076c3b94fb186223ec47f6503f862240fc7f650b787ea35ca85ac33f19c942ce06b8112a16316346848f56956b2ad407c88c6879b0f345d750af82f22afa856c0b9205d42ae03a854aa153069426984faa14f16346f850a5842604e2851c54d1cfd42865d9810b092d427e05b8d42a13b03c45f0509b89560dac2265015a02a0082811c3fb204519f610a806105cd0fce1fd83f30a890e661cc867d1d6d426602580b7212f091c04a50958bca350a33dc4b31cfd0d561a183b10cf60d526cfc42917c211340228d9ea12710a41104f8d88f23e32848ce31094e01142264c9b9916108c64d508f86360a141764da59b4a18ba846c0df01c61262845c07304ce409a552c25503dd27ee5528a3b063627ea844c3eb070532fe620830f197d421e25584549cd739ac71d4e519ca213da842cb591716056c5c7508396ba42062b28b5e8c8b189c322507f81b6044283ecfc9020941ee0e48228a0f3129c27d5077838e407a6cfc0dd1b3d41d614282eea0e7062c0a74047808e0d7c0104b6380d601a45b14639837218e22e7cb4f1692173c5a65071803e007414b8d389a5b05b4696810ea0df0f1c20c506d9016201c25b8810a0d714c42844ff381ca3fca833c3f1069e0e12831c3e70aa90ace026804f05653d2e1df8bb29d2b13347a584968bb7418c4a7852f0a5224dc4a68e3920c6253c297893706ca25141a9906b20ce251c64585db1d2941ae833894720c6253c237894508ea24dc834c527017d419e831894f20ce14bc49b5067a0c6253c2948377129941962e28666a0c70b943f850618ad639ba6e8c1f5015116062398dd08aff16042bf84689c5f153c2948e2ea0bf0f0c24b505d808e3eea82dc5c50b6132762c98c9d1971003e1a18035001d353e0258d4ea0b314746d0505780e6098c05443e982e604421e4c0c507d20f2404180130789415629f8508a0a714fc775503fa07e19ba33ec6910cf9414671287a8a09f02dc02a504d8bce0152743ce870dc9412e6578d24a0933b64823ce6b1fd94116187903aa0871b5c359856d09e541061d78544a07f197481d4d37828234da81ec0f9195540ee14182eea07304ec371503781f2111a81ac285061e0aba6eec3051bb940ce1b2870e8bab06dc2ea8ec69dff12a477f4ebb860a3aea800c4a1200139ee0278e7a8c8f01343234cb582d632d26bbc24f1aed3b462cc8ed0a06305b455f502f871600ac02a502d8c66179c029800503d9384e0348e129e0b3c14692502b8a0e3d8c1b4502981f234921b9c04506e5) (ReplayFast.packedGroup 6 0x2d5403687c4817b028c58d8201169602f412490e2817b2d1401c8b5707be026488740a380c600e45ab839316b1018e01c8b570132018c1ef8b5b0146447c58d40a396b208045a5803916ae018c1ef8b5b03222d440c78b43055a06145a3818b0bc60264275808d843234b2031c03916ae02640b480bd168e018c5a8818d031206445a185e316b613a45ac845901460442031c03916ae0264031811b1636023405e8b4704022d2c027816904aa025431382091686063c5ad84e90627068c10cc33321c508261008b4b00722d5c04c808d02d209546b7408d80722d5c04c8201169601a40468b45030e06240c58b4316a22d6c88690fe823700e45ab809904022d2c08d8069000200245a2818703122d0c5a88e591b89046e01c8b570236073e2b48b5c823702f45a3803916ae02641008b4b014a046c5af85191b422d4c0e7825516a206445ad902f09d2352a0e7c03916ae02640318201169605a402b411b80722d5c04c806304022d2c0b48ee0817b00e45ab809900c608045a581690bf605fc0c18b1b168a2d44034825500ad026605c80bd0625018e288803916ae08045a5820916363a6c5a38063074a0e7c5ae8b5316b2144c2758b5f039e00e45ab82011696013c0b48099023619fc343411b840244b45a5409980722d5c5aa8343080a433c34440639d362d1c01c82011696029404c837f070616bc009834906a2115c5aa83d300c601b408d8b431cf62d440c48191168a127c5ad8487155108261048201169609540f48b510c1a4492104c511014a2d641048b531b422d741f48001222108260159110839f01ac03691071699028e305868d080900e601c8b4f0412083c58d403984122c6c1d18209163608645ae80a50132107427180390aca2d7c0e78201169609241008b4b014a028c1058b49036e43bc0f641cf9d362d1c05d8201169609240b480a5013218cc31381a316b20ccc5a8813103222d0c5ad8459039d00e604c8201169609241048b1b00c600e40098023169206dc62e8da503d908661048213163508261008b4b009e05a420b8b5d04322d440c1818d031206445a38b43168a178c5ad80b500d20e84342820918fa1b0c22b82111d8a2d3c5a98249005618fa104c41716ba08645a8819116b606240c18b47016a0e843428b4500d208045a5804f02d2179c6a18b4904120252342c3e707c62d7c3428b54841308045a582490411086620b8b5d043236f2342c34f1d8108663428b4303022d1c05a818f16b605a419982190346139c5ac42198d0a2d0c0c08b47016a061c5a28069031e2d6c1008b4b04aa013c0b486230c42341433f911704322d7a342c20116960ab412a841716ba449c67a8b47016a3a846d38684a24f1824673820116960ab420b8b5d02d23a1476380b70d0b2d24104c209169d105e1008b4b082e02d45a3818102fe060c5a18b4516a20ab467a86850c1231f40028ce70bce449c2888aa48c1b33ac6a24417882e2d54036860d16b20fa61008b4b223e2d6c1cb8d450bc234543008e0f16a206340c48b43168a11642f183e8882f08045a5860d02d2105c1c3839b16a600ac8918b5f222244b61278543169944461008b4b009e05a431f8069168a061c0c49110a247095c8704417869e08045a58527014a16bc63f8511082e2d4c015839100aa17846798d01169a14962a18524882f31cc1e384171c62376a306c0a50132022488f8b5b07c62d543068387072241bc5a9460da22e2d7c044860d0bc2351288fc201169605a40c78191168644767428b50a22f02240498201169605a41f38b5b031e0644888cd5b16a118366798601012608045a5860d0a2234040f681ef169a003488b8b43055a2d440c18191168e44445ad5117831e2d6c1f191078a862d52306c6010c6e02241008b4b02d218345a8821916b6063c7428b428c1b060c0c6818903222d1c5a185e316b61b0c1f1845720ce2d5210cc089012608045a5816907c62d546ad8187168a150c5a681bb0431080688c8201097b02ec05b8313968e3a6c58d427d8c822d1a100c20304fa2d441258b1b040217a42eb912316b63454025911f0c1a180488b8b47062609ca13ed11f0c0209f40b4818d03122d0c2f1911d02222d7c8838dee862705a40c0817f030633d45a18b450bc62d44189830f022201a40a484bd0bf1447e2f0911f040344b45ae820103fa2d3c84f8b48a25b446405b912b9a8a44a61cb8b5884fb07ec13e512780a6016405c839116ae340e6308b5284fb2d2413e911899eb06040bf8cf484fb080c58d8029055602dc02985e10c0244941608b431a06445c13e8b44a24b06340c48cf599ea2d0a891c191030a445c5a35121840a2d2a88fc203163544760ff8205169e446e2b28b5ca23307fc5a7511783fe445a67accf51689445e5a78b1b16a20ccc12580b5222b07ec84a8b48a22707fc8845111a21a1b0a887ce13221b11645ac510b9c3e02a412f91098aca2d3a883c52108ae007c882c3f90709440e1a183b0a1cb0e945ae4e9b840617ee74d8b57074617ea74dc21321ca2d722fdcb4b1d3617ec5a681bb018e04dc01c80631692004c0118e630a2236946804e9b96be084c5ae856521c536f61088b4e9b23364408a45fb87f2031c0398e4704ce2d4405485fb04aa06140bf8b4316b60ab42f18dbd0c12339c74d90f29b7b36f45ac51018ace)))) (q (q (ReplayFast.packedGroup 6 0x18246738387000e096410c8b4f0112032217cc2010c161a3474d83a3168e2d5c5ac811b169e032405e90ea84330e1c003821900a909668278219800a07aa100c0631686007401c820116a20864048816d02e62d1c5a280eb01da044c1c282591b762d5c6f98b5f0742442c5ae411380c62d0c06a8457022509660648b4f003a0e146dd91008433018c5a180d5021d08060318b4301aa05e408741179b621b2a064c0631686013400380d5003a0324130825d04be096c5af8b4b16a22d340bc806b022e17e404c8b5704020e845ae85131c32339c3048dc484030df41bf84570a22395c3038e188193018c5a1800701aa007400a8039015235b406480ab019a2d5c58d8b4702da043c3238c7d00d200042f38b4500aa03ac0768387072a31ec5ae414983fe2d2a092c20116bd045e67c8d19022e35d470c40e784d61484072c1f9070a0aac22b8e5a812b0ab40f54063803a039c074806316be096404a806316be09ac5a58267169a09b45a880e5168a144417c4063812a018c5a7825b04ba2d345a582190c5e04942888d00824b02540318b4f04ba2d2c027812501ca2d140348007043205242fb809916ae097c5a8825b169a0bac0738301014e00741c2837f190e0e845ad8b5d0b76144c537421981ca2d1404a8063169e097c5a8825b169a0bac12e8b4b0376001c6d9406384322d2c0728b45012a09a45a88263169a0bac04d803900c60cc41998d69168d018e25e86390aca018a10cc4bd024a025405380e5168a01a400e821916b60f9c1cf8b1b0756144428990e506fd0eae25e8e7921e50e7e09280e5168a01a40038095014e03a4073801d04f20e0e1c38c7b062744a45ae427980ae353c891851100562d746d08b528433007410c83e116ae118c0c6911a843312f404a80a701d2039c00e8219163615942b38b5d16ae0eac63d4219824a03945a28069000e0254053801d08c60e141be8511070e015a092c095014e026c0728b4501d2039c00e801502ee05d45ad8b5118de2d7c01c910b08c62d7463c8384812b00e4092821916be02545a880e901ce00742c18d5308ce2d7428d8384843304942ad80e701d236ea092c2190132049210cc09516a2086415e8d0c84330fc40728b4504322d2c5aa83db00d2001c02785ff0c6a09e424383f716b509e61ed83b2812b02541fc809501d2039c6dd827885f3001c0dd8db684f3156c04a4259a1ae441212bc4632209025600a8039012a02ac04c80a9024b0fac5ab409596be03945a2817504322d2c0278069000e04940a480950c52095c22b80e5168a05d400e80150072118c5ad8b590b7613247068481090e2d5c5aa8dad081e319212bc0e5168a01a4003817504322d2c02781490bfe18d42fe86af003a095c5ad82590a262d748338381031a2d541ce8b57090e3b0c5a942598b76001c8314257803a368a0a4c0e701ca0f9c1f28b5b16aa321c833412596be08645a5804f01ca007400a803904ae167c2d0812502920f6c1f383e116b62d5c26f8c531b1105262888b5f168a05d403480070bfa02543578ce90c4e15542dd8b5b07e605d406a8015007202a427084df0902138c0d38149168e0c440d1425781d2039c2c14219858203a4073801b03f20826291858280c72d740fe8b48800f001c100806316bd080600e801b1bde1484148820080c7018c00342019fca4412047c01501963562031c24d2231001e5a5824f169a09545a8820905f2007400a80110526080412b8b5f003600e40038b5b00c610d4786846501dd018e5d9843909c1001e5a5824f169a095c5af854316aa09545a8820905f22d141748249169e00e400a82450402032458d8e05168e06445ab8093011e035400e84e9090e397430886151a2a18d433583b5098a001c22b8f6f070e018a104cb4b04922d3c01c8015048a080412a8b510152093c5a6801b192a09e46fd42019696095c1fc8b5e8323095c5af803907de357a0c7c17d1a1a0af45a8418d874236220c3c3e107ca2d5c6ab8b54830b0f8412c85f882370e1c275809902362d6c1ef8404823705a408d910082d315bc5ae411b870e13ac0c9809907fa0fe413883a50a32368458d80d316a640bc2f385eb0c4e1a3408d807521be31bc7ee81a2823702645aa83dd080902f61fc803904c2387c06440a384c23472031c0b500a90176876805d0692149c105850a80bb0fdc01c8fef00ba2d2c290851d16be2d7470f856316ae032c6e8405d80ba018c5ab83f71d362d1c01c8e1f0146091412480c9169d028e7f7851107ee0df422b8463168605b40468b5101323a447098b4d09222d1202ec06316ae3a6c5a383f706fa118c5a1816d08ba115c7f785110072024c1f083dd16be2d546dd8075011a2d44637826d1b220aac197805d052502361568ec91549018e74d8b4707ee0df42318b4302da115c7f785110072032c0318b5f07da2d4470f82ad015204541338609169a339c70c40639d362d1c5a1816d1cc900e60b48201169600e45ab809900c6028c58d8e9b168e02f45ad818f0322062c5a18b51168a178c12a82ad00d2191c1ff808c817b00e45ab80a316363a6c5a384e907be02641008b4b009e05a405e8b43031a061c5a88b4504aa01a404a8627062502f601c8b5707be028c58d8e9b168e018c1c3809904022d2c05280bd03122d4412a82ad041214441c185af08ae) (q (ReplayFast.packedGroup 6 0x28c5aa80ef16be023c5a78dcf0bc233cc0898b51024a2d1c8458b4d1a560aac15686431685049625e804b000e00e40b781111ab62d6c2318dc6822700e470f808f169e12f41369027081e314c5a3811116b6364c1bb841a822305c470840ef81462d540368b4b03222c6c1cd8b530742387c1c383eb07fa00e41f280ef015202ac6f98279168e05bc0b8816d02d62d445ad8b43168a0af460840ef96ba2d2c28983e500da2c6c01580390136442c5a880ef169a096c5a784bd1b9e09e42f0817919e62d0c0f780bd85563432051cb4b16360e6c5a9802b07422d741c380a316be144c05e911b169e096c5a680ef9a0233cc2f08058817b0e845ae8e1f007235b488440a3869e0e845ae8e1f07362d4c58d83eb0072023c5a78dcf0bc233cc0518543169a43bc68040a396360e845ae839b16a600e470f808f169e373c2f08cf31a2a12f4136826716a22d340358d011a5614441568b4304ae2d6c7078089963602241cd8b5300560e1c02a85e70c4e178467980910126387c5ac800700720f9c5af808f169e028c0fd8b4b017a09b41338b51169a356c69582ab0c8603265a384e70666068a05ec0391c3e0f9c5af808f169e0f8c5aa808907362d4c015838700aa179c31385e101222d648138b4709ce150c0d18b4d06620ccc6bb8b508147023c1d083eb042a09ac02f408f81a2028a02ece851695015e70f803900ae09846ae4057968e2c6c5a78057169601745a8833316360224049911480bf14842ad405d968e2c6c02b8b4b07b614846b9405780ae0224048809300721b0475082ab16a23394197833105d201742f18b4500be138c0d18d9300c7189c288902c80bf02441ed84df09ba115c2408d3f0d85017617b8d9309fe36ea02bc26b04da2d2c7508b50800f02f40038b4b0a4214745af911316b9001e02f8b1b017a144406482ab00c62d0c00e82ad000e2d44043817b02da05cc5ad8b47168a0fdc19f80eb01da1efc5a68d0119e617841c18d44800f007400a801100c62d0c06482ad16a2001c05e851100ba017c58d808f055600e40888b4f067a0c941498d6d16ae02647488b4d0f7e2d140778069086a1b1c02b81b7070e2d24115837c8223018c5a1805f1636017405e8511000e035400e84bd02260fe48168c7d0222115c1be83871b62015a089c00700ba02f42888063168603241568b51011e2d7c2b28b5d017a146c5af80c9055600740088015003600e42b38b57031a3c34197408f84be09945a78b4d097a3a4202fc0c900c62d0c092805f007202f402e806316863a6c5a3816d0226023c5ab80990a22083c1058213169e2d245ae8e790aca01a45af8b450a3e32a2089c51104be07d41328b4f16962d3425e8e6680bb044c58d80c900c62d0c02e812596a20ab402fc203169501760898b1b07b6005401c805d0152379c136854680bb017c065805d16ae0f7c5ad41138226022404883db017a14440318b43000e035400e8d45070e0df422b811118fa40b45a5851d0625044e028809107b603241558063168603542f0860119e6044422b811316ae0f841ef8ff316be2d6c0928b4b055a07c45a890f701a5044e00e83db01aa02440318b430bc21804088845706fa032401c83a116b22d7422c8b5b02262d3c100841309bd08062f08cf307b602f40f88b4b0a4242020f8c0bd0a2203240318b4300720ab46808b511bce2d32089c0631686005401c8200817b018c5a180d5003a044c1c2837f08ae02f45ab83a3163607c40488089022233ac12c41f1803a044c1bf80bd16ae0e8c58d839b16a600ac0318387070a115c5a180d503e22d6c0bd811118fa179c02c41f1817a2d5c08980c900c62d0c00a803903e22d3c100cd9b01a22d4468b82ad169507c600e811306fe02f45ab83a316360e845ae80631686005401c84bd03e205b40bc8b4716a237cc637910b16bd02f60898063168600541008b5b017a05b40bc8b4716a238145a7811b8ace43ea05ec01d02260e1403180bd163602641bf838708ae2d0c06a860d022102f600e8113070a2d641bf845700c62d0c06a8e9b074a2d1c5ae816d0ac604445af860b017a1a3408d8b4e840302641fe801d02260dfc1c2843508ae018c5a1800701aa12b40bd83df03e22c6c74d83a5168e2d745ac846909f233dc273859b006e14a43e041f1803a044c1bf8387070a115c0318b43000e03540888cf718fa0004826411380c62d0c00380d507b60fdc1f883eb16b62d545ab817b00da026467b806316860fdc8868b5a8193018c5a1800701aa03241ed83f707e20fac5ad8b5516ae05ec0368099221a344a064c0631686001c00e803904020df41bf84570a2203245ab811316363a6c0478b4702da07d46c88b4a822707c45a784bd003a08041bf851106fa001c5ac811318fa179c8168b4b0a3a35fc5ae41f181922d5c00a803901a2028c2fa854681930074100837f0a220df4003809904322d6c5ac805d16360be40898393169e182463e80c919ce179c5a58055000a07c217cc01d04020df45ac811318fa0e4c2f383008433026400e820106fe14441be843508ae018c5a1800701aa05ec1ef8d1300d239cc5a28b4b01d60822100c387040231f42f382f9163608645a580c9169e0c0625e8d4484b30e841cd8b5d19fe2d4a092c3e10249032601c80c904ba061c092421985f22c6c1008c7d0bce) (ReplayFast.packedGroup 6 0x2d1c5a782c1057a0b1415c8b4b16a23e74124816f0a223a7a043cb59000e00e4093812320460aac02c80ab013a026458d8393010e2d3c0668b4703fe0af416282b916962d447ce825502de144408b408781320ff4003803902460164138812f01a50166051805907ee04945ad405980b2028c05e8b4302f22d440b98b4500e205ec5ad8c6f16be021c65340bd817a021c5ab80c900b2063c5a5824901322c6c0038039024e0aac07285e119e607ac0f780050a22419c6bc8b5502262d4a072c0bd010e2d5c04c8b1b00b212f48568d4516a60e1c6a340bd810e2d5c04c8b1b00b2063c5a584bd007202f45a88de7169a03942888d0119e604b62f0810f9afa2d62072c0bd16a2028c0438b5700b203945a1817b02362d6a072c08716ae032402c84bd01322c6c2318b5916b60e4c27281f10d16101205ec0a302f205f407240a381462d34039808716ae016401c80bd0152099c88040bd810e2d5c02c83f92201028e0438b57019201640c78b4b0492026458d84bd009601ac74885f90a2234548568b530692028c73191008147026458d8059070e07c2043c0c900b2063c5a5824901322c6c25e804b00720fac043810f1c3e02a41338b4d00d6028c2fc8e911a2a14446e78d028147021c1f580391c3e02a41368b5104ce2d340c78b4b03fa05f40ba816f017a0e1c5ad8b45168e34ac316812c810f026458d8059097a028c2888c6116a600ac0438c750d05021e0fa83eb014614441bf8341010e2d5406483b0840305b45a340a3810e2d541f5803903ea08040fe8de7169a063c5a581bb0192016412480071a0218bc68286811a660ba41d984810286028a100c08716aa01b41098059031e2d2c12484bd010e2d540368099163603245af83eb04f208045ae851102222d62109c0c900b2063c5a5824901322c6c25e804b0d8e001431f420196be159402c41fd96a205f40b78b5b18d22d1a0facb5f00b20e8488d408796be032402c818f1696092404c8b1b097a021c5a881f520ce16bc1c383a116ba055c870846302fa2d6a0fac18f007233f402c827116be021c1378b511696092404c8b1b097a001c28881f506ee0e840ab81270b4214920facb5f010e2d4463980c900b212f40c78b4b0492115c87f8b4307d6026458d902d0c520a1a043c3eb01322c6c02c818f169600e46f3910b169a2d741d085af0a22021c6808b5319e600ac2f0904f071e2d62064c03903ea0f6c02c818f1696092425e8099163603240ab8b511bce151a0fac1f516b601640c78b4b049212f404c8b1b0192055c5a88e1f18dd07d602c818f1696092425e8099163603240ab8b5100720f7c1f383e316ae2d7c5aa826d19f9032604c8b1b00b2063c5a580070072032409081230556117c2318b5916b60f7c1f383e316ae2d7c5aa810f1c3e0d3c67e839704ce2d346958cf30bc2413c6e7802316a63f7c66b8c608193024404c8b1b00b212f400380392046049c2318b5916b60f7c1f38b5716be043c70f83971ad607c45a88625025e032205ec179017a2d0a0c7c18f04d62d7c02c82052235063e0c78b57007206d61f58e1f0151063e02c816984e208148738b5c824b063c0bd8b4280b301645a74087874e41ba02cc059010d044e1c5834321d2178433b83b080b3052402c8e1f0072144c0898b5e80b304945af8e1f01322c6c01c8169169606d42fa80a9169a01646808cf30bc244aa0b4c12516be097470f803902d106d670f8039014e05a66b6856316ad049670f8039022709846b340e5a1ea2d0a065c24d0bf10266871809901ca2d7a04cce1f01322d5c065803907d602a425e82711d362d1c133826d16a20ccc10585ce81cb084c88d4099842605a202ac1ff16b20e4c1fb804b00722d3c02a838508c63f4c5a183010bc23454300809901ca2d1403881130151026604c826904c609ac5a88b4d16be05e4035818480ab0d245a9802b069e2d545ac839307ee026402a856f024a2d72089c1f5169e17a42eb85e10c6e001c0da8b5103fa2d0c16086bb022605bc5a341fd8bc218dc0da8b510bd2175c300809d02f2044c15582c3056e43f408a41138156026c08981f921f237cc13e41b5813607ec5a480ab00720aec0fc8c3f036a35c45a641f5892600a4055805483e312f46b1418d96ba14645af4157968605e46ad41258bc219dc1ee8da122062d4a088c38f16a60fac6d0410f96ba44845ae8087169e043c5a384bd0072013c1248213041a2c6c5a481b71b4e350c15585e10bd218dc67985d703da0494320851116a2364c6b88b5b169a0444883412584da19045a8410f96b2033c25e83ef024a06345a685e10c6e055c0878b4a831b3a6c58d83ef1a8a0e3c5a985191b41055e003803919e634ac155864316860ab45a8826d067e35da092c0392115043e01c905703fa2d346448b48811b0d247c5408784222d7202ccb1b097a2d3c12e8b4b04c22d7c289825b169a340431986290cd2097c5a880b5168e016409780070072048c090845708c60aac5ad85bb1aa2132418f82e90902028a02ccb43097a2d3c12e8b4b04be2d44156826116be144c12d8b4d1a0233cc2f0863318fa02645ab8087011a043c22b800300b20e1c1c88ec516a5044e0258c3f1d7a2d345a4806b04a200a431f40ef9c162d12051c1571689023e1d08b5d1c3e0e6c5a98b1b0096001c01c8b4b0322))) (q (ReplayFast.packedGroup 6 0x4242137c0c5079909a62c5851484cb12a471b4263851e335a130ce9d157d097e2a2854b07f23b4a021c0431981097605785b284b7041408380450e1d09660b9907e84af12dc73842558abe3d7a124c5030b9908ae32e90748433066c73542158a7e40aa109c54f0651081e1b182018a7e143a0fec5990a6241ac0fd8f7083f30d4c71c41f58ada0ce20f8d0931c6210a4094875e83df34a47f641ed9ca2106427b41eb81f205820e7cb13028223e20dfc4a507760d741eb4191952a03e4460418f8a9615140c6c2670ab5061e0358d1a82f70b541658106825313dc09484fa82d30a0c1504157850a15ea0a8c4310711014e14d8ff901b236347fc80531911053e2b881499c6a151a096cc9d0dca1bac325865d0cea34947f68d7b1ff1049e7168cc2824b2a4c16c883282470c44690400d80561434721803f04620032090cccd02371b9408bc65d0d46335208ac14f02aa062c24b4113813636e2088c7e1021f217407c880c81df3f6c2d540e58b920c0a069c30f063629fa067c0bb06660bac31c40cb860a08940a68150819312cc70b848a817b152c12083f51cc1028e112830504810266214842d201d025e7ab8caf1e6902562da85b7215102462c3858d144e0b54434408f847a090c2db854307a9022e00e80130209022603a826b1ea9021e20681b2810303e465e40639096214423c885480bb10a484d405b81f2333c22340598a9a151a02bccaf1971015615884591971014e3098146807308942a5402b877e152a006c081018a324a005c1db1df5002605d80ca800f205440d831506362072002c2ad0ba9000e2ad83f50a9500060008b4b03fe000a000c00103222d5c1248b4f0422073a001cb4f0002092c5a88247169a09345af824916960aec62a400180b6016405580991636000400480031be60f7c1f0800716b62d7c5a58157216a2d42001c0010132003402c80d3000a2d545a3805b16862c6c0158b4b000617843008cf3011e31cc2d784570a2243c4361400580b62d0c04c83e507c60012001cb4700562d2c02d8b4301322c6c006805901a602ac029800b04b2000c5a98c611d8a144422b902d18fa1b0a015c49301322c6c0068b4f00120164055809b0072350c2f085e90c6e175c0158b4d0c8201745a8402b801a2d3c0048c3f18aa028a006c0090002024402d8b4300b202ac04d8099163600e4068818716ae2d7c1ef800716b62d2c87b911c8013000415580091696024402d8b4300b202ac04c8ced16350026155809100b62d0c02c80ab01322c6c0fd8b49000e2d5c6f98d430bc2180408a84571a0e2d740048b5f0a42015c700808916b5002602c800716ae0344884400781322c6c1ef83e116b62d7c2908054800b2d7c02b8b5a8003016c5a1802b040200ac00480011696001416380591be6016c5a1817b16b605cc5a28099163601545998208800b0164015808b0bc218dc02d8b4302e62d140048001169600140068b4f0156026c04c8b1b000e00e47058b4d092601760dc8d70805700240008b4b000a016405580991636012c31f8023005600a40438b52800b001c035806901de2d32000c059015601745a780630662179402c80ab01322c6c029808b00020012031c05d169e0024031800500b2016c5a1816d168e37cc0bd8b5b001215bc2b3818d0235022e02c805b168605b45a380bd1be5001602e8b4f00b62d0c02c80ab013a026458d804b0cfe17e431f8e930bc2346400284571a8a07b41c38d4880c7016c5a180590156026458d806b00d2022c5a68b451d5e33b202ec00900b62d0c02c80ab01322c6c0668b4702da33b4155833d001a01ac03490aa801b016c5a18059019a2d1c0b680d116ae02ac04c8b1b009619fc096400980b62d0c02c80ab01322c6c5a8817900ba446402c80ab01322c6c025805b16862d440bc80090bf2346467c867f0bc202740058b5300c62d2c15686cb012a14440068e5708ae35e2031c05b16862d440bc80991636012c02c80ab001219fc2f0800b16a6018c0118029010f2d240df8059012e001c1a4802080c7016c5a18b5102f2026458d804b00b202ac004863e8017026458d802b00c500265a8805b1686000400580091692018c2f08cf3012a07ec5a5406380b202ac04c80531635002602d8b5100b202ac04c8b1b0012055c5a5400980b22d440048b4702d237ca004c099163601a45a2806d16aa002402d8b4302f20164055800700720ccc6a185e10bce053c75986650c02189c1748b5b0d86068c25b831c80b70164031808700b6168c13d80c9051a117c2c140c9819e2d2c0648cf300b60aac6958b4d00b2018c6ff8b491d8e360c5a840cf8582016e03181490072001c09080c90d56016403180cd168e03445ab808708ae02ac04d80991636118c5ac8b5b02e2383416f8207065a016c5a48b51062e0c546d340c98bc2016403180d116ae02f60558099021e2c6a031cb59169e02f45a5824901322c6c02c80ab019e0e4c1cb8b5716ba03240318110819f021c2318b5b16b2026458d8b4f00b202ac0f886250d1603245ab83df09ca1012064c08708c62d6c5ac8b4f00b202ac0678b4702e2139c0d1833106662d4415e8fb8817b001c01c8c5b169e021c02c809b023a117c23381c703f237bc051c51d2105021e0038039024e048c81182ab00b202ac04e80991636021c5ab8df301a2) (q (ReplayFast.packedGroup 6 0x134c1d983b106160c242db85b5035a03040d9882e87db0f7436943a382c2186c30b8c9719423dea0d9c4d302260cac27a815309a220e40c983a321b2409457d805b06a606cc57143a3832610a413c8e31020a03c464280e107da2f740a083a31626166c2c143ed9c6203c4214875f05060c3c8128a270b460b2482c86671626024471943b3861620421d8c30b060a0c241d988911102220c1d883e9111d0ec62db85b507610fa629e906487bf39446b243b38b6a16dc18483050616014c1d943db8852318c3af43bb9e220e7a1d9c7dd0fa61f943ea83b30b3641941dd8d9f085236ac5f0827908d2022c1ce810507ee038463d43bba0ca0c4414183bb03263fb43368c4b0a6238243f043bb862213ec25683bb0dca3b641e6c2d70fa10eee3ed84250cba1a8c1768489076f085c1dac3af0a950ece3ea87e3076307bc18e83ab8326401a0a1c0bb02850e9e3488e2a87470cdc33786710c961b446fa439f999e38aa0a1c2ef05da050c0dc8d9882ff16dc2da8e5109f605fc0d6439b90be1f8c07c880e872f3fd44cb439193121b8c4bc433f992e0cfa1c1ce771a5e0be21b4c27104790d061888ffb1ff10cfe86d8d25134901f6057807c86270c3c83a42a986220c3c451425b916a11dc45e422b9fda432419b41bf8fb64364419885b00c7066c7f64057886208aa029c05705ae014c19f84cb095a0c1412d830b06120aa403181bf07060ddc575834106262a0423c8a848627149c2d486cd18960c4c73b83928683293423c8a528627263473b89be837f0e0c2938391037e0c4c5408a4d119e066c1cb41bf950a06fc52943138a4e0e447a9839e80c70aa4029833f099612b4182805704b610c42db901b06160c24802836905aa018c1cf834115d616ac36b86b3062620c21b4ce3919ae0a441b44313837e3d9c52941bf87360c741c9405380ae10c40df85b706120c1412d833f074618c42d783130a32149c18584cb05b23d2c2a3821700a6276c4d58f8720062b9456b847715590c4e02b8431060a096c19f83a31e960c4a1d1c4d7074506fe12d8057067e0b5c2658abd09aa002c0df837e873f22a445b888711aa234c141839e874b02c436943a3a196392a1cfc587063a38cc52680f911510e6e4c6831d137d0e2e0cd8fb080a7132c029838391a60d0656b89bd01f20d02029c38300a60e6c4c641bf80ae10c418285b7003e007400982c71f7606fc7254053899612b421884811fae392c163827f1bb6149c1c885ad07161b3c36686d9039a192c32e8691189619d4286829f00a60d4c46a903715b10e6e5268f5111510e5e0f7839395ce23547a98ad8837f0cfc26584ad060a015c21885b720360c2c18485b50a1a07346c081e31fbe141c0df852707160e464cd898d137e26f418886e0871709fc1c58aed15ca29544698a890336404a1c5c27f1e390e0e540899b1ea222da1becf3f05f1082610482c8867f015c21883050b6e1ca46e48e4884c30f9c13041ef83de330a197cc9903d50c0e07c8832843314f477541ed916629847a98a70825b1f4c07c882280af096c1858305061216dc2da830300ae04b41cd8383131a293445480f91c4e3c641be8a52825b10c45198dcb077e0e247a5818f09ae432c7b0405786060c1418485b704b60c2c09681ed05520c6c540899b116e086407c84ad00ae3492154c207060a16dc0058dcb05720dfa115c33f092d07b62188397151504b6182830b04b616dc18181ed08ae12041878219095a04b41c98382825b0c3c142812d1db108662188729092e04ec6e48d1108d207341a783f120aa31fa0f6c303061e16dc182830b03da0aa44df88870432066c2568e3b0e5219bc09d822a85530c14185830303da16dc21882b9055212b424b8207067d0aa6187843105520e4483a42a98cc2198c32e86b30dd619bc76c889103eb066c0fa84f083db16dc21885b503da0e2c4eb859307123d2c01584ad02760aa20f6c4310b6e16d44dc9001099613dc0f68dc918c60cba1c2c0eb058d0c0e18483050616096c1c28303073710c41cbc3890727372c21884d7077e3d2c2a286f7031e432c28b8508872304ec7a54303943227cc507897d11320c0c4f143858b6e16d41c28a1913e6283c4be889913c6284c07c84cb09f6064c3dc43858b6e16d41c589e9130616d419e838487170ae46e184cb09ee103419f4385801a2ddc1a98363143a227c503805a860703e4181438395b223544df8a57143203e4140830f053e19243258d0f0cde411419b813b0336400457342199db2086437289b90cba40e4800437d83263ffa154c21705510d064de88d314aa2a24572830315d9096e2db870f06be096c1a09005044602342a3425b8b6e0c2c66d825b211a11841858ebb20f90d06218901b057a2f8219fc4310e52372436442b5856a0c9a19ec59b082907b621885b70b6a07b2197c3a10a0d0a568258e7683db132c14a81ec80a70a0c7fc8053064b05647f6405385060c447fc8d311cee05dc029431f86a6016a18ec3111e010c4e2848ddb0ded0c0e0cd87b886033ba46f182f9862240ea17bd07505da09643038d0085970af476642c7822a1272161c0eb02a90b0618d8cb8857b03f4080802084bb05ac12e41f1894e07c215dc5910d610ae61dd83b6853701ac84c429589423a52143c4ab1f5509f6250829484f7019c5b142798852) (ReplayFast.packedGroup 6 0x2d401d805116c209643048cf918fa339c31285e70346017c5b982351a862db202fc3050612427c1998b6d16ea08bc0fd832716e236545b7405189ea001c0028051004a138c26984d1005a00ec09c804b002e014c22b830b060a0c2403783c9046608e411b810904de031406a80a9048a01e402f8d0b009601a45df8c2518162fec6118259068606e40148d8480f301a46048bf9183630645de81b921a6096202fc0b502d60ccc0d190950c4a2edc67c825880770c14184811d02560c9c0008b9f046608e411b805e805b014407884630271003e154803b1181001601284f5000e138c22b8079001e001463e82590059003e271800709ea009403c80d900d2014c22b830506121894311862119f2183c12c800f02b2024c08e8131064e2c7459a82331b3a2cb2049cb2516c20f2411c826f178a2edc5e18343006638541018bb8800b138c00384f5004a01e4002802d801e05ac0ac819f017600b40988b61046e2ef2007cb2902622ed2002c63d01b203c401284f509a601a400384e300a6115c1828309009a04340b98139012602ac1e48239046e09bc16a8203064e00140a280b317ee2fac0078bf48167067c0d080bb0552305a055c13b060a0c245b5815f033e02ec5b9822d16e23b6c69a8b74812705cc078813b09c6024c5b5815f033e02ec5b9822d046a2dc40dc8b6c812703c4086813902e6138c1828309079208cc11c823704de0b541018327000a024c5f580c717f1024e0dc81b7180101e602984570126096467c8c7d0c4a01e40558135163a08cc11c8b2d03722caa055c001046608e45ca81b9172101e603c809302e6036c0268069016604d45c780ab018f02ec0cf40b3963a0f2411c826f16762cac0078b38815701a409d815f079208e41378ba51722003c5d14079805a04d40008237173500b658e82371661009600384e308ae01e40ad816b04ba01ec312802d004a33e412c8093812604ac09a8b2481272e140988b2280f313d422b84e300ee04ec03c8259176a04c40958b2902be1b7203cc0770276180c04985ef026a083c105815f17e201e45f54017800e0c2c18283090b6e367c20985b503e213d471884e3026a005a01dc31b1129005e13780170075024e67c8c7d0c4a179c12e8d8f1651005e214845708c20d242c180fd056a005c15e81c70392024a00bc01700e60a5c15b809381262d845ba8b71043a2dba049c2eb01262c945da8025218d024e12c8cf90c4a09745f98bef043a2fb201dc26f021603f42148bb117a22d9c0b680af08c231841a490c3056a00ec00b8297056e407a01dd0770579001e029845706160c1418485b70b6a001c13c8e3108260414045801b002a035406e80e101be024c5d880ab007609bc0ae8b2716ce0ffc5e840ab809a104c13c842909ee14045f284d309a2044c71f8bc10656380c05580c716ce2f745ec8b27049605e401283ed17c6397c6cb80b317d236ec1bf4093800e38c41858279020a038406e841300a616dc2da80cf02ba13dc268809321863682049c3090616014c0038e31019e044c2da85b7036609e408280dd02ba13dc26884d317820c14195801b0116005471f80c71c060384209842909c6024c156826b1cbe365c861837e812702ac22b80932186156a049c09316f62dfc2b78b72812706b40498b2f06061afc2f9868d080a0e542a88c368607309c1258c1c84d7306c6198567185d06b6175826b07ba06b2175c17502e62efa0d6cbc7167a30d40b983e503590ab66dd855a84d706b459e8b310ade2d020d6c069009600942fc83ed19f22f1c6138c1d1cb60c54670415d98be0f6a067ce3104f204142db85b509f611847e44007800e118c06740d790b203e440440cf860a014c00384d302a60c2c08383b1061216dc2da80cf1b060cac6fd81ab04da14040af83c90a91033e1828053000e134c0a984d10616041c0d983b108ae0c242db85b5019e14040d680ab018e03040668b8d02ba2e2c5c28b230002035c5c982ad07f2396a0aec0e706220c0c3ff40e7825a1ff206bcb8b170a2e6c5d38b23000205d4026824b004a0fb45d280b30d7e2eb42f88cf91fa60d3c07340cf860a014c0a9830b020e317c0af806f079208cc11c823704de031405480cf04d61522067c0cf000a2f445d88bdd17ae1b145ea400580d2056406c8bb517e62fdc5f58bf517da01341a180330009033e5c78b8b173e017e5c88b95019e2e6a003c30b020e06cc1d8805308ae0c1418485b70b6a05fc27b84fb07be044c052818103060ecc0348007177e2e3402680db04b20f24119823904de31f46128c0b17f6308c0dc800e800f0c2418281b302fe16d42db84f709f6044c1ef80a50302060c185805307620ecc2bf8107000e0aac2d182c900be035c5d5815d16fa0f242a240d780a6115c2dd8bad179a057406b90b31702180c1e482330c1e30cc60a82eb1cb90ece2bf8be717ba16ec0038be90b46017c16441b38762014c1858305061216dc2da83b3036605fc27d83df0302060c2bf8869105e05045ee881b1c9a0eec43041b38762014c22b830b060a16dc2da84d302a606cc28083f307ee21a40a0840f0826041c86c8b8a882710a43af440f807609bc593815f16ce011408280d501ba2ec41ffc6c307f3180c2f786be87ef0fcc0d9830500a6134c0a983b117a2050443443f3860a20ba0d9c053060a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa007c0010612009c00782d900762a54553847b14fe1034545403b8612000400782d9004e014c01d8a9b151a11ec53b840d150500ee01d84ad0612024c2bc842511720504059848d075e0c2400782d9152600ec25683b705e6198c3758e7f0a9a151205ac2170a9502ce1858309133a003c16c8a93007612b4059409380760c2c00782d9095a0c240498a93133a22e40a0848b01671aa435386630dd2376473f80ad842e0162049c03b001e0b640498026815722fc23d88b48127134c25680010612024c055847b117e1e240a0848b0d4e2a2437484111c823a0c2ac8aa281570c243bd88b514fa050424586a714e61ba420890a31c81024e02984d3081a319470f8c53043e152a01dc00f05b20c241828001004e31ac51a847b14621034519400f80a60c14256830b061200ec172800e811305042128c8d1a4901ee0a084250125003e182830b061202ac044800f00f622fa044c0ad13ee02244fa40ad863602b4549806f151902b62c9831b0112267c2e080f91d0d02ae1858305061231ac45289df131228d403c8587050203e43248ccb1896001465c4089884a050424586a50d52325c30f86630722376481d828301f237b41288d55054100ee4ff88c1147e269c54e8a95032210940a0848b1de21a92013c4ad00a60c2c18283090b6e16d42808193007616d418482d5000216dc280819300a60c2c01382e50111024e7279074811331ac45f89a515362a4c4fe814103d6378c371407993be40f44c440278612161c256805300f2009c007807b9d1a012e2938eea804f0c24182830b095a012c7468fd10636009c4bc404b86120c2c2568005009501e61858305061222944ef8989146a0a0423d80f9199628c41bb85291475012e025899f00df0504090404b999a1b9432e903b004e0504546403b918228fc4d38a9d032205041d1402781f2349479786491896157473f4007824a269454d90db073d000600082d5000d009607c8a5e8003001c2db85b5000214040d3819309ee1344256830500a602540a9845706160c24193802520ca04cc09781371c62009c01d806f17162c8c5cf8b85174e01a40ba804b0172096467c8c7d030a179c5d690ad0a3236845d1406f80a239ac02fc977112603e44f24051932e22cc07c8a60807712b422b803b00a201341878bdd184e2efc59a825918fa179c8568c230a623682028c3111fda2f746138bbf166a19bc336806901b20bac05c865d1896170c2e083e10aea33dc12982ec809b261c45180f9144100ee5c58b9f001e0c441878141144d009e0a9803b002e009c44a897913ee27d407c839e804f0c6c5ee8c27173e2cd401380b906360a146b08c9c8077054c51a88a50ece262451b80f901522e2c5918b85174e32f4122813f027a37a2012c5b5012a0c9c2db8501032613dc2568153004a013445289df131231ac51f82810b1a00ec780404d809a27bc4f685870bbe158469e404d9cd6265c53888b3050237e42c68e3301e20142012c193004a01341878df917ba41240e7404d804a064c0268a27130e228c0a08bdd074604cc028c0f91c624322026c31d06222284512814117b9009601289ff13fa22544bc85871e020a0c01dce3301e203e47188fd0804b04cc718801706361ebc86d8b9e802f2a744d38a9503220e7a002c305061214a400589ea8003001c16a830500a6001c04a81530002001411b8b67046a2f4c01784e306120c9c5ee801717a205bc03d80af02be04ac09a81ff203d005e0008007060a014c04a8153000a08b45eb8bdd04a208dc13d8b6701a2115c18481b1026604bc09b8be717162ec459b8b27215e013401480ad19f2005c5f14005800e0b54003830500a602540a9800117b2138c22b8309064e2f7412580051fe2069c0d88133025e04dc5f38b3717162ec45938029157e013405b8be319f201b400bc3e30bf1001622b824b000a2f44099812f026e2e2c5d88b271bca33ac857400582de005a000c0070b6e16d400284fb025e000400385b50b6e00140d28e5109c6014c22b8029004a09d40da4025983e306c0128bbc8003001c2da85b7000a069427d8e5100a600041f580291c8e152a012c17700bd000600385b70b6a001427d84e300a6115c1848001079208cc11c802502ea04bc01d806f00a2304c02f8bba80df2ffc5db805f890e0f8c74e825880a3115c0dc8edb0c76345467c909f04b204dc592403b981e2ff45e281b921a20962012cc29184a302c0bb848707c61314356862919f20a6c12c8b3518e22efa000c0070b6a16dc00281a509f63944271805308ae00046148177025e2efc12c80290c163094335848707c61312000c0070b6a16dc00281a509f639440128000805b074c0ec8020805316d402840258162092c0ba80070b6a16dc00281a509f63944271805308ae04bc09b83eb005200b4012803b00a333f41a78c651dfe087c2a385591b5900ee5e28b3b1d4e300a016cbc9167e3aac602402984e2415c85e402580d2121c1f18fa11c26012c59240018496115c5be8133025e04dc0008b61163a096405b8c7d1c26179c1f183e719c62de45c0808916dd005e05d82730c8a068a002c02509ea01a400b800700a60c2c002804b005a00ec5b58b8f079208cc11c8237021209bc5fb8bef17d62fc406a8bf5037200a42e8909e8077138c00384f5004a0014016845702d6) (q (ReplayFast.packedGroup 6 0x312c7da402981aa0c2c1828025000a163401484ad0aba3a34744899680530c241f4830b004616d42db82e7012a03542a6805309ee3944014854481ab0fa4185830500a6009400785b50b6e0c240118005064e04740908ba101aa0b9c256809509ee394427d908b0052152a090c58d062a0e5c8648a69023f0a042128cab1996193c29386951e46111208eca71132a3a1c79a40d586160c14012800f000a163402689970502012c665404da0c23bca012c305001e0fa4002830b01e238c402883150b26009402685bf06521bac33a856b1f65013618a804d095a39bc2b28e8c804b265401288b0809b16dc2da84fb032600be2ae90a6800b0fa4011800f0002014c1858305009a00140788e3100bd0016007830b00460c14029800107d201344bb89ed0b6a16dc4f78587000a13ec0c9811f005e3bd4055402f80a60c14011830b0002003c1f4804d13ce16d42db89ef12ee27b400280d50986130427d8193005e0cec337811d0ce100be18289ed13de00bc36c856b1a4d00be18289ef061625dc449861f0ca2059c15183050ea600bc18b83a481ab047c73f84fb0326035433786cf0676159469340d58a9a192c351829f0af20482002c00f0616008c182805300020fa4026897713da279c4f784ad01aa047c73f80050d9e192c662812a800b0c144f780051a4d04ae2a684ad0d4604868208488823f1b94373811d8c961b441518d2702270734085c5270a1103567468ccd0dd619d478d404d8b6a16dc0268311021612b408e8113052a2284512814101aa0be2089c311023a138c0788e31022504764c0887f00de2612089c11301f2047450f81590705044e1418311113a1c0c38088a11136161c73b842501ea03ec37286e70dd61ae4325865d0d4619d414e84891fda34c41a3814282170c442da85b709f6064c08580f11c62044c08e88a10156161c2ae8fb0823b03e450d8141207d044e0788e310b6a26144bf847b12f63bfc4be410b86221ee44c0887f130a050466885870c2e312c6508d0f0b7e0bbc66e854d0af2085c24783af0a91013651388a3130e01340a08d250c92193c6508d0f0c3a37640b08217032613ec25683b5091901360788e31009904260788e3121b1037e142864b0cba0a7c83a80f1028238c404f40db8db6180a06ac6610cc61a9c3758f410915033e2a69040819b2aec46689b5018a2b22060c14115f203e44e740ab866e34a4693409f95f603e44e8409391be11ec466408f842e0da2044c3110f720cdc337866d0c32312c666804880470b540114049939e33444474023811e168c007805306160c242db85b505ae024c08380230156022427b84fb07be027c052811f03061fcc2bf82c9086a10cc101901703e607dc0108c6100920f240c74089895a1f94434886101122042055c30b21b1008e1858053001e023c16b809300460e6c05584ad0622333437586751a6215ac74640ab8b460c242db85b509f60f7c08f81830afe0b241028eea8047023c007831106160c2402982d70126041c2d182ab0b6e16d405584ad09f605fc1ef809f023e060c3f9857f17122e0c16484350866080c0ff81f300422c845cb802321a902ae18880ab06223494324864b189619bc2e185611a61024e2d1842904f238c4078810501ba11a4256809301820a5402e885481830c44055c80f0f9e01bc404409384f238c4082829101ba20442d184131c6203c421485b70b6a3494324864f1a1e18743f288690282334481d8193061a14041048c60802b0054082408f85ae387c16a80cf060a023c416830510460c1400085b70b6a140423d881f081a2082047c309015606c418583050b6e024c0d380c1019a033c0bd80e7104203541ea83bd011e03667eb802c81ab2ea45cc855f1739033e13c80c70825024e049830905aa06aa055c093061216dc2da82d507bd024e2d180530b6e16d4269811f09ee13ec724857f07b6060c21a8433059200b40bd820303e607dc0108c611b5a01242068c650466152a007c309060a003c05580d10b6a16dc1858053012638c4078841304f2012c14f86490ca2343c36c80d501b222fc54d8789019d036614f86510db2193c30e86491942349c4608a9d19a205040c984fb095a122c2b98cca81ab28fc6938c6a81a309fc14082831c9a277a067caa7028240ec17880c79c9a0d247ef40b38122332a055c30b0612003c02e899a8127104c71882790852166c8328d9f073a0d242348fef21863f2408282d902660a5c28081c918b2152a013c4fb025e06041ef400f8612009c00785b50b6e13dc72880530efe20cc04a802904bd009e00785b70b6a13ec27b805306160c2401383df014a06040c1857f015602cc206809281670b9c2d18f99059207dc6d640ab8b3641946da83a10a7236b2013c2e506120c1418580530002003c01385b70b6a13ec0c980b30156031c63589a521b6334430d8c972051031e23d8a31133203160a080f9065d02ce029800f0b6a3bfc05940b98ab2151205bc3a1218102ce2da85b709ee102c049c37718ca063a013c5b70b6a13ec27b88bb133e20d40138a9b08f629dc77f8a82804f03e451b859b20ca0b64099812f026e0c9c4fb8a9d205211a418d864f07421084590869514ee0e3c222400f80a60c2c1828309095a003c41a88330faa009c40e403b9f3628c2013c4250282122c3528c972052) (ReplayFast.packedGroup 6 0x2f84019819b03de2bec026803300a2066c0f780530b6e03c45f0830b0282023c29780cc811f066c14185ad1e3a1b3c36c81cd0c32197433a8dd505e60cec03b808e80a316dc0788be100660004029805101622bd40a088da816300042db80f117c22ad4026805300660a0c07c88e7013e025604a85ac813f14b400588ee80a30004026803306fa014407c88f280a300cc00085b701e22f84026837d15fd01362db80f1009a2f8400785a500020b54503404d81e2169400085b7009a2f8455e404d809a00cc14180f100a60c2c3ee87d700a21f6c04f800b0221027e2968cd3012b3c7436781cd01271a4433c850c80a33a043ec404d81e200cc02680f900a2066c18480010616024c00580f1021e3a04429409383de03c466986d90cea215c74081be80a320f4740883a809b00cc000805310ca1f7c0a0837d10d900ce07885b717c200cc2db8309060a0c2c00b8053000201344c988811322263c0cd842500a20d4c22086910d6a01ee6e9899680a30c2c182804d001e017c18583050e6a26347eb850d1df2075c6fb86f6809b0c14096830b001e0b5402f40338b6e0c141858001001e03c45f0805f009a263c16a812c801f00041858305001e0144019804d88f222bc07c89928067014421e85b706120c14185800f002e000401980f9009a264a019c053060a000418588af115a22040198f8c80a316dc182800f01e201445f088aa80a316dc18483050616003c00b858d01e200040298be114ba296c0cd807b0b52003c1858305012612cc02840938b6e0c24182830b001e005c2b484f10d7a19d42b5833a80f7003c000830506120c2c2db801714ba066c36c86751c760142026c19b1e76014200bc0f1114a262407c8be11469003e2c6800100a60c2c1848285001e005c86e807b070e16ac36786cd0d22194c02682b301e603e407b899f0e6e266c2128eb71e4a055c1a28249134501ee184830b0002003c00b90dd00a60a142c685ab0d9e1b3436b865d0d22194c35982b3009a03cc07c80f71342267c39b89990282109475b8c91080641d41798157068a12c425a84f3063206f40cc8cf0809b0c2c18488bb11063adc019cf1f1a45005e00080530612003c14280f106160c142db804d17c20aac5478a8d117200cc00b404d8b6e0c2418585a5000216345f089db133a013436785a90a5201860058a90809b192c14e81cd1dfa2a02019cfd1096601ba017c5b72139008e62c8544801f0a142c68457061e008c6238df91c361b3c36690310cba194c301800f1881008e18782850b1a03c40008457061616dc5f0804d0cba310483a8023050a1634187804d0cba41d462085a502b227ec01982b10bba195c36c8671005d00ce0c9864b01e2043481881390c06174c03089ab1eae00cc0dc81d0809b0c3c2c6866f0d9e00be19a80258ad616a2011c3371c4219c412c86570c06003e1578d05049e06ec10d4005938612cc4e0400180a60c2c18283090002003c01183e9000a009405b80b100f60c3c2db85b5005e064c27d84ad009900be2c6830f005e3ec203dc4570b6a16dc0788e31016201ec1878285012a024c04f85010326429c089864c81830734284409f881a235204ac4570b6a16dc0788e3100f61634187832701be042407c809f0caa19bc36780950456050458283350b52054c0c98d1103ca09c4293850116d2073433e826f15760e345ed407b861e16dc2da811f018222444e889c7028201ec83a84ad0cba13ec3378f368183149c18784e3025219746209075042e0304444847b110a141c2a5854706b20d8c1fa83c481830a142c68cb5028205647d88e6b04c23882058c0f11c620c3c2da85b7064e115c1cd809502a603044ee89cf111e1d2c4e2859301ee050403d843f0dc612b426184c117b6198c32e84f709f609bc375866f03262d947e683390162093436940c181822c0c07c88f881830c3c142859301aa3fb481f8e6b0cde19b4060865d189623ac6208485042e053a06ac30f050a138c0c984fb095a3b647378c9d0dca02ec0b690310cba33e483a86250182067a05bc005001e009418782850b6a16dc182802307d2014c22b830b016e035414f86490c96312c3298d0f0cde310483a8ed7039e164c3dc8fcd1db2303469883e704a63ac206ac9dd139e223c0a086e30cc2198c30e86eb00920eac76c40b7800a003c01280530b6a16dc1f48457061600a408f811d024203540c98089095a02dc27b40d58b1a0c3c22b84fb095a39dc29480d4825316dc2da866f0dca0cdc1d58e7682430c3c44889d1028241d432e866f1e35047e2c6830f214e16a40c986cf0d9a13ec32e8c4b095a41d473b88910282274208ec457001e00140128029061614bc294800b1361035614286e50dce197432b82af05ee0ac2014c58d061e0a1466f829f199619243298d0f160a14a417b4025800a0c142da85b700460fa4007830b004a03542c68029023a265c1408ccb217e14bc525411d9c6210a42098129095a0c546668e8d0dca192c29790bf1956262a014c00f000a16d42db830506160fa41848023004a035402981210052041c08e84ad026613ea08ec3050616014c00785b50b6e00141f4802501aa04742c68a69132e047c530411d861616d42db8305001e0fa41848023000a009406a805302420136746855d0099035653889951e3232ac0c9864909f6))) (q (ReplayFast.packedGroup 6 0x114141800f00a634943248ca11a1e00a40128ccb0ae60244026c1411bb20edc24740258a5e0092014c005001e011401280010052027c79788f28053001400780451a4a194436c802508fa14bc2d64025800a0114007805308ae16dc02680510052023c01290bf0129024e1ab8367012502562148709112e02543eb40259a4a192c337864f0c3a018c86280251591023e002800f008a0144692864f0c3a0134029808f218a02ba047c00f000a01347a688c503b6023a057cf4d1a4a192c33788d900c62bea04ad093016211341a482631fdd01460298309009a0014022800f0b6e014421490bf213629ca028cf4d1a4a19246878ca105062a3445c81410129013600280450506003c0008053061216dc0268a79153222f43c090bf02822a3c212805113f2349406286490c9e3284687861d0d2a2f7c24582ef02ca11141f1817d063202bc6e64051861200040228783000a003c0288a9f0b120a0c2948cca809b000400280450506003c0298457009a02dc0a08ac30f6e02446658029144601442948b0c816f001400780451a4a193c34a800100a616dc46388e7217e236c212844506a60802026c005001e011469286491a1e000417c80b7009a23ca05bc005001e011469286491a1e0c4c000805314460b54432404d800a003c0228d250c92343c17c864f0c3a00040b28077159a001400780451a4a1924687828305f2328400085b7217e0e4c2db83630a0e0f5c29383af1efa332a022c04d060a000402290b914a501360028305000201140078a5d1dc6291429f83d914a5011605b8305008a003c0028001009a11e45228207149901361828ee31156066c02640b7808a0c14002800f06123d3451a406f86923fba022c305001e0014184804500de002c51d858901a238ca058c42917c2022615e807b86921132037c47d1462365c5194045860a001400785b7008a01bc23e88a71b2e22a2037c70708521f4c5f08101089a01bc367864b053e09fc14088930b4634e4049406f998622ca022c005001e066c022804d809a0cec69e866f0aea39a2026c56b0336410c2d6404588fa01bc2db8be1060a11f403d8429089a0114002800f009a32c4337864b195642fc06389e080f7207c6cb882080df0c143b48d970ed9013621485b7089a2f8418280b7004a00ce7f48a4a804b16dc85f4005801e0004029830b060a0c242db8033016200144c98989132200944c7842917c21134026847d1316365c4c6404d833601bc19b8df90ce625dc359804d212501be39a80b712ee0c544cb404d895a3d9a012c19b08f21adc03d40058002014c18585a5001e00144e58025138601343478e2b1356081c4dc404d8b6e0c1418580530002003c1848033016200144d08025009a272c4e18425028232846878bdf09160c4c1d784ad130601bc367861902ca01dc1eb89b880df01bc1108435011101be2d289ab00dd02263a38214809b272c4e18425028216941a984450d1e1a5c650861f17be122c0b283af095a01dc4dc83d5009a02240aa8b8b135611ec69d83a9163d022621a811918c501be7c185ac809b433421a80dd18c50096019800100a60c2c00289cb02821d1c18489a1016216dc2148be1089a0404026806f0cde1b3c19a80c713061634012406f8cba1a8c83a82ef130615e45e78220809b1d1c18780b713050016058803300a60c2c18485a5001e00144cf819b009a01bc256808913a101be8498981061e429c6fc852708fa02fc4d6404d8066014c1858309000a267c0cd8001019207bc4e84005816200cc000805306160c240078141000a066c026806f133a11e47158ca3197501be184830b001e000401980b100a60014026819b0e7216dc2148be1089a01bc05b89790636269a05bc101018d01be184830b006601bc4d3404d83360332002ccd10c36187c30e86930d7a19cc0268005133a02dc066c4b3134d02de277847d1f510016031833706760c3c00284ad016d00160029093130d02de2b684f0816300cc000805306160c2400783050ffa202440587ff02823ba430e867300c62042017c02f170d013623c8e2a8067000418585b7111a00cc23e8479110a42fc444403380a60c2c4458001111a0c1444083091106115c019887f061e0a146238df91c361b3c36b86d9033a19743598675188241d419a82471c2612c420084ec80670c2c16a87ce805f0554076801d016d003e017804d00a60c2c00780b10066035c44540b186160134017800f100900ce1858001009a003c40580330b4a0c2476f87ff01622042007c2d5001d03264e58479138100164e38311000a01ba007c04d001e0c2c43f802f12fe014c4c08309000225e44c1819b0066050423c84250192261a05bc5a30586054c79080a5031208241bf40939fbe3932026c0f10b6e2f84184804d001e024c4fa82d51065025617983b7091a12cc54a40938612014c02680f91176000418590dd012a073428485270b5a024c36740958612013407c800106164374019812711810136829804c811f3bf446740518a6640147ec8e38809b00cc1418053009a014404780f901ea025418881ef063a330c25c837d0162065c0ce86cf0db201a40a3870d0cba19d467482ed212e34c204ac8cd11da0254296800b11ed023e028804d0b6e03c45f0803300a6023c46c88df016312cc18e408f80a2013402985b701e2) (q (ReplayFast.packedGroup 6 0x159419a412b8ad215747bc412988663d82090c1cd1eb5047e2b5855d1cd9046e18d90210966050408d411d89521402069c4a7190100ce01989f10066034c51841198aae04461f88544806700cc1878fe91419043e04e80a5035501de03b83fd1d4904263eb80f91001040634a908481ef36fc24d40f586e2395422940f38a6a376a076c07920be008206fc35b0cb1036e2518dc081af077482a40d586c63e02066c3651f0102de2378c8a816315142a5826720f502be6398544813f14ec05f40959efe3c32021cfc90892010a049cfa712c211bc4ab408f82823e7a043cc4508a501f67cc901480f310e421b802080df14ec1ec402789421714218859b0996009c23440538172063a028c03907ea3782024c2230a8d01160398ed4806b311c6268f34805f11ec23c893c80533504704402587aa3ae41e84007800223940038595001623d2003c00111ca001c46e8025119600a447884031dde0d4c0e288f880530c2445f8305116200a418888f88053002c00388dd005223ac01288cb061222fc00088e511ea00bc018c3531ddd00be295846d0b6e16d475b8c9b07321a5c25683fd0ada19d47b484fc8053009446980070e263be42db8305057201141df802b18da088c10f8021082210e40a58f4a804b0c2c44788d306c60c14458800111ca16dc2da850d039a360437b800d1a3e021c1d788eb0c9230f44784017839a347a003d0b911a50016111900880030c142db8457000a002c0248007002e00a4458871311ea0a0c00088dd17c203c469286490ca6343c3f180251142165c187831318820ac481a825903ce07a406d400180a6005c002802911d6109400088f1005e1a5446981db0a1a0d4c1b18eed088100be00280170052001c00588f5060a22c43748fc511f100a6000800500a6005c003804900160c140148a6b0b6e00bc57e803101e2023a018cb0f02821f0c0578a29004a21aa017cb0f028203e481486490c9e343c30e809e8053014c00b8005005e00a48298ac68053076c0148477000e066c024840309e61ad4286869106a640da017c02f0052001c0cd8005002e0c140a080310d221ad401a8a4908ee3cf201ac017000a0c141038a548063005c0028305005e05040148425009203e4715844508ee0d4c1008a48805f012401480f9087a001c0cd800500a6005c18281eb0c36185c64b8693194200bc71181ed006a05a2017d02914cd00a6003819b000a014c00b830500522be452f8141060a001400b800714be02540244029800e00140298017009216dc014802f033600c40a08a2517c20c3c0788e7480632f840788301015e28ba017c029000e00140298017009216dc16a8867213a02c2014c305002e001441685b717c203c41828017000a1ddc0038049001602dc012c429004a024c2264017800e0124005800100a60c2c18283090b6e16d40378017006200a417281af020e16d41728f9b0336014403c80f900fa207c40b8141005d01f6212819b08ee110c34886b51e7901e617282d7103101460cd828100f201444114079884a03e4062829f103e3c4c32740298062005c2da85b7060a0c2c005806f000e01247cd82e5079a1f6c3e987e10052165c1cf80fb00fa1a3c34b86531a1e194481a8c4100f23d5a03eceb706a63c5203cc1e91a9900c6029803100770b943ee40318b6a16dc182830b001601bc029803105ca2162018c5b500a63e6c1728841061616d42db8305001601bc1728107009203e400b800703360c2400081af08ee2e3a00bc05300020c14185800b000e012400b82e510c9005e2da85b700de005c1728828802f005c17287de802f005c172885a802f050422b842501f2031481481950c92193c6508d0f0c3a1a545ef848b05f237b422283e3006201f426386ab0bd9001e024800b000a0004029830b060a0c242db85b5000e28e454c88bd154205040378a8f205203e421286490c9e328430e869517be37b422283af00ee0d4c1eb8a84800f001c02983090b6a16dc182830b0016001454d806f151a28dc45d80491f3629dc23b831f1e29001e1848005000e086454990b91511001e000830900920c142da800708ee005c2cd85b1007601e42a0825a80f30504062902909ce3e943244017887a0014000805306160c2463588bf0282033465d833f0d49001e024800500a60c2c1828309087a16dc00b807905b2001c635407980f21a5c3288f091a4a207203ccf091c55005e21e8017073e035486d4017914a005c03c8e251c55035607c82e50fa9012606b804880df199c03780d480a3050402840d78b6a0cf2068c801101611dc402406f85b2166c6d5806f20e2034206acbe11b5601bc04580d1873a3fba037c59b085201ba024c00100a60c2c0028305061216dc0688995111e273c0a089a513aa066c02486b509e20ff420189b3137a365c4e284250d4201dc6fe4049932a223c4e78141134a27540cd86190d46012465d80f117c22712068c30b0002001402989cf13aa12cc4ee40cd9f962a9a064c65f0cc21a4c30e86a71c5607ac2738cba816f27b47138a708163326486240af995632b41894035884a38ac65d8bdf088a11dc258803506a9027e17c8ee9162d025681f8b02811f2f8457e406f9b3e11a2028c30f0cb60c4a022c233047214346ef854a805311dc3eb4025885211340379092801f0e9c3674005800a) (ReplayFast.packedGroup 6 0xe4b8800314da1f1c0288ae880072c64001819c814b12cc0a0811680070a640018d1f0c9619bc10d8b1515d212a4052400380062a8c18882691b1a1974337821b162a197c64b8d2505320294253822884d3073410b8971053202942db8f4f00062a8c18883350cde192c6928ae90532029425582288437000c551806311e902960018aa30622276447a81a50dd6029469287b90c92192c0cd8d0f0cde2c5481d8d310276050458890011d9615842df40a581e208a45f08b09043612fc66d8b1080072ba400180a514da25c43e38ef91bba08940d982928007029453689710642089400140a5963223d44b8830905a228b457480a51622046c62b8b14833b035c4ec4035833a00d2132c4b70256057a130c4b70dbe0aea12fc46b101509765748e8315d90816110890c83df08146c5417f9e623492028cef9060a07c41128de1007206cc0bf8293216e12540288c8303de31247e74041844a143405e802b0081096e29e905a8247411c09142599276095e0ed81e4840b10bc843836d0409069633a86510cc6069212ac5a91a4e162456741d1a01626620abc15703a102d625280a5013502761418141013a030c1d780b505e5094e2a580a70381027607c814102d23c0c5ef403f86c61434792818f0a96027420383d3007e3a8a128c4230b1e12dc23582bb0dce1a6c22d409588520d7c1b88094849f31cc8448fb707a106261828de1044a3be40d9817f052609b40c4424d801602920f9c6cf0d9a1a8c62581f2849702c4194404f809e061a0ddc197048a1d7a0c3c1bb049e061a124c35d06de4052123d0050042078c28442459d76311211fc4b3196638aa0afcc5108e60952098c4a50b8d00160028eef1df2057a03dc4a70262311403d42398f92419c1c08351092d08de34e8e82846b20fc7ca884484673e0482a8fd706b2059a118c4a5077e0b1a117c535201d08b629a8155201d037e06f877302c2426a0a9c4b701eb13b43c28e8281db10ac251815301da03d47ef422b86ba0dbc7ef4229960203e447a422192b603e443e421f8282273a10ec1412075086e76585c0800b0a3c0024025813a0ee42048024828f051c15d41d3851a3772002c1d3000908561c483bf0391083e03c8388841308c41eb40a98952406c13e80a8839307242a242059d7e151c1138020840705047114189844a06220ffcf57120107de2a68de083e719ec0678e3c83e30efc01c4051844a3774028823f064507be1128de10ab2062202acc4b0ca601520dac6cf0db2192c32e86750349003e0078e44835f085c64f413982722012087c54f04d103b621581b481bf10b406f40c980e203b2053c0a700a5030e07c80c8807b164412b40138186010401e801301b602fe01c8051078901c603880750935028e75d835f021e028c05f41a1834211bc521410f9c3a10ac7e74023835e043c26884f907de008a0f6c1ed08e611f456041ed959a11d458341eb909611bc42640ad815a423a0f4c0d7120504de201813683cf03e47d1903c81ef332481e40a5877e39f42528039031e0fec05280f6817b0c1411280bc83cb143477d9055038d028e11180490a96155c1e2404181860104051409b877e39f40c7809b07de00920eec47b1d6d07665358a5f08d629920e8c8f111ba11ac47241cf882231b2041c223010505e61528178807b030c01e80a2830310ac1df818119b507261fd818e838b100c1aa41bd9b960efc0c740d7838a06f406b81c683130bec19682fb03120bfa0e3c5af09b6151202bc4a100ad07160ee8efa837f01e424c41bd83ba143204dc09b013a156a041c0830475015e2658056834f152c0d38544837330e455641b7895237aa099c1330a1906d600e84a307860b1a0d9c3bd0a9504a670f8128835b06b423441299e1604a401041b18b5e398c2a241af9cbe063a0d6c0a519dd06ae70085448007000c2a341a784ce08a20d2c2f9064a34920d1d06707a1021e3b9836b2176078c04341a1948211d452c413fa03a0dac84d8f85027d067e0b38efa833b15847d9419783ae14320c8c36b0e1d05760ae89d683173d643e74185894a0ae20c1c42d050d01562c88054817b02f42a34181894a4282017c02f1fc105fe17e8aee82fb14d4808402f9fc600bc23e895682af055c23c847311ad05ee411846f104905e62c18d3908920dca0bbc177158211bc55d417788ea11ec57941758b9206a41324173850a0bca0b7c0f9210905ae07c86d4829f14a455b413386be0a2409941018b0e16fa074d02901f2040432740bf86be053a058c0e90a4e02fc058852f0a5203a4293816b02db149c283416b86d60d7c8078aaa82c310bc0b340e981d2149c2838eeb0a5205841b1894c82c314bc294893e81d3149c28481df1dd6141c0588e1f0b4207dc7bb854d069205847ef8fcf05aa03a4164830d0fea313c3fd40b18b46387c29385090a0e3f5c7758f6302ce417467d834d051a02c20b3c1df03aa00820b0ce1f0a4e3bec7b181df0041057e1ae9014829f0dc40a7415d93260c444d0415b99b211020abc8e311b505561ae850682a710ac2c1414f988a3f3a0a3c7490dc905161a98c8a828700041204133820604ca09fc4ab085a311415e836d08a904f626f818b093904e623d8800826f161c259841e826b20142378806826703fc0104131988a0b2a097c31119861b6433a8c4f025b)))) (q (q (ReplayFast.packedGroup 6 0x5ec55681b908e200f4276831b06221ad450b8a890c961a8c2d082db1a6e26f4570902901da2b5a095c1f505d240cc0af8d370d4a1b440958f6d0005057e25b820b15c202c40af41f58a9e3e5437286e70d461b4469b812b04a207d4570903315ad07d62a78f950dd21acc12886eb0cea12dc170809f15020c440fa41b785c6212a0bdc4b70b2208d40bd8aab0a9e3cac1c58aad14e60b8c103417b846a06dc17484b70b223244201817b08e200f43d0800309da0c6c18886b5142a2a1c325859d05b626ec076902915a906de11a8229036d08d6468817b118508a625b81411a6e32dc351854f0d6a2aac2018228841712dc5088a5106360b0437386e90da21acc42782350256082c570412b8b2211cc09585a6846b2aa47e1822988e213b2105c4e308ae136404f82e315a60c9c76e41b795be2aa40bdc471036d051611485310169039e06f82190fd5037e41680e701be02c4297881301c6042c06b80cd039a003c0bd8d2281bf20b43f580d7047208d43668c4b0d9e1a440738825105e1bc40f28145039a20ac7ca80af01be082a0a2c0e7104a20b47b68e39104605ec0a242399042038c41682350d9a312c41786f10472209c10887ea847320b4073882508ea08d4366869918961b3c351882f097e3dcc663854d105615141d78da902fa208a073c0e7104108d64178d271059039e41680e70a4e0f6429780e281cf035c02e8247105e20b40078d270d9e192c073420b9a4e1b3c325820a846715d4116c0b10b51044e2c68c970da23d5c08985a88417003c7e380e681c701bc10388470de620ec3f78051103e1f5c071883d1ea60eb408b884304b22ddc42040e39df20a6404384ab06d6038a103c2190fdd07ee18d8f88837709c469841b78806054a0d7c58d1f25034670f80d08267387c11940e99e4a08b206fc365037500962548024810f407404340bda03a037a051c36b014501ee1538132808f13345f04005830e0b5c0028e1f008e01ec05e8051128102f607489411c3e076c06880bc81d33bbc4a0407b83ca076c0ef81d51c3e0a3403e80e900f61fba074cfbf12723d4443a40479c3e001416b828d008e393412c82070162162c2d481e50d9e07340ef81d50c96311415180f11b1607940ed895104ca252a023ce1f051a011c7eb8f9902ce0792023c2d504b2011c1168849108e02c412a86cd189608d44214047808e026610681e4808f0b5455e8ea90a12141c13d8ddb041607ec1a98daf0a8a0b1415f854d008e02c46108b41180e2f2c7478c2a808f2b2c56881471571001616b81b7047202643ca88cd1496011c55d80e904b2250c0028aae808f07940ed825f008d026611c825702ba0b44367864b0132247c00bc0171df5026648f894301620264136892c813315342a78547035e29ea023c0b102ba16a412a87950b1614d477d825901323f5c0ea80470ebd097e367864b123e347c123c1cd03c908e652488cb046f081c55c8941155a045c1268ac6840f250485c8aac836f0b4410380b104ae247c0db81cd1df609543668c4b128624b47e2893e840f0b442e58941033a2ab20fec00b000506de7e3894283472b2c5688a49119629f4091c19b0245061e0c38eeb1221061e50687590a4e14f45058d270d9e1b343258c4b1402225c0c381cd12220104108877313c2281408b8a02830f225c3ac82a301e203e45018087122105760588d2682ab095c48541398282329466e4135826a274c005890a826b04d4294813913a904d628889a10e8a275c2c7813913aa26bc36786cd0db2197462586530cea04d44c18f351db215342a98155015e3fb46988c41206a05c405d818682ab378448541358a2204e44ea89af0d9a312c09a41398432242a09ac9d71c12242c18681d302b903460c58040816f055412340878956021a057c1e503b624a203bc54d015d01be06b800f801e200c1b58eef0fcd003e40188051022003c403859100de203c14281350b4e1b3c34880b700621f9a037c00f100a204412f806f10023ef425481fd101a08e4403881110123f5411b8cc680df12a429b840d06c6068a007c00f00de003c03b83e901a101de007807700de200203bc6ef00ee01443f34077801e201440887fd0fce00043e781b71016100c09c8809026201dc3ff4139840612cc79c400f901e0a1c10381391022161c4008f270d9e1a44142880516ee20240078eb706a614340ed87cc850f081c40088110b0e202c64884ad09660544404425f900a201c12f859120da202c10388010806324407a880f101a07f6401853102aa07f209cc80108ea04e402e8806840f200c10387e6850b14bc29488011e4a203202fc05f054509f606b89b284f73f9c28441178282045a0f9c1db0081062e01c81d703c605341e1802082c710940f94077902210c47a5813b071212b403b86610dd20d043fe81f10fcd01de5bb8431071212b47a5813b077e1acc30e880b03161f3c278807702c509d608f80aa84d702c4135427384ae255a137c1410dc509b6188824a84d7092c69386d90cea3d1a073c0e7054504f609e84d884d30d2c7568c6481c7041c08280e3089908a628483bf04a5086e7a4800d0056089c1b780c8842300340158223185a0dbc03c4109821220f20cec1db0a12081c0ed800b0a1a08440ce80011f6d06762dc83cf0485045e81486491942343c5ef83b71bb1) (q (ReplayFast.packedGroup 6 0x196070810500ce015c367858d0b52042c0e680650dca0c5479a854d0aca37846c3810680cf01940f9871680cb01943bc812b00d6038408287631882044c32f406580ae1b3c07080651a4e01a4035810501c2161c77280570cde1594698406580ae1b3c07081050eaa349c3728f350cde15947d9405781ae091c02b80e100da0194091875b0c96019c091808500ca036c02b80e10b1a16a429380d1201a02fa042c73d1eae1d72032c0850246036c082833100ca0622091c0570c9603840ae822d18861d42042c05701c201b6036865d0c960414034808480db01b4116406783ca1864091806900ce0512091c43d02b2036e0f281cd01ae015c32580e10e2a3d5c14e82330e2d021604283131dae05ca042c7331eae1d52036c65d0c9601a4035857505e60a74399405781ae015c036871480af021403681230d9a312c30c81050662035c06d80570269036e112810506620384011873f0ea2162c0a4830d062a074c398408581ae01b432e810500d201ac09c406d8cba3b5c0368719010a01b409180db039a1dca06dc65d1dae10f432582a301e20642042c06d0cba3b5c3b5406d82461a8c3258131010a07940e682a3053a03c42bc80db00d201b40af4085829a04c409181e501c2192c0e68f5706ca1c5c7b2871d0e4611d404280e1016214140338b7e829b048c1b581230c9605340e682a301e2060c03284ab02c2114a0afc48f0e4905363b981228263192c0918041039a0a8c14e80f104fe021c065c0d10195048e32e8065029a048c3cb813100a21dba098ced70261048e3668c4b0245051639d8ded0e15048e03680690d462f7c0a6865d01c2019406b812302b201040a2815f04221d42091c0d70e761e6c76b812282b3075c0f180d700ca01440a2816500f200341158cd704290536390810700d21864033815882731ccc66e8750820b03840a681390b5214bc294803700161c740a680e1027216a4294803706ee038409c814d0b5241a429480371e4a1e6409c814d01c216ac082846f05be1bd20b9c0d70e6104e607085870b1a04e43b1415f8cba186403480671dae057a0a2c6a30cba01a4036814503023b5c0b941818d4619743b78ed7028905ce5ef8770828b01a40368144829b041409c814c82cb1974034806b03021cc40b98732829b05343668c4b00ca035c0b2854d03161cc43a881fb0e66014439d418b829a1b3c0c0864b00ca0144020818b039a3dd406541818cba3b5c325875502f7091c7ab4165829a1b3c32e81810d9e197476b861900d2019c0bd8ded02ca03c46f081918ed6021c3b7418181ae01a403587310ea2378417a873282f73784382415f9bda1c120a6c717029a07920accded0df9053636786a30c9601a403681cd029a1c945ef87210e3e05642e4872f1c0e1c9a0acc4ab060e3d5c38a414d8d9a312c38f80e11cfa1294015854d04ce070410d8f910e5d051639e8bdf0e8104e616881058e360414070878b0272074c18681f7049504e609c86cf0cba051209cc0e1020a05743c54105820a1c6c14c875701c20194089865f027206243be414581ae04e2083c0d70e29038607081070dd9038610c80e082731cdc76b87648263035c39e412b81ae1d42091c0d10ed5041e17280e081fb078483540e18e56038412687a281c31cac38880e10f0e01a403387bb020e375c3e0816501e20194036806b01fa1eac7188ecd0f62108421687cb027232dc3ba854d03de02fa07ec71101c201a403381070df201940368bdf1bda1aa43a68663059a03f43d181890ee9041e070806900da185c6508bdf091e1cac3d58427020e1ec401187c0820f01a40368e070f95041606b873681c30b8439580e10c0a1e8a07eced70209038617087cb01fa038417086f905ba1d343dd806900da381c25986a90d4e198c3748ed70eea0b443b085930b7a15346f0872a81fb0b8438880fd020b035c3a640fd8e56041407e87aa820b01a40338ded0c2e343c76b877503e21e8a07ec7a303e20602070c2e10f81015e6eb86fe8047000405284131c6209e402e835f0106053407080fd1e16015c01140839c3e00b40418020818f087c4ca40a586ca080203ac375005901ce726828f0522031c0398075069e0082039c0a51c9a152c03980c7051e0a44010909306f60722052c0c71c9a0a4406b8105014903b603a8df6818f3954052cebb1c3e393414780c708a1022e045810706fe3fbc21481ac80ef10bc216802d03c9018e1068506807b03b406a845702be12dc2c88457007a1b9403b85bc807b03b401e831104ca192c3518d3700c640a468f81cd0ee605ec53a40638d4634dc076803d04ca0ba4271812b034600cc16781d0807b099425b85911a421b94374864b0cba029435980631ece00f43c78403024604ac06b899882570ba416d89b3135a04c40a24123a076056469240639a421bac33a86e5014a192c132846b08e2018c09182db025605ee5598ab9026224e2095c77306d607343878d1f1359048e53b819114e903b609180ed08ae04ac1708a7302bf100c238807704c104ae07681f5013e04ac56a815f0f3e2a1a0afc2e310a504ae076815f013e04ac69086eb0cea06dc0318a808257027c18d8311141e0b4c54040ed84ca03b40fa800302be04ac56b415f896e1644235815f0d6a1b947a2415f8d2207e464540ed84ca1e9417484b709c6) (ReplayFast.packedGroup 6 0x35c06782e5001d033e03480cf01e201b4042853d01c607cc49940e38502066c18a80c10c99033e07180f680db03c4071808501ae044c4cf8a9b13ee2a647a980cf017e01b2089c06901ee044c0f9896a822703f4084c1f312d103f618a819b04e903de0f9891681e307cc43c40e381c60a3407882d712d5038e14680e301e33bdc08340e381ae2424034896910f23d4c13289551eca257a042c2d10109012602480ec810b0214170896b05c2021457082e1010a289447580d7139e021c034859301c5021e07880f9010e2be2071c2e101ae02144e78a2505021ef40288a670636038c10b85470a9a3ca414f40e3863605fc4e7408584ae021205fc52f017d02760f281cd01ae26dc8588a10810b035c07180851212245c43c8955050202743fb89490a5e05d40024085810a0014297811301a2245c43c80f712a90216042816d06c62522071c0d701fa001483480e3122d03f62978085810a044a071c06d121102fe834800481770c6c157405b8c92192c625866f025a16fa020c3291e5e3f1c2a8862a806714a4109402786ee0012004cad7137a234c02d8a54800b035c02082e1017603f40028a7b00120c3418a83111412291c0e9893e80130014020800914120b640714009800a29ec0848ab701fa02fc3c6803309c601042d28593119203e481e8f1900aa1924327864b032a096462586950cde009c2e085bf066a2b142608e2b00121a7c23f4055862a0a04211829f0c92193c02a86950885042607e80bf008200cc2e28005021215f42c2859d1d9a28240788315195619243258c4b0cde170419b84ad032641e2084c04104b600ca07ec041006617147688005159d02fe00289b10177010401985c51da100ce01982d7008100ce02082e1006629e445a89f114fe0424020859920d602ec518803d0236096453b84311ec2070c06b829701d63d2c53940bb80661dec496818914e500ce06b80bb136a2b3408488cd141a0a043ca83310082066c4a18aaf20d601440e680330c9902ee08480bb008202fc07e89108177042402080bb20d6073408680d71201043604b85611eb904260028041043224fa044c4a70111001600280bb84320102002c0bb1286153c4a1804101ae14f448080050182025a05dc04105c224b2056cfc5034a1baa020c0410556001402080d7120204a44da80ad05a22662056c98b024a00dc3668c4b04da3f142a68f771361010609280d7025602fc2c68135021616a436786cd0db2197462580ad0082250c74b80ba8083049406b812b017e04c409a810b0b1a16a4367865d0d9a312c0568e8b01e2194c2848331008200cc0848df1035e064c08690a4826b07340ed8901128642c404b85651eb904c609281e5039a035c05f81db120242c42939011126d04ae09280d7017e163409585a90b56149c2948eeb125a24fc49b8eeb02fa0b7c7e0412b81ae02fc367864b03ca07340ed81fe815b24044da8129131602b40fd41299c3e01444d4412584fa232c11b8a4912821e440288aac8247077c0f240e189da03846d440d188f60342089c0d71211036e01b86cf0c9607940e680da820f014406541058a4e0f64297814e81c310040e240df81f23eb206dc0db120501c603881be817f061c4bd40bb9e6a3b641f38315050219d432885dd066a0cdc7ab8c8f017605c405f40d384ae258a030c92f00c2034c2a78a9481a7033c0928a95019e092c18680d3051a377449740d3946a2a5406780b101ae26741238fc6819f24bc05182191525028e49780a3152227d43bf8a951c5e28d40288a808147002c4974017819e005c14685a11b6a08ba00bc0cf014600dc367864b01a6037c00b81a081bf03a406980a3006e1b3c348864b03ca073468f8a4d149e322c1a981e5039a347c777892081a7028c0f2800b01be12ac06940df806e1b3c32581cd01b7347c49040d3819e028c01b86cf0c9607940e682a301e23ff411740cf801600dc367864b03ca0734051829d0af214cc79286911eda141c1a982d5128a07ac22040a381ae03a4005890280ef12fc7b980cf187500de05885ad1a4e00dc03b8177045a16242c58b0b1e4a2b7203bc22d0162349c2c5803712ce08b42c480b11a4e162c01b8b0b0f6a16b405180771eda1d7c0f64037806e017401b80730162349c4a840d188fa09ca01bc257045a16240588d2712e602c42d68d2712ba11ec1bb8942801300dc00440bf806e39e2026cd0f19420132044c2450112113a059c95510f2027607c80b2810b245c036c247216101ae07c82a301223422034c25712d9019e82882a280af164c773400d80da035c007805701ce01ac0e6800d073605a432786950fc6217c04e87a910ce218c3fc843110aa078c0eb8f4b046206f40758128801b21543f1805701ce019c41b80d7001e0dac0068867028201a43248ca11a1e376410b87f90a96034c1d7886b1c0e21ba034c0d700d60734007805700d101ae035806d90d6019c41b88550c0a1fe2035c50d06a61f8c06b800f00ae039c14184e310aa3bf43b98abd02d6217a034cd1f01cd019e437806700ae037a033c7f901ae003c3f18065834a1bac7e281fc80af1bec3fc805110a900de07080570d9e01940ae872f01c2015c3678065045a162401b858b016216b40ae87b300e61eb423d83770f25019603280e100ce015c367858d0b5214bc39790530f25))) (q (ReplayFast.packedGroup 6 0x3be00b89c881cf005c51e40e5802e2b5a071c017142d036e00b89bc81a7005c56d40d1802e2a22067c01715c9032e00b88d28193005c47840bf802e21f2059c017134902c600b89948157005c4c240a9802e2712051c017143d027600b895a8137005c4b74093802e24d2048c01712e9022600b872c810f005c576407d802e29c2038c017160501be00b8a5480db005c495406b802e27b2032c01714bd018e00b89dc80a7005c48d4041802e22fa01dc017116100de00b88f8806b005c4b24033802e223a014c01711b9007e1ae850c802f005c0668052803b0a342c1401784ae169400b801f003a0104017401f803a11ec00280d508f2005c4a5401d803a07940e68d230069007600e80b1122a00740b68353002e02c400f864f0ca21a5436c80ef08f2246200fc01d021607340b68353016200d406b8065053a0a8c2bc80f902b60074058801708f2227a00ec1e5003a007c01b86cf0d22192c00b8035039a00a40998f8106a60a742bc8093088100a60e6801d003e00dc36786910c9600d4002847b00c60d4c767401f92ba005c13989451c3e0b4404880d5024624bc188800501a200ec0e6850d0a1208ac09b892300d6009a00ec91503ca073400b803510e603e47a982a31e5a28aa00bc035006601bc00b82d103ca073400e80711a4e1b3c32582a301f221ca00ec01703ca073401980351a4611ec00280d505be1fc200bc06f006a01c469386cf0c9605ec03780711a4e1b3c3258033006a026c00e802703ca007c0918e1f039a075414e827f00fa005c4a384a901aa093a00fc1e512260354002806d06a6018a00ec09b00de01c469386cf0c96048c70f803501ae128404384ad003a00a40f281cd02ce3d2402f401d803e00740644029894201bc03881231c3e00d47fb808903ca059c0148f491249021e04d806f00e2349c367864b006600d40f281cd054603e4779854d1fd63cac43981231c3e3fdc043409b806a01bc0388d270d9e1a44019816f10e600d403780711a4e1b3c348803302de115c00b809b004e02d443b409b897e3cac43d40718a5e001406a85da80df00d403881e5039a348c037891c80e300cc23d800501aa2542037c2d50ff500ce4ae803300c201bc04e894480df00cc03082d103ca073406b8587006a017c32886d90b5201bc082894480df161c01a80d70066018416881e5039a017c32886d90b5205b412985c9008201bc07981a9078e0472019c033048e00ee01d8cc30d9e192c01a8127053a15dc13f8041000a048c70f8923009601f400b8953021e256201dc03503ca07346918914806700cc01d8005008303544a2403b88ea245412380370d9e192c0918e1f006a347c14e827f12a601f416a804b01cd00ce01a831503ca0734019403584ae00d416880370146035c0f488ff00760c4447e828d0082012e11381ca8083035c48280d5000a048c70f80370d9a312c36786a3014601c403e84a9002e241c04d8040806b07a40918e1f0146035c06a800503ca14bc0ea8d270d9e1b6432e8675120a23ec438847b00e200d4254804b11fe009c072826f11f9028e06b8257121d017e7ab8d1f00bd027625480e4809301242a2405b82a2009a019c5871eae016c858402b844600aa008c011077e01e401981cf00fe02a2048c0b104963c1c2a68090812b125c01340919cfa009a044c2571261021e00b80d2810b0a34065406f800a14bc0f281cd00de076c85887e880e3161c0aa81631922009c256820e80a702f470f81e500e20d7c09181c700ee010c08c82691a8e152c029809504ae070203bcc7f0a3e0442038c06303c901b623d8e9903b901ae05a802b1cfa089c03c851680d3129401340658aea161c2c6829d130d012e2c385a70d9a312c70f8c2d087210dc0cf80b4808301dc0134033899e052c03840298622010464f40278066009c172802912d5009e0148027010a035c02585c500d223ac54d89cf0f7a2b84028806514cd012e0258029033a2b82025c2e5006700a400682190fed00a6025802900da00dc034887900760c3418881d3115900a60368037006600a403481b500d61e9c52d828d020e2552035c0b100d600ca036c0b1006600a404288bb00c201ae123806a809700cc0148085009622ec05189f701f23a2c2938eeb1265012e0258917006600a40348281023e02ca025c0690122012c18a831103e6279a025c03b009616a201dc6cd0db2312c33a8f47020100ce03480d7010a267c0368981062a00cc01d406d81ae02144cf874300d209ac4848311136e01444c84029805242e401481e503ae009c427879d011100a64a4813f0fed009e03480cf004e02140368a3701ae267c45d803d152e00a454d8f5300c2035c02e80bf04ae036c04e4029810a009c10c8932804f01a401380d7111601b44c880cf03360c44014803b939a002c4844027819e01b40438027007623aa013c06d019e021c4568069062200cc2c088e911c202ac23e802681570c44627812f0ac21762043c0690336038c0438a67124e03f47a9826513ce296c0398a62810f0a0c18887b90c9a073408580ab12d6021c57040e38336038c1418311015a1ee432680f9039a41ac57b877315bd038e10c8926819f035c0aa808500da02bc54c88e700d2033c51181b5006e219416c8b0e819f01a40d286eb1e6a15342a382170ac232fa036c10900da) (q (ReplayFast.packedGroup 6 0x7ec0718fd700e900261a98005002a387c01281e303c200cc0044025802a1424012808f00163682012c08d0a89007e002808701ca001c21184b7003e0d4c220802b0d22157c1b0401f800e0054072850d039a0784008801900cd007600c8299001205fc1a9831b0a1a03640714005802a001c2718e1f1df2004c002801b80d202a42a2854b004e012c010805701d602542c183fb027a167c0c74005802a035c0088023000e001400d806501b608fc03e401b81ae0044003801b003e197c33086a7017212cc00e8141018601c200ec693192e005406b8011004600a400e8eb6803f001c002801b095e005400980d700223be4011801f01da009401480f3043a3f5c0514025800e001400d80d7002210947c78037009a037a00fc007000a006c06b80110a96085c6ec8141005210947c780368037001400a80d70022008c00383af0a96085c00d86610c9e37640a0848700523e5c00ec3530a1a073400b401b800a005400386950d6613b425984831dde0d4c2208070800b001c06a8004802f347c06d82a28027004c2da819c802b02cc00384e30202035400a802f002e000c048815301ea00d425684b300b5005e00b82d100a60a0400384e3020203540178299013a3c5c1a981130da9005e04e8007002e15b406b80110126040405f801b1d6a00d200bc0b301260274003801700da0074090810b006a394c19d40178126001c090810b1e09001e00680070122001c08080b30216027400d8035002e024c02a80e900a5006e05f801d00da045c024801a802f001c04d80b3017e024c0018017003a01b40568090802f000c0808025006a02442ca854f031e0ebc0548f43097e3cca003c0b31c3e00f400b8043000e03240578047022e01a200bc03d010e01bc065801701a1001e70f803d008a010c254803100760104003803703b6007c77e850900a23b042a2405186223bf42868ddf023e090c33781ba8027065c0eb8223002500c62128ef9007a387c023807d01ce00c40d985470a9601641d783b900a2008401681971dfa0d4c6ef81e7028608f403580ab04c6319a028c0f900c23c7c02840319c3e011c07c84251df2088c01883af01da01840e6850d06a611140f3805d0d1d0186151810d0c9201760358ca11fae3d0c07840318446387c0238ef90a8a153402580210062014607c8425088a079c347869700d6312c3288fd7053e03c42ba8f6a80970d74104801e808b12a477c80a9014e15142a58223004e011408a806300410116254805700ee02540e7807f0089011e77c9029022e19240548d0f0a96085c1118dd90276009e05a802700ae0082021c03d00e201840148065002f02b400b4033806600e403c8292807b02cc14c8023010a00f40118086807b004418282250046151c06380d10a9a073404b80e2803b0004059810b011200f414681011f320074210804305460734286804b0491010e7eb8001013a02243278695088a0d4c0b3850c807b02cc000800d017e02740298091012640f418a86490c96312c3378f471e69006607280f901950056002809a802709041e5854a8003004c28480011d02076c00c401380022f8400080130a0a30c2009c01500023a0408080011c623a0400a80cf00a201cc00981188003017400a810103b600f40008047008636ac2bf835f1df63fba01ec001008e36ac1af84290086430c01e901880031dcc03d8001003101ee03d836b06e203741af8083002a01ec1b5810080f736ac023c04709560062023c44b1ddd010e05280bd0033040400ac015008600645f08047186216dc6d0837106be1414050828a8033010c00a809f0b3610a408180ff0b060a2403d801918ed010e00a82e5013e166c039808b0a7a011a00ac2e500ba027c2cd853106f6011c72a85070a1205e400a804280e70b5c02e8073020103be82980b081b700ec07c8064818f1434120823b04ee2eba05ccda9091a050401440b780fa02bc7878064816b018c03c80268167035c008400d85c20b7c006401b815201a40d38027012a006c839401d8b460072002c403000902c623b80048157120421d4027893a009a054c3bf004d023e1e0802680f30f0c01340778296009a031c437004d015e21c802680a3128c01340498862009a01ec077036100ce70f8106805711ac0a340239c3e0142008c0f7021e036c0288ef900c600ac011801102a9008e01380b1090203dc08780db005605540198605018e02cc188808f01de008c054803d17be0ebc2a2854b0a9a085c02b8ee50156163c7eb80030a6a02da01ec3110d521a9c33186e919ba3fe410b85750291004625483bf016a061405c80108057043c07b8051016200cc77c8049007a009c07784a5077e00ac05a80790c620e140914049823602ac01981f3016200f40778073009202a208dc03303e6046c0584049816212cc07b80330236080c01e80ab0d4e03bc06d86e91df23f5c74180b700921464001412388623d82008c02b00220082090c0bf0336024a051c07101460c6c032411f8cba192c68f81211b19047608d80648233032c04380e3023601ba00bc00b0005002600b8008801b005c00640c7802e031a089c0170409000e00b80028223005c12e410f802e2432085c0170441042600b81d8820b005c0dc4101802e253a003c017000d03f600b8fae81ef005c3a740f3802e2bc2078c01714c9) (ReplayFast.packedGroup 4 0x132001400082570ff5000600080d7001e095c00187e901820432000c00d000208643f6400585ca0002001c2d70003035c000800b001a001400380110006004c0048e090dd603440d280ca80270004003800d007a01ba004c007000a003418880d0800b000400290b9010d0006000800502fa0402003c0bd0009000600280cd000e001400081aa800f00140009066800b387c00384e3002a0014004802301ae004c00880190036042455880fd02ae3bf402681cd0c92005a00dce1f000e138c00a80090026006406b80111df2008c002801b00423f5c00e8efd007e07341d7805f0c92328405b80b90966139c03880c5006d00762718f870162281c08e802880370d7477740199df2006a004c005002a001c07780e4800b0054003800501ca021c00484b300320d4c75b868f1896002c0884019810e12cc28681cd03c2004400c806f0072032c1d7808080330e7c68f80fb0c92193c65086950d66038475b4009800a021c0728015000e138c70f801f01a6002428681cd03c60784019801100de0a0c68f86490c9e194c359802509da13cc25c84bb004e00b47eb80cb003a00640718199009e38a405d402780f215142a5837b06f20632012ce1f0a1a078c019806f039a07840088d1f0c92312c04381050abe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24874 : (runProg 6 (evenMask 217) (s24874,get4 s24874 0) p24874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4787 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1003 84),(R Z5443 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u56 Z2038 56),(R Z7574 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3422⟩,⟨⟨(R Z294 u78 78),(R Z4938 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5598 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,Z3663⟩,⟨⟨Z481,(R Z5196 u22 22),Z481,Z481⟩,⟨(R Z1499 u125 125),Z5781,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2506 u108 108),(R Z4061 u78 78)⟩,⟨⟨(R u71 Z736 71),Z5319,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z7033 u108 108),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2963 121),Z4441⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4815 u12 12) u38 38),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R Z5472 u127 127),Z1054,Z1054⟩,⟨Z2083,(R Z7728 u108 108),Z2083,Z2083⟩,Z3469⟩,⟨⟨(R u71 Z326 71),(R Z4964 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5636,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2377 126),Z3733⟩,⟨⟨(R Z540 u67 67),(R (R Z5224 u22 22) u38 38),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1581,Z6739,Z1581,Z1581⟩,(R u99 Z2658 99),(R Z4215 u22 22)⟩,⟨⟨(R Z781 u12 12),Z5345,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u99 Z1850 99),Z7144,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z3059 121),(R Z4536 u38 38)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4841 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),Z5522,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2157 u46 46) u58 58),Z3546⟩,⟨⟨(R u71 Z362 71),(R (R Z4990 u78 78) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1375 92),(R Z5679 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2415,Z3823⟩,⟨⟨Z609,(R Z5256 u22 22),Z609,Z609⟩,⟨Z1659,(R Z6879 u108 108),Z1659,Z1659⟩,(R u84 Z2712 84),Z4283⟩,⟨⟨(R u65 Z843 65),Z5374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1911 117),Z7262,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3234 u61 61) u64 64),Z4667⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4867 u12 12) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1165 71),(R Z5550 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u99 Z2232 99),Z3595⟩,⟨⟨(R u65 Z421 65),(R Z5021 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5730 u38 38),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R Z2453 u127 127),Z3880⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5278 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1749,(R Z6913 u108 108),Z1749,Z1749⟩,(R u56 (R u54 Z2882 54) 56),Z4363⟩,⟨⟨(R u114 Z908 114),Z5419,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u7 Z1987 7),(R Z7373 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,(R (R Z4746 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4791 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1009 84),Z5449,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2058,(R Z7639 u108 108),Z2058,Z2058⟩,Z3428⟩,⟨⟨(R u7 Z306 7),(R Z4942 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),(R Z5606 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2316 u46 46) u61 61),Z3690⟩,⟨⟨(R Z491 u78 78),(R Z5200 u22 22),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1541 126),Z5809,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z4076 u78 78)⟩,⟨⟨(R u71 Z745 71),Z5327,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,Z7059,Z1830,Z1830⟩,(R u57 Z3020 57),Z4464⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4819 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5492,Z1070,Z1070⟩,⟨(R u121 Z2112 121),(R Z7791 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4968 u38 38) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1339 u122 122),(R Z5655 u38 38),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u126 Z2388 126),Z3741⟩,⟨⟨Z573,(R Z5228 u22 22),Z573,Z573⟩,⟨(R Z1602 u127 127),(R Z6789 u108 108),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u56 Z2671 56),(R Z4235 u22 22)⟩,⟨⟨Z803,(R Z5352 u38 38),Z803,Z803⟩,⟨Z1857,Z7166,Z1857,Z1857⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4571⟩⟩,⟨⟨⟨Z87,(R (R Z4848 u12 12) u127 127),Z87,Z87⟩,⟨(R u7 Z1135 7),Z5530,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2171,Z3563⟩,⟨⟨(R u71 Z366 71),(R Z4997 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R Z5686 u127 127),Z1393,Z1393⟩,Z2427,Z3837⟩,⟨⟨Z625,(R (R Z5260 u22 22) u38 38),Z625,Z625⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6887,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4295⟩,⟨⟨(R u65 Z854 65),Z5388,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z7287 u108 108),Z1954,Z1954⟩,(R u126 Z3306 126),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4882 u12 12) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5565 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2238 u108 108),Z3610⟩,⟨⟨(R u65 Z428 65),(R Z5031 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5745 u38 38),Z1447,Z1447⟩,Z2463,Z3885⟩,⟨⟨Z705,(R Z5285 u22 22),Z705,Z705⟩,⟨(R u114 Z1754 114),Z6937,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u56 (R u54 Z2890 54) 56),Z4376⟩,⟨⟨Z935,Z5424,Z935,Z935⟩,⟨(R u71 Z2007 71),(R Z7394 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357,(R (R Z4769 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4798 u12 12) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5456 u38 38),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2071,(R Z7678 u108 108),Z2071,Z2071⟩,Z3445⟩,⟨⟨(R u7 Z315 7),(R (R Z4951 u78 78) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z5612,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2334,Z3708⟩,⟨⟨(R Z515 u12 12),(R Z5210 u22 22),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1557,Z5830,Z1557,Z1557⟩,Z2613,(R Z4115 u78 78)⟩,⟨⟨(R u71 Z751 71),Z5332,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R Z7091 u108 108),Z1834,Z1834⟩,(R u57 Z3030 57),Z4508⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4827 u12 12) u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5509,Z1108,Z1108⟩,⟨(R u121 Z2121 121),(R Z7837 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3501⟩,⟨⟨(R u7 Z337 7),(R Z4977 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5663,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2403,Z3756⟩,⟨⟨(R u92 Z580 92),(R Z5238 u22 22),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1606,(R Z6835 u108 108),Z1606,Z1606⟩,(R u114 Z2694 114),Z4255⟩,⟨⟨(R Z808 u78 78),Z5358,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7184 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R Z3118 u108 108) u122 122),Z4615⟩⟩,⟨⟨⟨Z141,(R (R Z4852 u12 12) u38 38),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5534 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2186 u108 108) u122 122),Z3570⟩,⟨⟨(R u71 Z370 71),(R (R Z5007 u38 38) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5707 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2432,Z3860⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5267 u22 22) u38 38) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6892,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u56 Z2834 56),(R Z4311 u127 127)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5396 u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1971 u118 118),(R Z7303 u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3319,(R (R Z4736 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4921 u22 22) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5586 u127 127),Z1182,Z1182⟩,Z2247,Z3616⟩,⟨⟨Z440,(R Z5040 u78 78),Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),Z5759,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2478 u46 46) u64 64),(R Z3996 u12 12)⟩,⟨⟨(R u7 Z714 7),(R Z5305 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1758 114),(R Z6978 u108 108),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z2939 57),Z4391⟩,⟨⟨Z943,Z5431,Z943,Z943⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7440 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3375,(R (R (R Z4773 u12 12) u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4803 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),(R (R Z5463 u38 38) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2079 u120 120),(R Z7708 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3452⟩,⟨⟨(R u71 Z320 71),(R (R Z4955 u38 38) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z5625,Z1288,Z1288⟩,(R Z2344 u125 125),Z3716⟩,⟨⟨Z523,(R Z5215 u22 22),Z523,Z523⟩,⟨Z1564,(R Z5868 u127 127),Z1564,Z1564⟩,(R u99 Z2645 99),(R Z4199 u22 22)⟩,⟨⟨Z773,Z5340,Z773,Z773⟩,⟨(R Z1839 u35 35),Z7123,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u121 Z3046 121),(R Z4519 u38 38)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4837 u12 12) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z5514,Z1119,Z1119⟩,(R u121 Z2128 121),Z3519⟩,⟨⟨(R u7 Z341 7),(R Z4981 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1370 92),Z5670,(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2409,Z3762⟩,⟨⟨(R Z594 u108 108),(R Z5248 u22 22),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6859 u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u84 Z2701 84),Z4264⟩,⟨⟨(R u1 Z817 1),(R Z5366 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),(R Z7223 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4631⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4860 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1149 7),Z5542,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2196,Z3579⟩,⟨⟨(R u1 Z392 1),(R Z5013 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1430 92),(R (R Z5716 u38 38) u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R Z2448 u127 127),Z3864⟩,⟨⟨Z653,(R Z5272 u22 22),Z653,Z653⟩,⟨(R u114 Z1741 114),(R Z6897 u108 108),(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u117 Z2864 117),Z4324⟩,⟨⟨(R u84 Z902 84),Z5410,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1976 u118 118),(R Z7349 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3333,(R (R (R Z4740 u12 12) u38 38) u78 78)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4929 u22 22) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1222,Z5591,Z1222,Z1222⟩,Z2254,Z3632⟩,⟨⟨Z459,(R (R Z5056 u78 78) u127 127),Z459,Z459⟩,⟨Z1487,Z5766,Z1487,Z1487⟩,(R Z2502 u108 108),(R Z4043 u12 12)⟩,⟨⟨(R u7 Z722 7),Z5314,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1802 99),(R Z7023 u108 108),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u57 Z2947 57),(R Z4419 u127 127)⟩,⟨⟨(R Z969 u67 67),Z5436,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7518 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3385,(R (R Z4782 u12 12) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4788 u12 12) u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5444,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u56 Z2047 56),(R Z7619 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3424⟩,⟨⟨(R Z295 u78 78),(R Z4939 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5600 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2306,Z3665⟩,⟨⟨Z486,(R (R Z5197 u22 22) u38 38),Z486,Z486⟩,⟨(R u126 Z1530 126),(R Z5788 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2522 57),(R Z4063 u78 78)⟩,⟨⟨(R u71 Z739 71),Z5320,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7044,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4444⟩⟩,⟨⟨⟨Z35,(R Z4816 u12 12),Z35,Z35⟩,⟨(R u117 Z1056 117),Z5481,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),(R Z7772 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470⟩,⟨⟨(R u71 Z330 71),(R (R Z4965 u78 78) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5645,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2380 126),Z3735⟩,⟨⟨(R Z541 u67 67),(R Z5225 u22 22),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1582,(R Z6744 u108 108),Z1582,Z1582⟩,(R u99 Z2659 99),(R Z4219 u22 22)⟩,⟨⟨(R Z783 u12 12),Z5347,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1851 99),(R Z7148 u108 108),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z3060 121),(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4842 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),Z5523,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R Z2159 u46 46) u58 58),Z3547⟩,⟨⟨(R u71 Z363 71),(R (R Z4991 u38 38) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1376 92),Z5680,(R u92 Z1376 92),(R u92 Z1376 92)⟩,Z2417,Z3824⟩,⟨⟨Z615,(R (R Z5257 u22 22) u127 127),Z615,Z615⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2761 117),Z4284⟩,⟨⟨(R u65 Z845 65),Z5375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z7268 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z3235 u61 61) u64 64),Z4668⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4874 u12 12),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1167 71),Z5551,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u99 Z2233 99),Z3596⟩,⟨⟨(R u65 Z422 65),(R Z5022 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1439 92),(R (R Z5731 u38 38) u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,Z2454,Z3881⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5280 u22 22),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1750 114),Z6920,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u56 Z2884 56),(R Z4367 u127 127)⟩,⟨⟨(R u114 Z909 114),(R Z5420 u38 38),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1992 7),(R Z7384 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,(R (R Z4749 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4792 u12 12),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5452,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2061,(R Z7656 u108 108),Z2061,Z2061⟩,Z3430⟩,⟨⟨(R u7 Z308 7),(R Z4944 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1271 121),(R (R Z5607 u38 38) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2318 u46 46) u61 61),Z3691⟩,⟨⟨(R Z492 u78 78),(R Z5201 u22 22),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u126 Z1544 126),(R Z5810 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R u71 Z746 71),Z5328,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z7064 u108 108),Z1831,Z1831⟩,(R u57 Z3021 57),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4821 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5493 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z7792 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3491⟩,⟨⟨Z334,(R Z4969 u78 78),Z334,Z334⟩,⟨Z1341,(R Z5658 u38 38),Z1341,Z1341⟩,(R u126 Z2391 126),Z3750⟩,⟨⟨(R u92 Z575 92),(R Z5233 u22 22),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1603 u127 127),(R Z6802 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u56 Z2672 56),(R Z4247 u22 22)⟩,⟨⟨(R Z805 u78 78),Z5353,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1863,(R Z7167 u108 108),Z1863,Z1863⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4849 u12 12) u38 38),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5531 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2180,Z3564⟩,⟨⟨(R u71 Z367 71),(R Z5000 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5691,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2428,Z3854⟩,⟨⟨Z638,(R (R Z5261 u22 22) u38 38),Z638,Z638⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4305⟩,⟨⟨(R Z859 u113 113),Z5390,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1957,(R Z7288 u108 108),Z1957,Z1957⟩,(R (R Z3315 u120 120) u127 127),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4887 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z5570,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2243,Z3613⟩,⟨⟨(R u65 Z430 65),(R Z5034 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5746 u38 38) u127 127),Z1461,Z1461⟩,Z2472,Z3886⟩,⟨⟨(R u7 Z707 7),(R Z5290 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1755 114),(R Z6942 u108 108),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u56 (R u54 Z2891 54) 56),(R Z4379 u38 38)⟩,⟨⟨(R Z938 u20 20),Z5426,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7407 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3359,(R (R Z4770 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4799 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5457 u38 38),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2074,(R Z7682 u108 108),Z2074,Z2074⟩,Z3446⟩,⟨⟨(R u7 Z316 7),(R Z4952 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2336,Z3710⟩,⟨⟨(R Z517 u12 12),(R (R Z5211 u22 22) u38 38),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1558,(R Z5837 u127 127),Z1558,Z1558⟩,Z2620,(R Z4116 u78 78)⟩,⟨⟨Z758,Z5333,Z758,Z758⟩,⟨Z1836,(R Z7103 u108 108),Z1836,Z1836⟩,(R u57 Z3031 57),(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4828 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R Z5510 u38 38),Z1110,Z1110⟩,⟨(R u121 Z2123 121),(R Z7839 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3503⟩,⟨⟨(R u7 Z338 7),(R (R Z4978 u78 78) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5664,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2404,Z3757⟩,⟨⟨(R u92 Z584 92),(R Z5239 u22 22),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1614,Z6838,Z1614,Z1614⟩,(R u114 Z2695 114),Z4259⟩,⟨⟨(R Z810 u78 78),Z5361,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7185,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u126 Z3202 126),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4854 u12 12) u38 38),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R Z5535 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2187 u122 122),Z3572⟩,⟨⟨Z386,(R (R Z5010 u38 38) u78 78),Z386,Z386⟩,⟨(R u92 Z1427 92),(R Z5709 u38 38),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2434,Z3861⟩,⟨⟨(R Z649 u78 78),(R Z5268 u22 22),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,Z2842,Z4313⟩,⟨⟨(R u84 Z891 84),Z5398,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1973 u118 118),(R Z7316 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3323,(R (R Z4737 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4922 u22 22) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5587 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,Z2248,Z3618⟩,⟨⟨Z447,(R (R Z5041 u78 78) u127 127),Z447,Z447⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5760 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2480 u46 46) u64 64),(R Z4004 u12 12)⟩,⟨⟨(R u7 Z716 7),(R (R Z5306 u22 22) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z6988 u108 108),Z1760,Z1760⟩,(R u57 Z2940 57),Z4403⟩,⟨⟨(R u84 Z945 84),(R Z5432 u38 38),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2018 71),(R Z7457 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3380,(R (R Z4774 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4812 u12 12) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5465,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2080 u120 120),(R Z7719 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3454⟩,⟨⟨(R u71 Z321 71),(R Z4956 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1296,Z5630,Z1296,Z1296⟩,(R Z2345 u125 125),Z3719⟩,⟨⟨Z526,(R Z5220 u22 22),Z526,Z526⟩,⟨Z1566,Z6713,Z1566,Z1566⟩,(R u99 Z2647 99),(R Z4203 u22 22)⟩,⟨⟨Z774,(R Z5341 u38 38),Z774,Z774⟩,⟨(R u99 Z1845 99),(R Z7124 u108 108),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z3047 121),(R Z4523 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4838 u12 12) u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u118 118),Z5516,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2131,Z3521⟩,⟨⟨(R u7 Z342 7),(R Z4983 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1372 92),(R Z5671 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2411,Z3763⟩,⟨⟨Z599,(R Z5249 u22 22),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6870 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u114 Z2706 114),(R Z4271 u38 38)⟩,⟨⟨(R u1 Z823 1),(R Z5368 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z7234 u108 108),Z1902,Z1902⟩,Z3231,Z4643⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4861 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),Z5543,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2210 u35 35),Z3589⟩,⟨⟨(R u1 Z398 1),(R Z5014 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5723 u38 38),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2450 u127 127),Z3866⟩,⟨⟨Z654,(R Z5275 u22 22),Z654,Z654⟩,⟨Z1743,Z6898,Z1743,Z1743⟩,(R (R Z2876 u120 120) u127 127),(R Z4327 u38 38)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R Z5411 u127 127),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1977,Z7362,Z1977,Z1977⟩,Z3337,(R (R Z4741 u12 12) u78 78)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4932 u22 22) u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1225 84),Z5593,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2256,Z3635⟩,⟨⟨Z460,(R Z5193 u22 22),Z460,Z460⟩,⟨(R Z1495 u125 125),(R Z5767 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2503 u108 108),(R Z4044 u12 12)⟩,⟨⟨(R u7 Z723 7),Z5315,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1805 99),(R Z7027 u108 108),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4424⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z5438,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2023 71),(R Z7535 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,(R (R (R Z4783 u12 12) u22 22) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4789 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5446,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z2052 u38 38),(R Z7627 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3425⟩,⟨⟨(R Z298 u78 78),(R Z4940 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5601 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2308,Z3670⟩,⟨⟨(R Z487 u78 78),(R Z5198 u22 22),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u126 Z1535 126),Z5800,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u114 Z2602 114),(R Z4067 u78 78)⟩,⟨⟨(R u71 Z740 71),Z5325,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z7049 u108 108),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z3018,Z4451⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4817 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1058 117),Z5486,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),(R Z7783 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨(R u71 Z331 71),(R Z4966 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1317 92),(R Z5646 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u126 Z2382 126),Z3737⟩,⟨⟨(R Z544 u67 67),(R Z5226 u22 22),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1600,(R Z6760 u108 108),Z1600,Z1600⟩,(R Z2661 u113 113),(R Z4223 u22 22)⟩,⟨⟨Z791,Z5350,Z791,Z791⟩,⟨(R u99 Z1854 99),(R Z7159 u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3071,(R Z4548 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4844 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5525,Z1129,Z1129⟩,(R (R Z2161 u46 46) u58 58),Z3548⟩,⟨⟨(R u71 Z364 71),(R Z4992 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1377 92),Z5682,(R u92 Z1377 92),(R u92 Z1377 92)⟩,Z2423,Z3830⟩,⟨⟨Z620,(R (R Z5258 u22 22) u38 38),Z620,Z620⟩,⟨(R u1 Z1669 1),Z6885,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4285⟩,⟨⟨(R u65 Z849 65),Z5380,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z7279 u108 108),Z1919,Z1919⟩,(R u126 Z3302 126),Z4703⟩⟩,⟨⟨⟨Z194,(R Z4876 u12 12),Z194,Z194⟩,⟨(R u71 Z1169 71),Z5557,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2234,Z3606⟩,⟨⟨(R u65 Z424 65),(R Z5027 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5736 u38 38),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2459,Z3882⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5283 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1752 114),Z6923,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u56 Z2885 56),Z4371⟩,⟨⟨Z917,Z5421,Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z7388 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R (R (R Z4750 u12 12) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4794 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5453 u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2067,(R Z7663 u108 108),Z2067,Z2067⟩,Z3441⟩,⟨⟨(R u7 Z309 7),(R Z4945 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1274 121),Z5609,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2319 u46 46) u61 61),Z3696⟩,⟨⟨Z493,(R Z5206 u22 22),Z493,Z493⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z4089 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5329 u38 38),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,Z7073,Z1832,Z1832⟩,(R u57 Z3022 57),Z4493⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4824 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,Z5501,Z1104,Z1104⟩,⟨(R u121 Z2117 121),(R Z7804 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨(R u7 Z335 7),(R Z4971 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5661 u38 38),Z1358,Z1358⟩,Z2401,Z3753⟩,⟨⟨Z577,(R Z5235 u22 22),Z577,Z577⟩,⟨(R Z1604 u127 127),(R Z6825 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2674,(R Z4248 u22 22)⟩,⟨⟨(R Z806 u78 78),Z5355,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1870 u108 108),(R Z7169 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4850 u12 12) u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5532 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2183 u108 108) u122 122),Z3566⟩,⟨⟨(R u71 Z368 71),(R (R Z5001 u78 78) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1423 92),(R Z5692 u127 127),(R u92 Z1423 92),(R u92 Z1423 92)⟩,Z2429,Z3858⟩,⟨⟨Z644,(R (R Z5263 u22 22) u38 38),Z644,Z644⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,Z4307⟩,⟨⟨Z864,Z5392,Z864,Z864⟩,⟨Z1963,(R Z7289 u108 108),Z1963,Z1963⟩,Z3317,(R (R (R Z4734 u12 12) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4888 u12 12) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z5579,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2244,Z3614⟩,⟨⟨(R u65 Z431 65),(R (R Z5035 u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5752 u38 38) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z3983 u12 12) u22 22)⟩,⟨⟨(R u7 Z710 7),(R (R Z5291 u22 22) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z6955 u108 108),Z1756,Z1756⟩,(R u56 (R u54 Z2894 54) 56),(R Z4380 u38 38)⟩,⟨⟨(R Z940 u20 20),Z5429,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2012 71),(R Z7419 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372,(R (R Z4771 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4800 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R Z5459 u38 38),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2077 u120 120),(R Z7684 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3449⟩,⟨⟨(R u7 Z317 7),(R Z4953 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5616 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2339,Z3713⟩,⟨⟨(R Z518 u12 12),(R Z5212 u22 22),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1560,Z5845,Z1560,Z1560⟩,(R Z2634 u35 35),(R Z4191 u22 22)⟩,⟨⟨Z761,Z5338,Z761,Z761⟩,⟨Z1837,(R Z7114 u108 108),Z1837,Z1837⟩,(R u57 Z3032 57),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4830 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z5511,Z1113,Z1113⟩,⟨(R u121 Z2125 121),(R Z7845 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3505⟩,⟨⟨(R u7 Z339 7),(R Z4979 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1368 92),Z5665,(R u92 Z1368 92),(R u92 Z1368 92)⟩,Z2405,Z3759⟩,⟨⟨(R u92 Z586 92),(R Z5245 u22 22),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6852 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u114 (R u84 Z2696 84) 114),Z4260⟩,⟨⟨Z811,(R Z5362 u127 127),Z811,Z811⟩,⟨(R Z1897 u53 53),(R Z7198 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3203 126),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4857 u12 12) u38 38),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5540 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2188 u108 108) u122 122),Z3574⟩,⟨⟨Z387,(R (R (R Z5011 u38 38) u78 78) u127 127),Z387,Z387⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5712 u38 38),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2438,Z3862⟩,⟨⟨(R Z650 u78 78),(R Z5269 u22 22),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6895,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R Z2851 u53 53),Z4315⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5401,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1974 u118 118),(R Z7328 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3325,(R (R Z4738 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4925 u22 22) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),Z5588,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2250,Z3619⟩,⟨⟨Z450,(R Z5049 u78 78),Z450,Z450⟩,⟨(R Z1473 u61 61),Z5761,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2489,(R Z4011 u12 12)⟩,⟨⟨(R u7 Z719 7),(R (R Z5312 u22 22) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1793 99),(R Z7005 u108 108),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u57 Z2941 57),Z4415⟩,⟨⟨(R u84 Z950 84),Z5433,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2019 71),(R Z7464 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R (R Z4775 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4813 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u53 53),Z5466,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2081 u120 120),(R Z7723 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R Z4958 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5631 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2346 u125 125),Z3722⟩,⟨⟨Z529,(R (R Z5221 u22 22) u127 127),Z529,Z529⟩,⟨Z1577,(R Z6727 u108 108),Z1577,Z1577⟩,(R u99 Z2649 99),(R Z4207 u22 22)⟩,⟨⟨Z778,Z5342,Z778,Z778⟩,⟨(R u99 Z1847 99),Z7127,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z3048 121),(R Z4524 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),Z5519,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2136,Z3522⟩,⟨⟨(R u7 Z343 7),(R Z4984 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1373 92),Z5673,(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2412,Z3764⟩,⟨⟨Z603,(R Z5251 u22 22),Z603,Z603⟩,⟨(R u92 Z1637 92),(R Z6874 u108 108),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u114 (R u84 Z2707 84) 114),Z4275⟩,⟨⟨(R u1 Z830 1),(R Z5371 u38 38),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u117 Z1903 117),(R Z7244 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z3232 u61 61) u64 64),Z4644⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4863 u12 12),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1161 71),Z5544,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u99 Z2226 99),Z3591⟩,⟨⟨(R u65 Z415 65),(R Z5019 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1432 92),(R (R Z5724 u38 38) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,(R Z2451 u127 127),Z3868⟩,⟨⟨Z657,(R (R Z5276 u22 22) u127 127),Z657,Z657⟩,⟨(R u114 Z1744 114),Z6899,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u56 (R u54 Z2879 54) 56),Z4331⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z5417 u127 127),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u7 Z1981 7),(R Z7366 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3339,(R (R Z4743 u12 12) u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4935 u22 22) u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1232 u120 120),Z5596,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2259,Z3653⟩,⟨⟨Z470,(R Z5194 u22 22),Z470,Z470⟩,⟨(R Z1497 u125 125),Z5772,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2504,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5316 u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7031 u108 108),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2956 121),(R Z4427 u38 38)⟩,⟨⟨(R u84 Z1000 84),Z5441,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2030,(R Z7553 u108 108),Z2030,Z2030⟩,Z3388,(R Z4785 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4790 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5447,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2057,(R Z7628 u108 108),Z2057,Z2057⟩,Z3427⟩,⟨⟨(R u7 Z304 7),(R (R Z4941 u38 38) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),(R Z5603 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3689⟩,⟨⟨(R Z489 u78 78),(R Z5199 u22 22),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u126 Z1539 126),(R Z5801 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z4068 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5326 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z7053,Z1818,Z1818⟩,(R u57 Z3019 57),Z4463⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4818 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R Z5487 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z7787 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472⟩,⟨⟨(R u71 Z332 71),(R Z4967 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R Z5652 u127 127),Z1322,Z1322⟩,(R u126 Z2386 126),Z3739⟩,⟨⟨(R Z545 u67 67),(R Z5227 u22 22),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1601 u127 127),(R Z6775 u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2666,(R Z4227 u22 22)⟩,⟨⟨Z802,(R Z5351 u127 127),Z802,Z802⟩,⟨Z1856,(R Z7163 u108 108),Z1856,Z1856⟩,(R (R Z3092 u58 58) u64 64),Z4560⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4847 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5527,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2162 u46 46) u58 58),Z3550⟩,⟨⟨(R u71 Z365 71),(R Z4995 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1378,Z5685,Z1378,Z1378⟩,Z2426,Z3835⟩,⟨⟨Z621,(R (R Z5259 u22 22) u38 38),Z621,Z621⟩,⟨(R u1 Z1678 1),Z6886,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4288⟩,⟨⟨(R u65 Z851 65),(R Z5381 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z7283 u108 108),Z1951,Z1951⟩,(R u126 Z3303 126),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4881 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5564,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u99 Z2235 99),Z3609⟩,⟨⟨(R u65 Z427 65),(R Z5029 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1443 92),(R (R Z5737 u38 38) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2461,Z3883⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5284 u22 22) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1753,(R Z6928 u108 108),Z1753,Z1753⟩,(R u56 Z2888 56),Z4372⟩,⟨⟨Z932,Z5423,Z932,Z932⟩,⟨(R u7 Z1997 7),(R Z7392 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355,(R (R Z4768 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4797 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5454 u38 38),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2069,(R Z7674 u108 108),Z2069,Z2069⟩,Z3443⟩,⟨⟨(R u7 Z314 7),(R Z4950 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5610,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2320 u46 46) u61 61),Z3707⟩,⟨⟨(R Z514 u12 12),(R (R Z5207 u22 22) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z4103 u78 78)⟩,⟨⟨(R u71 Z749 71),Z5330,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z7078 u108 108),Z1833,Z1833⟩,(R u57 Z3029 57),Z4495⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4825 u12 12) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5508 u127 127),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z7833 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨(R u7 Z336 7),(R Z4972 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5662 u38 38) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2402,Z3754⟩,⟨⟨(R u92 Z578 92),(R Z5237 u22 22),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1605 u127 127),Z6830,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u56 Z2683 56),(R (R Z4251 u22 22) u127 127)⟩,⟨⟨(R Z807 u78 78),Z5356,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1871,Z7179,Z1871,Z1871⟩,(R u92 Z3115 92),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4851 u12 12) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5533 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2185 u108 108) u122 122),Z3569⟩,⟨⟨(R u71 Z369 71),(R (R Z5002 u38 38) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1424 92),(R Z5701 u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,Z2431,Z3859⟩,⟨⟨(R Z646 u78 78),(R (R Z5266 u22 22) u38 38),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6890,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u56 Z2830 56),Z4308⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5395,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1968,Z7298,Z1968,Z1968⟩,Z3318,(R (R Z4735 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4903 u12 12) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z5580 u127 127),Z1177,Z1177⟩,Z2245,Z3615⟩,⟨⟨Z436,(R Z5037 u78 78),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5754,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2477 u46 46) u64 64),(R Z3988 u12 12)⟩,⟨⟨(R u7 Z713 7),(R Z5296 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1757 114),(R Z6967 u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u56 Z2897 56),Z4383⟩,⟨⟨(R Z942 u20 20),(R Z5430 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2013 71),(R Z7430 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373,(R (R Z4772 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4801 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5462 u38 38),Z1023,Z1023⟩,⟨Z2078,(R Z7701 u108 108),Z2078,Z2078⟩,Z3451⟩,⟨⟨(R u71 Z318 71),(R Z4954 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,Z5617,Z1282,Z1282⟩,(R Z2342 u125 125),Z3715⟩,⟨⟨Z519,(R Z5214 u22 22),Z519,Z519⟩,⟨Z1562,(R Z5852 u127 127),Z1562,Z1562⟩,Z2644,(R Z4195 u22 22)⟩,⟨⟨Z768,(R Z5339 u127 127),Z768,Z768⟩,⟨Z1838,Z7119,Z1838,Z1838⟩,(R u57 Z3033 57),(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4836 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,Z5513,Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z7851 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517⟩,⟨⟨(R u7 Z340 7),(R (R Z4980 u38 38) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1369 92),Z5667,(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2407,Z3760⟩,⟨⟨(R u92 Z589 92),(R (R Z5247 u22 22) u38 38),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6855,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2700,Z4263⟩,⟨⟨(R u1 Z814 1),(R Z5365 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z7211 u108 108),Z1899,Z1899⟩,(R u126 Z3209 126),Z4624⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4858 u12 12) u38 38) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5541 u38 38) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2189,Z3575⟩,⟨⟨(R u1 Z389 1),(R Z5012 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5715 u38 38),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2440,Z3863⟩,⟨⟨Z651,(R Z5270 u22 22),Z651,Z651⟩,⟨Z1740,Z6896,Z1740,Z1740⟩,(R u117 Z2863 117),Z4319⟩,⟨⟨(R u114 Z897 114),(R Z5402 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1975 u118 118),(R Z7339 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3326,(R (R Z4739 u12 12) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4926 u22 22) u38 38) u78 78),Z247,Z247⟩,⟨(R u84 Z1220 84),Z5590,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2253,Z3620⟩,⟨⟨Z458,(R (R Z5050 u78 78) u127 127),Z458,Z458⟩,⟨Z1485,Z5763,Z1485,Z1485⟩,(R Z2501 u108 108),(R Z4031 u12 12)⟩,⟨⟨(R u7 Z720 7),Z5313,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1799 99),(R Z7012 u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z2946 57),Z4416⟩,⟨⟨(R u84 Z952 84),Z5435,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7475 u108 108),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3384,(R (R Z4776 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4814 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5471,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2082 u120 120),(R Z7727 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R Z4959 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5633,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2347 u125 125),Z3727⟩,⟨⟨Z538,(R Z5223 u22 22),Z538,Z538⟩,⟨Z1579,Z6732,Z1579,Z1579⟩,(R u99 Z2656 99),(R (R Z4211 u22 22) u38 38)⟩,⟨⟨(R Z780 u12 12),Z5344,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1848 99),(R Z7141 u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z3058 121),(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4840 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R Z5520 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2151,Z3545⟩,⟨⟨(R u71 Z361 71),(R Z4989 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1374 92),Z5678,(R u92 Z1374 92),(R u92 Z1374 92)⟩,Z2413,Z3789⟩,⟨⟨Z606,(R Z5253 u22 22),Z606,Z606⟩,⟨(R u92 Z1638 92),(R Z6878 u108 108),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u114 (R u84 Z2708 84) 114),Z4279⟩,⟨⟨(R u65 Z840 65),(R (R Z5372 u38 38) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),(R Z7261 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3233 u61 61) u64 64),Z4655⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4866 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1163 71),Z5549,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u99 Z2230 99),Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5020 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5727 u38 38),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R Z2452 u127 127),Z3875⟩,⟨⟨Z663,(R Z5277 u22 22),Z663,Z663⟩,⟨(R u114 Z1746 114),Z6900,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u56 (R u54 Z2881 54) 56),Z4351⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5418,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u7 Z1986 7),Z7367,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341,(R (R Z4744 u12 12) u78 78)⟩⟩,⟨⟨⟨Z289,(R Z4937 u78 78),Z289,Z289⟩,⟨Z1235,(R Z5597 u127 127),Z1235,Z1235⟩,(R Z2267 u12 12),Z3661⟩,⟨⟨Z476,(R Z5195 u22 22),Z476,Z476⟩,⟨(R Z1498 u125 125),(R Z5773 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2505 u108 108),(R Z4059 u78 78)⟩,⟨⟨(R u71 Z733 71),Z5317,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7032 u108 108),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2957 121),Z4432⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5442 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2035,(R Z7561 u108 108),Z2035,Z2035⟩,Z3390,(R Z4786 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24874 ok24874)
