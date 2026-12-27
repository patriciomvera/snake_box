import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s35095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 122058140024926) (lf 57349)) (node (lf 55528894341157) (lf 981902372551442443) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 9371900851529957670964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17248821457) (lf 7453160220494521352200) (lf 17248821457) (lf 17248821457))) (node (node (lf 9739988966106397196292) (lf 3211625) (lf 909828291207708714) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 15435874328) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 136352327729216) (lf 114912724082829) (lf 114912724082829)) (node (lf 827469) (lf 6272586616372495335436) (lf 827469) (lf 827469))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 119857237147676) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 9371981929517390020684) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 909815095591780372) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404368998033136959498) (lf 1035927978913873974) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685058221) (lf 9371810775139363586092) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 134703329050692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 7453376400973216923670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204357) (lf 3522881) (lf 111061412675658) (lf 1204357)) (node (lf 125906229502117) (lf 1144034160575987723) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 999887087334047752) (lf 1859747) (lf 1859747))) (node (node (lf 24740957921293) (lf 3506547) (lf 7453340386469849055280) (lf 24740957921293)) (node (lf 846771849111306380) (lf 1026937269984591896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 119861129461846) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 7453223273088327909388) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 1026906486276390940) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8043744272225569259548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 8412724221582542372950) (lf 14295802005) (lf 14295802005)) (node (lf 17249018103) (lf 101165002719252) (lf 17249018103) (lf 17249018103))) (node (node (lf 103914654638235) (lf 15033491552) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551833775) (lf 9371909854331165917228) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 134701315325990) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 936836693758705690) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 891802893152731172) (lf 1409359877)) (node (lf 127005875364007) (lf 10469212184) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382981) (lf 7822338321638029361206) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 101164197412872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 3506559) (lf 999907981276201030) (lf 139275)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 136354877866086) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7305766414088694906892) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 819754097288069172) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 8043591158634331406380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716439) (lf 9371972933313251541088) (lf 16577716439) (lf 16577716439)) (node (lf 141304358756543) (lf 909815095725998102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8117414157133615939724) (lf 954868683179196480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 8264961099116549947444) (lf 106115557171361) (lf 106115557171361)) (node (lf 105784551419033653416149022) (lf 1103490773108179006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 7453376403172240179226) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7231979452087373643814) (lf 11074183301)) (node (lf 101166882275464) (lf 12080021528) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893214411) (lf 9371909859828724056118) (lf 13893214411) (lf 13893214411)) (node (lf 1108012517094375590) (lf 828743704692031500) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 105562176487448) (lf 936853183077679166) (lf 1695879)) (node (lf 12953460909) (lf 9150359765465805717532) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 8412724209487914467392) (lf 15101206733) (lf 15101206733)) (node (lf 1108019663920054450) (lf 6051207677487115059220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84022336846697872777953286) (lf 1026919680415924276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950551) (lf 1103478675124649996) (lf 16711950551) (lf 16711950551)) (node (lf 17249018049) (lf 7305703369191469744150) (lf 17249018049) (lf 17249018049))) (node (node (lf 123158188531856) (lf 1144026464598868044) (lf 123158188531856) (lf 123158188531856)) (node (lf 97322144410151951708749891) (lf 8265006135112823734324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621446862) (lf 134706147213416) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260711) (lf 891803996422455334) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548869) (lf 3424567) (lf 909831589071503422) (lf 548869)) (node (lf 10773348927598900822020) (lf 1035945571099918422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295802051) (lf 9150548929844295155764) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005126304) (lf 6493947543058389352456) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1122437) (lf 3342701) (lf 855777394668585002) (lf 1122437)) (node (lf 97318390292645) (lf 981890277923356696) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 119860458373196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 819740903416971292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 139648446742556) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 9371909876321398472788) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7453223277486374420500) (lf 17114783975) (lf 17114783975))) (node (node (lf 119857237680266) (lf 12885426187) (lf 119857237680266) (lf 119857237680266)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 134705073881182) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 8781541974282720559126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3195205) (lf 828753601907441700) (lf 1204359)) (node (lf 1368103) (lf 1144037459715145824) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 125356540198966) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 828753600028393480) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 909823888732012592) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 981902372551442456) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 136353804124246) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 8191102043237306908684) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 1144000075715018763) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8265123215508996046876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 9371972927815693402198) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105565) (lf 8191264177221939052564) (lf 2105565) (lf 2105565))) (node (node (lf 103914386186381) (lf 15301959780) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287656622) (lf 9371927868729675431980) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332690034775) (lf 1103486374122078256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 828755801064947750) (lf 2483134469)) (node (lf 11208532105) (lf 1026906483658555416) (lf 11208532105) (lf 11208532105)) (node (lf 14027382921) (lf 8412634131997808754742) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798918) (lf 7453376393276635529224) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 1105931) (lf 111063023288394) (lf 253963)) (node (lf 12819226791) (lf 1144039658134208536) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252525584) (lf 8265060184905422045248) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 679987) (lf 7453367388276404027404) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 864790093561856052) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 9371981942711529554020) (lf 16577650839) (lf 16577650839)) (node (lf 140203773386943) (lf 1071944682311630870) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 1008911876090232843) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 105565196386356) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025195735) (lf 1103490773510832196) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 909811794104107034) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3277151) (lf 7674737338654227218470) (lf 1105927)) (node (lf 1342097980676988938) (lf 1116991671687872536) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14698537163) (lf 9371954895824997842998) (lf 14698537163) (lf 14698537163)) (node (lf 197919140266084) (lf 7453151215494289850380) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1140957193) (lf 117656804573208) (lf 8191291226307494019142) (lf 1140957193)) (node (lf 11879686289) (lf 8043591149838238384156) (lf 11879686289) (lf 11879686289)) (node (lf 1712273) (lf 9371981922920320254016) (lf 1712273) (lf 1712273)) (node (lf 2007221) (lf 7453160227091591118868) (lf 2007221) (lf 2007221))) (node (node (lf 100065692762246) (lf 1116991672963498036) (lf 100065692762246) (lf 100065692762246)) (node (lf 136901614297269) (lf 125355869110316) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040021) (lf 134702523645972) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 981901276059746388) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 7822338320538517733428) (lf 15235326147) (lf 15235326147)) (node (lf 23623114846) (lf 7453115184498247565320) (lf 23623114846) (lf 23623114846)) (node (lf 3195179) (lf 91270203375654) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 936856485370658884) (lf 286731)) (node (lf 125905692565667) (lf 1144031961552699403) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 9150566944242804670516) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 7674539163777948139528) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3285391) (lf 891806191687614506) (lf 221195)) (node (lf 95119232770189) (lf 1144019866924613656) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 136353133035596) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584176538181550126) (lf 747685508469276684) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 954848891969896476) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 8043699236229295472668) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647172) (lf 8412724220483030745172) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577781943) (lf 8191102047635353419796) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 14228185172) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 8412670155297269645356) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 1103490771363348516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 936831192845123606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3211591) (lf 7453277329477995986980) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1144039658738401380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504854511622) (lf 7527136373262611120182) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 125909316706469) (lf 8191102041038283653128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 3539321) (lf 909831590682116158) (lf 112710479093893)) (node (lf 4228243499) (lf 1117010363385823256) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 136354072559706) (lf 14027448519) (lf 14027448519)) (node (lf 17248936113) (lf 7453250294686092181516) (lf 17248936113) (lf 17248936113))) (node (node (lf 46731190542357) (lf 819749693805658123) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 9371972895929856196636) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 8486511200076538052698) (lf 65427317907479) (lf 65427317907479)) (node (lf 1810621) (lf 7674539171474529533974) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682645) (lf 16643981319) (lf 121506840682645) (lf 121506840682645)) (node (lf 21475369022) (lf 9150611975841031946284) (lf 21475369022) (lf 21475369022)) (node (lf 53332690001999) (lf 1103503966308384816) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 855785095410728998) (lf 4630814725)) (node (lf 12416589989) (lf 864785690750451736) (lf 12416589989) (lf 12416589989)) (node (lf 1613961) (lf 8043735279319965663286) (lf 1613961) (lf 1613961)) (node (lf 127008828350631) (lf 8191264170624869285896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 7453367415764194721854) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 94568469331996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 7896161332227578953792) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 891789699013197836) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519248530) (lf 954862086377865268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 7896026213243641315372) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1103473177297993736) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708313116862) (lf 828753600967917590) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375858207) (lf 1035933476740448320) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 119858847760436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202833862863) (lf 1103496271203270726) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 909817295420342308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3408225) (lf 909818391173873702) (lf 581639)) (node (lf 11745452195) (lf 1026920777309929496) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 9372062982216054931510) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 8781316788803793485836) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 123154362794008) (lf 8191291228506517274698) (lf 5435957257)) (node (lf 12953460881) (lf 7084369465202851627036) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 8043744298613848326220) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 738678309751390228) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 12214951990) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 7527136367765052981292) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 1103478676064174106) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 101165136936982) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 1026937269984591883) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8412634130898297126964) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 8191020976244990836744) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 891809493980594224) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 999907979665588294) (lf 548899)) (node (lf 15369347237) (lf 1035947770123173978) (lf 15369347237) (lf 15369347237)) (node (lf 14295801989) (lf 9371972909123995729972) (lf 14295801989) (lf 14295801989)) (node (lf 1892579) (lf 855771899257929736) (lf 1892579) (lf 1892579))) (node (node (lf 1269899) (lf 3359091) (lf 8781559999676346351658) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1035940071326973976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 891800696545394700) (lf 1958095) (lf 1958095))) (node (node (lf 12013707411) (lf 963856091493089308) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 7896161312436369653788) (lf 103916265447589) (lf 103916265447589)) (node (lf 186922681532436) (lf 9371981933915436531796) (lf 186922681532436) (lf 186922681532436)) (node (lf 206716307161192) (lf 891813891221798932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279038238836817932) (lf 14362435670) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719070564040734) (lf 8043744281021662281772) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853149) (lf 134702523793446) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 765699907918315546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7453340379872779288612) (lf 1597603)) (node (lf 15503515811) (lf 1144040758518464614) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 8265006136212335362102) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 855785093397463048) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 909834889216999492) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1117012562409111576) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 136354475212896) (lf 14966972619) (lf 14966972619)) (node (lf 17181819056) (lf 882806691430170636) (lf 17181819056) (lf 17181819056))) (node (node (lf 46732801187861) (lf 1026915282369413164) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 7084360466799689891884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038389123694614) (lf 9371981937213971415130) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 792721505414152214) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572181645) (lf 17046683655) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 100067638165556) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 134704134553680) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424537) (lf 909828290133966874) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 936849888703545382) (lf 13221568645)) (node (lf 828759099600830600) (lf 981879282806915096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 9371900852629469298742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 100064618266648) (lf 891817186803892286) (lf 1695889)) (node (lf 106114751783085) (lf 7895981168451274506268) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712335) (lf 8043744292016778559552) (lf 1712335) (lf 1712335)) (node (lf 2023603) (lf 909804097522712588) (lf 2023603) (lf 2023603))) (node (node (lf 47830433718291) (lf 981883680853491723) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 134699302060040) (lf 15101255893) (lf 15101255893)) (node (lf 17249067233) (lf 8191102048734865047574) (lf 17249067233) (lf 17249067233))) (node (node (lf 105563922071696) (lf 1026932874555457612) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033730115) (lf 136351522422836) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 1103496271471706186) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 792724804620124198) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3539297) (lf 999890383721447462) (lf 1630343)) (node (lf 26941055131661) (lf 14362001432) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 119859653066816) (lf 5436448837) (lf 5436448837)) (node (lf 15973761194) (lf 7453160222693544607756) (lf 15973761194) (lf 15973761194))) (node (node (lf 11879456909) (lf 126452897726488) (lf 1071978764487688286) (lf 11879456909)) (node (lf 12282405043) (lf 9371765730346996776988) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 8412724216084984234060) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 101165808386068) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 8265006130714777223212) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558295504352788506) (lf 134701584220202) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 8191210135125922136086) (lf 3326211) (lf 3326211))) (node (node (lf 12013887651) (lf 1117009265149542484) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 8043735278220454035508) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345490593) (lf 6272568599774962565128) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326257) (lf 107764488863812) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 12349341800) (lf 90117)) (node (lf 55528894275589) (lf 1008923973335646294) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 8043744285419708792884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101206689) (lf 7674521149379438624776) (lf 15101206689) (lf 15101206689))) (node (node (lf 1188959098322862084) (lf 3228009) (lf 936849888971980842) (lf 1188959098322862084)) (node (lf 3288703013) (lf 16643981336) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849541) (lf 139650862661696) (lf 121509793849541) (lf 121509793849541)) (node (lf 827437) (lf 828747003226963980) (lf 827437) (lf 827437))) (node (node (lf 11879587985) (lf 810733703893778460) (lf 11879587985) (lf 11879587985)) (node (lf 819754100241744018) (lf 123155772080156) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14698602707) (lf 8043744303011894837332) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 134703463268422) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7674737329858134196246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3547567) (lf 1071967772726902858) (lf 1335429)) (node (lf 125905692565637) (lf 1026943867054456843) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 87970057879560) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3252619) (lf 855780693203468336) (lf 42334217805837)) (node (lf 846773498580074636) (lf 1035944469373550616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 828753600296828940) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 1035913685531148316) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8486511197877514797142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 7453340371076686266388) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506840682651) (lf 15033524320) (lf 121506840682651) (lf 121506840682651)) (node (lf 105565935550638) (lf 8265123224305089069100) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 1103512761730449446) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 999887088542007322) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 7674755351953225105444) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 918820090991050776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 7896125297933001785398) (lf 1630405) (lf 1630405)) (node (lf 61029808365639) (lf 7453340364479616499720) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 3539327) (lf 1071965575314260038) (lf 253969)) (node (lf 11745452199) (lf 1144037459110920216) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 139653412798566) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 12080701492) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 8412526040109193527340) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038103) (lf 9371981940512506298464) (lf 14967038103) (lf 14967038103)) (node (lf 140204310388959) (lf 936836693490270230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117414155484147122316) (lf 963875882433953856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 8412535051706494795828) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424664121374) (lf 1103492972131467326) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7453340380972290916390) (lf 13221666949)) (node (lf 101166882259080) (lf 918833285130780696) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 8265123229802647207990) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365720617126) (lf 7010429357724455305228) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 112159246352408) (lf 7453376426261984362564) (lf 1695919)) (node (lf 1450157) (lf 9371720694350722990108) (lf 1450157) (lf 1450157)) (node (lf 14027432081) (lf 8486511185782886891584) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 1035926879402246196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 117659287601196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040023) (lf 1103490769752735756) (lf 2040023) (lf 2040023)) (node (lf 2105569) (lf 7453277321781414592534) (lf 2105569) (lf 2105569))) (node (node (lf 1335331) (lf 1144026463994478603) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8412580087702768582708) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088654) (lf 5460866824533992112136) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309863) (lf 909818394931970086) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 104464342908990) (lf 286727)) (node (lf 11611185315) (lf 1117010364392734806) (lf 11611185315) (lf 11611185315)) (node (lf 15369543875) (lf 9371909858729212428340) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 7010456377123196321800) (lf 1859683) (lf 1859683))) (node (node (lf 1187977) (lf 3162479) (lf 7453367404769078444074) (lf 1187977)) (node (lf 103915728511147) (lf 1008911876090232856) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 123158993305676) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648386740300070990) (lf 8191048000041778364428) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1204243) (lf 10470088732) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 8043645193033766928412) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 828753600833699860) (lf 17114783959) (lf 17114783959))) (node (node (lf 981870491076804746) (lf 12886040640) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356211743) (lf 9371864818334892130348) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867162) (lf 16442982504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3227973) (lf 7010510435711887654948) (lf 1335431)) (node (lf 56628540203047) (lf 1144037459110920203) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512300269574) (lf 126456051843126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139018789) (lf 7010510420318724866056) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 3449251) (lf 8781560002974881234992) (lf 112710479126669)) (node (lf 4228259887) (lf 1008923970718318616) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 139652339056726) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 828755799320117260) (lf 17114718415) (lf 17114718415))) (node (node (lf 29138736029715) (lf 1144000076588236828) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 8412697168098940895260) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9371981935014948159574) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105533) (lf 8781559987581718446100) (lf 2105533) (lf 2105533))) (node (node (lf 121506572230797) (lf 15436144742) (lf 121506572230797) (lf 121506572230797)) (node (lf 139650796011694) (lf 8412724198492798189612) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690034767) (lf 1103489672657010736) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 7453232287984164061210) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7453250308979743342630) (lf 4630618117)) (node (lf 12416589991) (lf 1116978477548142616) (lf 12416589991) (lf 12416589991)) (node (lf 1630345) (lf 8486421108292781178934) (lf 1630345) (lf 1630345)) (node (lf 108203214782563847118798886) (lf 7674737322161552801800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 116557292929035) (lf 1071971072872398928) (lf 385035)) (node (lf 16040452263) (lf 1144040757645852696) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 8412634137495366893632) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 7453376395475658784780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 918833289358835764) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 9372063007504822370404) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061708850118878) (lf 7305649325995941199894) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596059) (lf 1026926274868150283) (lf 6375596059) (lf 6375596059)) (node (lf 7121298999747529801888) (lf 112162266251316) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025195727) (lf 1103496271069052996) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 747687708834709540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73735) (lf 3318163) (lf 8191246172719034187814) (lf 73735)) (node (lf 1342097980609806346) (lf 12214255640) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698504387) (lf 9150611981338590085174) (lf 14698504387) (lf 14698504387)) (node (lf 197920146923622) (lf 7674512144379207122956) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 3288473613) (lf 119855827861528) (lf 8781587036667273412678) (lf 3288473613)) (node (lf 12953460881) (lf 8412526031313100505116) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 7896161338824648720460) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1144013270459334708) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953526455) (lf 126455380754476) (lf 12953526455) (lf 12953526455)) (node (lf 2040033) (lf 134700913049622) (lf 2040033) (lf 2040033)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 981901273039798283) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 7896125296833490157620) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 8190984947447971807240) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 891806195445710890) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 999906880153960516) (lf 548875)) (node (lf 125906229436579) (lf 1008926169741606923) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 9371927873127721943092) (lf 15369609413) (lf 15369609413)) (node (lf 1876195) (lf 8191047997842755108872) (lf 1876195) (lf 1876195))) (node (node (lf 352267) (lf 3309935) (lf 7674755355251759988778) (lf 352267)) (node (lf 97318390243469) (lf 963882476215304216) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 139651667968076) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 765699906978791436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570224147) (lf 954848888546885643) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995749) (lf 8412634117704157593628) (lf 103915996995749) (lf 103915996995749)) (node (lf 186922681647124) (lf 8486511196778003169364) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 14227767307) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 8486457131592242069548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 1103492970386636836) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8781587010278994346006) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3227975) (lf 891813892295540772) (lf 1597579)) (node (lf 10847144912193109417990) (lf 1144039659006836836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370116) (lf 7453250292487068925960) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 3187075) (lf 936853188446388286) (lf 112711552835717)) (node (lf 7449468971) (lf 1144031961552699416) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 139652607492186) (lf 14966989007) (lf 14966989007)) (node (lf 16040730801) (lf 8191120057635816423436) (lf 16040730801) (lf 16040730801))) (node (node (lf 29138736029701) (lf 11543085067) (lf 29138736029701) (lf 29138736029701)) (node (lf 65425170161703) (lf 9371981903129110954012) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104422856248672326) (lf 9150593986731289870426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753864720572) (lf 8191048005539336503318) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 103914654638221) (lf 16644104312) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 9150620983040286703660) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701911) (lf 134702926594110) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 765696606027989018) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 882806693175001126) (lf 9463472261)) (node (lf 11879620745) (lf 918828887084204056) (lf 11879620745) (lf 11879620745)) (node (lf 1712265) (lf 8265096208204882935862) (lf 1712265) (lf 1712265)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 94560952975371) (lf 882809987549134910) (lf 1187979)) (node (lf 1369121227842879504) (lf 7084324429206577840156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 8043735284817523802176) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 963869285364187188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 8043600165833586163756) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 134702523547656) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148553160883421374) (lf 7305658333195195957270) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863938193) (lf 1116998269764829248) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602263833815416992) (lf 123157382692916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 122610245099727) (lf 1103503967784779846) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 936838893184614436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122439) (lf 3440993) (lf 8781559997477323096102) (lf 1122439)) (node (lf 783720904639398026) (lf 12885426200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 112163071557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 6272568601973985820684) (lf 16040681643) (lf 16040681643))) (node (node (lf 5436219409) (lf 125353386082328) (lf 936859780147445834) (lf 5436219409)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 8265105227498765598796) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 747685509006147604) (lf 8121147447) (lf 8121147447))) (node (node (lf 153933305790484) (lf 864791193073483830) (lf 153933305790484) (lf 153933305790484)) (node (lf 136902151184565) (lf 7822284272944942678060) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 1103492969715548186) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 7305766419586253045782) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 1026937272601968724) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8486421107193269551156) (lf 15235375299) (lf 15235375299)) (node (lf 17248821471) (lf 5682272789415183171592) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 909823892490108976) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1071965573703647302) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1117012563415990362) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 9371981916323250487348) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 891800696276959240) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3391859) (lf 891813893100847152) (lf 1400971)) (node (lf 846773498580123812) (lf 1117004865827602456) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 1958063) (lf 909815095054909452) (lf 1958063) (lf 1958063))) (node (node (lf 14161191059) (lf 981870486713761803) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 8043735265026314502172) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 8412697199984778100822) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161192) (lf 909828289731313684) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 156132597465100) (lf 14630838362) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691372719) (lf 8265105209906579554348) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1103490771497566246) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 855771900465889306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 855774096133701668) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 1144050653854679160) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 8412580088802280210486) (lf 15503909063) (lf 15503909063)) (node (lf 57731273482279) (lf 891813890416492552) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 936856486981271620) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1144034160575987736) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 139653010145376) (lf 16040714443) (lf 16040714443)) (node (lf 15973613744) (lf 891813890684928012) (lf 15973613744) (lf 15973613744))) (node (node (lf 83417800140907063963435012) (lf 1116987274648551468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578662) (lf 7527082324569524437036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 9372063002007264231514) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563640382) (lf 101165808402454) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6936696433977169445004) (lf 17046757502) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7527091336166825705524) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 16443179112) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490073) (lf 7453340374375221149722) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 999900283486847014) (lf 10000375941)) (node (lf 101166882275492) (lf 1026915279751708696) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 8043744286519220420662) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846534) (lf 6124985642184786214924) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 100059182202891) (lf 7674755366246876266558) (lf 1433739)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 8412679173491640680512) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 8781559983183671934988) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 1008905281637974068) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761493) (lf 1103512759717183496) (lf 1761493) (lf 1761493)) (node (lf 17249067201) (lf 7305676347593705472022) (lf 17249067201) (lf 17249067201))) (node (node (lf 123156108116112) (lf 1117004866834595916) (lf 123156108116112) (lf 123156108116112)) (node (lf 5033746499) (lf 139650057355316) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 134704133898320) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 101166211137574) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3391845) (lf 8781650069469870669862) (lf 1122313)) (node (lf 3288703019) (lf 14630469656) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973564586) (lf 7674521151578461880332) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940557) (lf 126453166161944) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 105563585773596) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 855771900063236116) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 1008906381149601846) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559221) (lf 8412580083304722071596) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287405265141786) (lf 134701986873392) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 855766399552307222) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 1144030862645379156) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8265096207105371308084) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 828744803935240200) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 108864000491590) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 882809991307231294) (lf 155653)) (node (lf 10773132750418740527108) (lf 1008923970718318603) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940565911115702276) (lf 8265105214304626065460) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17248821409) (lf 8191029983444245594120) (lf 17248821409) (lf 17248821409))) (node (node (lf 1188963496369373188) (lf 3309929) (lf 101166479114282) (lf 1188963496369373188)) (node (lf 3288702989) (lf 17046683672) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 630829) (lf 7010456379322219577356) (lf 630829) (lf 630829))) (node (node (lf 14027071633) (lf 810733698323546123) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 125354795368476) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 8265105231896812109908) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 999887088139354132) (lf 16712130775) (lf 16712130775))) (node (node (lf 85772310036618) (lf 1144014369970962486) (lf 85772310036618) (lf 85772310036618)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 134703731703882) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3457347) (lf 999913477223727184) (lf 1597573)) (node (lf 125906229436549) (lf 1035951068658057312) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151012419) (lf 119858981978166) (lf 56630151012419) (lf 56630151012419)) (node (lf 6778806309) (lf 7453223270889304653832) (lf 6778806309) (lf 6778806309))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7453376415266868084784) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1117009263874179096) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 17114718439) (lf 7305658327697637818380) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 8412679153700431380508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 7453376399873705295892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 15301640199) (lf 86322065875085) (lf 86322065875085)) (node (lf 139650863194294) (lf 8412697176895033917484) (lf 139650863194294) (lf 139650863194294)) (node (lf 14832738461) (lf 1103490771766001706) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 909817291662245924) (lf 4630585349)) (node (lf 11879637157) (lf 954848888546885656) (lf 11879637157) (lf 11879637157)) (node (lf 13356277897) (lf 8043699250522946633782) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 8191210127429340741640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 98965106622475) (lf 936859785516154954) (lf 385041)) (node (lf 12819226795) (lf 1035953265466703896) (lf 12819226795) (lf 12819226795)) (node (lf 1513262256791076940) (lf 139654620758136) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 811091) (lf 8191210129628363997196) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 12080021515) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 9150395803058917769260) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 9372063005305799114848) (lf 16577650887) (lf 16577650887)) (node (lf 140204310388927) (lf 999887088273571862) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615890572) (lf 963875879145439243) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 8486322028001467220020) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 1103503967247908926) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 7453367402570055188518) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 981883680853491736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 8412697182392592056374) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837190414745734) (lf 116557292929048) (lf 7674755370644922777670) (lf 927837190414745734)) (node (lf 106114751766673) (lf 98966515908636) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843409) (lf 9150611986836148224064) (lf 1843409) (lf 1843409)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 1035926879670681652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719541) (lf 119858310889516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 134700913033236) (lf 1843413) (lf 1843413)) (node (lf 2105537) (lf 7674638250666331865110) (lf 2105537) (lf 2105537))) (node (node (lf 2617548835) (lf 963886877550231636) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8486367063997741006900) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 936839992696242214) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3162431) (lf 891820489096872004) (lf 548871)) (node (lf 12148056227) (lf 1117010364661170262) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 8265123228703135580212) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 7305604282303086018568) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3244399) (lf 7453376411968333201450) (lf 1138699)) (node (lf 97318390292621) (lf 1026926274868150296) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 125358016593996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493358686254) (lf 693631315408535564) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1543675923) (lf 10469212171) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8412580074508629049372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 8412697198885266473044) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 7305658332095684329492) (lf 17114783927) (lf 17114783927))) (node (node (lf 119857170497674) (lf 13690830855) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823350956087) (lf 7896161321232462676012) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253801626) (lf 1103473179177041956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 8191264178321450680342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3342661) (lf 7453232293481722200100) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1117018060974129252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 7305658325498614562824) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 3473785) (lf 882809992917844030) (lf 112711552868493)) (node (lf 7449485359) (lf 1026938369496236056) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 123159932829786) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 7010528436916257636364) (lf 17114718383) (lf 17114718383))) (node (node (lf 46730922074131) (lf 810742494416699403) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307680295) (lf 8412724189696705167388) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 9372062999808240975958) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007261) (lf 7010456384819777716246) (lf 2007261) (lf 2007261))) (node (node (lf 88521223348365) (lf 15435874315) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 1103490772168654896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 8191102050933888303130) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 828759099599880230) (lf 2483200005)) (node (lf 11879637129) (lf 810742494416699416) (lf 11879637129) (lf 11879637129)) (node (lf 1712325) (lf 9371864823832450269238) (lf 1712325) (lf 1712325)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 85770966892568) (lf 122058139566174) (lf 647199)) (node (lf 16040583343) (lf 6641602571436743295004) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076880) (lf 8486421113790339317824) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023669) (lf 7674737324360576057356) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 954862086109429812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 9372063008604333998182) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 7453223278585886048278) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112407) (lf 1026926277485690944) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545776) (lf 116560312827956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862875) (lf 1103503967650562116) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 855774099891798052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3342687) (lf 7674755353052736733222) (lf 188423)) (node (lf 11745468587) (lf 918834384642424856) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 9371972910223507357750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 197920146923620) (lf 8191020978444014092300) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 5435957261) (lf 119852807421963) (lf 999907975907491910) (lf 5435957261)) (node (lf 1581233) (lf 9150395794262824747036) (lf 1581233) (lf 1581233)) (node (lf 1728595) (lf 8412670172889455689804) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 720660612706942996) (lf 8523817079) (lf 8523817079))) (node (node (lf 963870385950048390) (lf 12214919222) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 136350985551916) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354475983060) (lf 134702523662358) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195139) (lf 936849887629803542) (lf 3195139) (lf 3195139))) (node (node (lf 6644097059) (lf 981901276328181844) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 8043699249423435006004) (lf 14161600707) (lf 14161600707)) (node (lf 23623114832) (lf 720657313366704136) (lf 23623114832) (lf 23623114832)) (node (lf 3260715) (lf 909820593955225642) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 909835987118014534) (lf 286739)) (node (lf 12148121765) (lf 1026940570868416602) (lf 12148121765) (lf 12148121765)) (node (lf 13758931077) (lf 8412724202890844700724) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 747685508200841224) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 3342703) (lf 8191264189316566958122) (lf 614411)) (node (lf 103915728511117) (lf 981896874993221656) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 119860995244116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958119) (lf 101165808320524) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 954848892238331932) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 8486421093999130017820) (lf 103915996995733) (lf 103915996995733)) (node (lf 1531270608053633044) (lf 9371972926716181774420) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372063017957162926262) (lf 7453277320681902964756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 156132597514260) (lf 14362402902) (lf 156132597514260) (lf 156132597514260)) (node (lf 11732696719620923834398) (lf 9150539918246993887276) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832853205) (lf 134701181108260) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 999881587628425238) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3260743) (lf 909828290805055524) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036163) (lf 7896071254737473241142) (lf 14430036163) (lf 14430036163)) (node (lf 134155788370084) (lf 8191120055436793167880) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112711552966797) (lf 3219847) (lf 999903583229689918) (lf 112711552966797)) (node (lf 4228243495) (lf 1008926169741606936) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 125359358771296) (lf 16040730831) (lf 16040730831)) (node (lf 17248690353) (lf 8781415867995595816972) (lf 17248690353) (lf 17248690353))) (node (node (lf 46730922074117) (lf 11543863340) (lf 46730922074117) (lf 46730922074117)) (node (lf 65425170161687) (lf 6715425585324827770924) (lf 65425170161687) (lf 65425170161687)) (node (lf 12618104422856248672278) (lf 9150612001129799385178) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 738678309885607958) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682637) (lf 16643981323) (lf 121506840682637) (lf 121506840682637)) (node (lf 21475369008) (lf 9371981911925203976236) (lf 21475369008) (lf 21475369008)) (node (lf 53332690001951) (lf 134703463465030) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 8781415875692177211418) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 891813892429758502) (lf 10000343173)) (node (lf 12416491657) (lf 954857684640038936) (lf 12416491657) (lf 12416491657)) (node (lf 114362498449544) (lf 8412670160794827784246) (lf 114362498449544) (lf 114362498449544)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 98965106622488) (lf 7453376422963449479230) (lf 1187975)) (node (lf 11215908654132681342992) (lf 7527046286976412385308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 8412670166292385923136) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 7674755338759085572108) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248516) (lf 963869282075574283) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1103490769484300296) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067257) (lf 7453232285785140805654) (lf 17249067257) (lf 17249067257))) (node (node (lf 123708011454621) (lf 1144019867529101376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 125356405981236) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 134703462809670) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178789) (lf 999889287967916068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3490145) (lf 8191291208715307974694) (lf 1237127)) (node (lf 1417261) (lf 13690830872) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 7010438364923710062604) (lf 15235375275) (lf 15235375275))) (node (node (lf 9731940489) (lf 125351036649483) (lf 8781587038866296668234) (lf 9731940489)) (node (lf 3691421747) (lf 7822239228152575868956) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8412697194487219961932) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 765699907515662356) (lf 8523800679) (lf 8523800679))) (node (node (lf 153933305790472) (lf 954863185621057590) (lf 153933305790472) (lf 153933305790472)) (node (lf 16711622837) (lf 7896071249239915102252) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 134701181567012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3285391) (lf 7453340372176197894166) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 1035944471588290644) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 9371864822732938641460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 720658412878348296) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 96767761514544) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 936859783905542218) (lf 1106053)) (node (lf 15369412773) (lf 1117012563684425818) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 909815094786473992) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3424627) (lf 909828291610361904) (lf 1663115)) (node (lf 792728653582860428) (lf 1144026463994478616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 136353669906516) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 936836692819181580) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 981870490002604060) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 8412670146501176623132) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 8486484176279750525014) (lf 14832804037) (lf 14832804037)) (node (lf 25233924214) (lf 936849887495585812) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397525) (lf 14630469643) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117047) (lf 8412679162496524402732) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 1103492970520854566) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 891800697484918810) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3195211) (lf 7453376408669798318116) (lf 1089541)) (node (lf 15503581351) (lf 1144050654123114616) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 8486367065097252634678) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 909828288926007304) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 909835988728627270) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1026943867054456856) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 136354743648356) (lf 14966972615) (lf 14966972615)) (node (lf 140753461969072) (lf 909828289194442764) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 7822230229749414133804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134423) (lf 8486529217773582450784) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884563509310) (lf 855771900197453846) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8117288054694580748428) (lf 17046683659) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 7896026217641687826484) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 134706147819630) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522841) (lf 8191210137324945391642) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 101166210678822) (lf 11074117765)) (node (lf 96768164659336) (lf 1116987273641295896) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500754599946) (lf 8412679167994082541622) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846502) (lf 6272559594774731063308) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 1105944) (lf 8191264200311683235902) (lf 1695883)) (node (lf 1450159) (lf 8264916049926136627228) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 8265123235300205346880) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 8781650055176219508748) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1026919680147488820) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711868629) (lf 1103463281961631756) (lf 16711868629) (lf 16711868629)) (node (lf 2105593) (lf 7453250300183650320406) (lf 2105593) (lf 2105593))) (node (node (lf 123158188531868) (lf 1117004867103031372) (lf 123158188531868) (lf 123158188531868)) (node (lf 5570617411) (lf 7527136372163099492404) (lf 5570617411) (lf 5570617411)) (node (lf 1144037465621479638) (lf 1103512764549021776) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211559) (lf 855775199403425830) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3457383) (lf 7453277332776530870314) (lf 13745036271621)) (node (lf 24741897609229) (lf 15033171992) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 125357211287616) (lf 5436448781) (lf 5436448781)) (node (lf 15168258218) (lf 8781325796003048243212) (lf 15168258218) (lf 15168258218))) (node (node (lf 10805715081) (lf 136348502523928) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 882793497827508244) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 1026920779659116598) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 8486367059599694495788) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 16443179168) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 1144030862041055243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 8412670159695316156468) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101304993) (lf 7010438362724686807048) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 111063023747146) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 891817190561988670) (lf 286725)) (node (lf 10773348923200854310916) (lf 1026938371845161046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931139) (lf 8412679166894570913844) (lf 13758931139) (lf 13758931139)) (node (lf 141302345375905) (lf 6272586614173472079880) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1188963496839159814) (lf 3342697) (lf 7453340383171314171946) (lf 1188963496839159814)) (node (lf 3020201997) (lf 918839882200645656) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 117661435084876) (lf 121509793849485) (lf 121509793849485)) (node (lf 200117827764268) (lf 7305604284502109274124) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 14027202705) (lf 810733704162213916) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 136349911810076) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 87970863185940) (lf 16712130743) (lf 16712130743))) (node (node (lf 981870491076804746) (lf 12886007872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864795044384964764) (lf 8412634126500250615852) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 120410684874907) (lf 134704134357072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 891795196571336726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3178821) (lf 122056528953438) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1117015862219309152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 123157516910646) (lf 56630687883331) (lf 56630687883331)) (node (lf 55531981545509) (lf 8191093033839028895752) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7674755358550294872112) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1144030862041055256) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 7453232280287582666764) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 1144000076319801372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9150548916650155622428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 9150611998930776129622) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105589) (lf 7674755343157132083220) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230805) (lf 15301640203) (lf 121506572230805) (lf 121506572230805)) (node (lf 139650863194286) (lf 9150566939844758159404) (lf 139650863194286) (lf 139650863194286)) (node (lf 1826911) (lf 1103492970789290026) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 8781559996377811468324) (lf 1409392645)) (node (lf 12416508069) (lf 981870486713761816) (lf 12416508069) (lf 12416508069)) (node (lf 1712327) (lf 8265060179407863906358) (lf 1712327) (lf 1712327)) (node (lf 61029808136231) (lf 7305793433487435923464) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 100064618266635) (lf 999910180299456586) (lf 647185)) (node (lf 16040452267) (lf 1117018059967332376) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 7896125303430559924288) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 855760901994168332) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 12080734260) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 9371756731943835041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 9150621013826612281444) (lf 14430036119) (lf 14430036119)) (node (lf 140204310257855) (lf 87970997403670) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 981890277923356683) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 9371765743541136310324) (lf 141300197695649) (lf 141300197695649)) (node (lf 105785658223678075989245982) (lf 134702925938750) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 8191264180520473935898) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7231862348606289805445) (lf 3244383) (lf 7453376409769309945894) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1026919677798285336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 8412724203990356328502) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 7305577262904345001996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 116557561364504) (lf 8191264204709729747014) (lf 1187857)) (node (lf 12953460909) (lf 7527082315773431414812) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 9371972915721065496640) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 7305586274501646270484) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 1116991672695062580) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 123156845821996) (lf 12416639157) (lf 12416639157)) (node (lf 16711950549) (lf 1103478675661520916) (lf 16711950549) (lf 16711950549)) (node (lf 17248821441) (lf 855785094336987158) (lf 17248821441) (lf 17248821441))) (node (node (lf 2885984291) (lf 963886874261880843) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 9371810779537410097204) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818512) (lf 5682227753418909384712) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 999890387479543846) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3211583) (lf 909834887606386756) (lf 155659)) (node (lf 15369281699) (lf 1144031962157006934) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 8412697181293080428596) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3260783) (lf 7674737340853250474026) (lf 106507)) (node (lf 103915460059301) (lf 1035933474257109016) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769924) (lf 126457528238156) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648386740299874350) (lf 8781343810401557757964) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812111379) (lf 10470121500) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 7822338307344378200092) (lf 169328347742228) (lf 169328347742228)) (node (lf 46734814781461) (lf 8486484175180238897236) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7453232284685629177876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 13690830859) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 8043735273822407524396) (lf 69823350956079) (lf 69823350956079)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 909809595080851478) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7453250307880231714852) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1117018061242564708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 139650191573046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134550210374361710628) (lf 7453232278088559411208) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 95118293049477) (lf 3506553) (lf 891817192172601406) (lf 95118293049477)) (node (lf 3154468903) (lf 1035945568885194776) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 125358956118106) (lf 14027448523) (lf 14027448523)) (node (lf 17248936145) (lf 7305676342096147333132) (lf 17248936145) (lf 17248936145))) (node (node (lf 29139004497941) (lf 819749699241558060) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 9150593952646429409308) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 8412724223781565628506) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 7453178242589612261398) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638229) (lf 15436177510) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028272) (lf 9371954890327439704108) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034719) (lf 1103492971191943216) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 7305676349792728727578) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7453277330577507614758) (lf 4630683653)) (node (lf 12416508041) (lf 11543085080) (lf 12416508041) (lf 12416508041)) (node (lf 14027366537) (lf 7896161326730020814902) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 85763786211339) (lf 7305793463174249873470) (lf 647215)) (node (lf 1450033) (lf 6715389547731715719196) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060496) (lf 9371864829330008408128) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2007267) (lf 8191246158425383026700) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 954862082686615563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 134700912934920) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061708849987774) (lf 7674584207470803320854) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596055) (lf 1035933476472012864) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545760) (lf 117659824472116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862871) (lf 1103492972668338246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440925) (lf 891802896910827556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3375457) (lf 8191264187117543702566) (lf 319495)) (node (lf 11611234467) (lf 981884780365135896) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 9371981917422762115126) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 666609717644263436) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 119856096296984) (lf 8781650087062056714310) (lf 3288473609)) (node (lf 1450129) (lf 100066027552796) (lf 1450129) (lf 1450129)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 7453178241490100633620) (lf 8121147495) (lf 8121147495))) (node (node (lf 117659959222406) (lf 12214255627) (lf 117659959222406) (lf 117659959222406)) (node (lf 16711622839) (lf 139649520484396) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1103496267982045206) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 999900282413105174) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 1008922873824018516) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8265060178308352278580) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 7453151213295266594824) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 855780696961564720) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 936857584882286662) (lf 548883)) (node (lf 11611185285) (lf 1026940571136852058) (lf 11611185285) (lf 11611185285)) (node (lf 15369674949) (lf 9371954894725486215220) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 101165808287752) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 3482023) (lf 909820590197129258) (lf 1155211)) (node (lf 103915460010125) (lf 1026932871938015256) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 123159530176596) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089199) (lf 855771899526365196) (lf 2089199) (lf 2089199))) (node (node (lf 10403094675) (lf 963856091224653852) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9371864809538799108124) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 9150621005030519259220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 156132597514252) (lf 14362001419) (lf 156132597514252) (lf 156132597514252)) (node (lf 96114251527134608588390430) (lf 9371900847131911159852) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 1103512761596231716) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 1071939182069088278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7305766427282834440228) (lf 1597587)) (node (lf 12282290339) (lf 1144040758250029158) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 8043645207327418089526) (lf 15503777987) (lf 15503777987)) (node (lf 134155788124324) (lf 7453277314084833198088) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 104465953521726) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1026940568519524376) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 126458870415456) (lf 13893198023) (lf 13893198023)) (node (lf 17181819088) (lf 7453277316283856453644) (lf 17181819088) (lf 17181819088))) (node (node (lf 46732801155093) (lf 918828891312324652) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 9371972930014716657754) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826438225983) (lf 747685509140365334) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386137229) (lf 16644137080) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 9372062976718496792620) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701903) (lf 134703731900490) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408153) (lf 7453277323980437848090) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 909828290939273254) (lf 11074084997)) (node (lf 12416589961) (lf 963864884028997656) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 720657313635139596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 98965375057944) (lf 7674737351848366751806) (lf 1433745)) (node (lf 1369129474381430800) (lf 7822194192156302082076) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206735) (lf 8486457142587358347328) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 8191264172823892541452) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 981883683873701940) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8412535047308448284716) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1103492968507588616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105599) (lf 7674593214670058078230) (lf 2105599) (lf 2105599))) (node (node (lf 123708011454609) (lf 954875276826345483) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 126455917625396) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1103512763877933126) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 90170691747876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3514795) (lf 936839988938145830) (lf 1368199)) (node (lf 26941055131685) (lf 14227767320) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 117660629778496) (lf 5167996941) (lf 5167996941)) (node (lf 15973761226) (lf 7305586270103599759372) (lf 15973761226) (lf 15973761226))) (node (node (lf 10805715085) (lf 125353654517784) (lf 999913473465630800) (lf 10805715085)) (node (lf 3557187619) (lf 8043600157037493141532) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 9150566957436944203852) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 792721505279934484) (lf 8523800663) (lf 8523800663))) (node (node (lf 153933305774088) (lf 963870384875814966) (lf 153933305774088) (lf 153933305774088)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 134701315784742) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 7674701301061115166742) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 7896161325630509187124) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 6124994647185017716744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 104465953980478) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 999910178688843850) (lf 1138821)) (node (lf 15369281669) (lf 1144034161180262490) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 112162400469046) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 936836692550746120) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3473779) (lf 101166881767472) (lf 1155085)) (node (lf 846773498580123788) (lf 981901273039798296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 139652204838996) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 999887087602483212) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1008892087766876188) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 9150539909450900865052) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 9150566962934502342742) (lf 14832803989) (lf 14832803989)) (node (lf 25233924200) (lf 999900282278887444) (lf 25233924200) (lf 25233924200))) (node (node (lf 88521223397517) (lf 14630871130) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117039) (lf 9150548925446248644652) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304989) (lf 1103496269055787046) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 909815095994433562) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3244363) (lf 7674737337554715590692) (lf 872488965)) (node (lf 15503646887) (lf 774704900767711256) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 9371810780636921724982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616103) (lf 936849886690279432) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 936857586492899398) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 1035951066443415576) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 139653278580836) (lf 16040714439) (lf 16040714439)) (node (lf 17181573296) (lf 101164465848332) (lf 17181573296) (lf 17181573296))) (node (node (lf 99516339626131) (lf 1144008872681259052) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 7896017206044386557996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038151) (lf 9150612004428334268512) (lf 14967038151) (lf 14967038151)) (node (lf 141304358887647) (lf 891800697216483350) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414157133615939732) (lf 17046790270) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744801) (lf 8043600170231632674868) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825364451407) (lf 1103489673596534846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7453367395972985421850) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 1071957877524906022) (lf 13221601413)) (node (lf 101166211170440) (lf 1144008871808172056) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416455883) (lf 8486466144289054965814) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 6493920523659648335884) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 1138712) (lf 909831585313407038) (lf 1433735)) (node (lf 12953460911) (lf 8412490002516081475612) (lf 12953460911) (lf 12953460911)) (node (lf 1712333) (lf 8412697187890150195264) (lf 1712333) (lf 1712333)) (node (lf 1728691) (lf 720658413683654676) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1026919677798285323) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843415) (lf 134700912967692) (lf 1843415) (lf 1843415)) (node (lf 17249018081) (lf 7674611229068567592982) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008911880453062800) (lf 1144026463994478599) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6644359235) (lf 8043645206227906461748) (lf 6644359235) (lf 6644359235)) (node (lf 1144037465621479630) (lf 134705073422430) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 882796797167697958) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 891813892698193962) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 15301640216) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 126456722931776) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857051963562) (lf 6125012663782550487052) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456905) (lf 139647037456408) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 116558702215196) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 9150621000632472748108) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 891800697082265620) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033204142090) (lf 1026920777309929483) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953559197) (lf 9150449846254446313516) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350171) (lf 134702926397502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 9150539922645040398388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890896033) (lf 7231799291609604079624) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 114361558630480) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e14041800723694a7617480e4a537040c0ed5297878a0762419c46f09911e86068879d0f4222cc451878510664a5c215529980ee0af407252938392024494952978012020a94ac331237d4a4e088929186624762947c32b07554a3601f80a8a51703bc2518772a513126c03583db08594a1e035842ca50b03bc25486410ee5138e27180e48f4f1e9c068528381a24a063ce88b30f0a020a93fd21b10951dce0358772a4fb1e74068527b84ea0b4a8dad1b5045d49c693880d0913722dc44d86caa26b018489a527580d649d293cd21b0fe949de0358086a4eb010c03f527380d647428f1c06b008a02028dfc06b23c621ac3f1822d002a001c8df51e380d61e343d991e2a3af475c11952718f46204e4488812a4df04440e38093066205ec92991db0f8549b643587eea4d70454934c0750a8605aa930c1c901224982933c8a3105549960f8829ea4c704549124839902e20e2930c39302f6497e40a925d90d61f1a900d20101a1496e3cf80d08eeb03443ba817aa4b30b0435b5257a4860ed292ad21b0f29494e0888160a4a316a46a0524f857e0e9a132c09304c9493644887eca497213c40b879aa4930294923c7ef10d61e62922c09701f20a4c9055243915220723bdc77b109d490627891a68eff1dfc42b523fa2aa17a291ec6ed0e35218e45b8862a477476c3f548a9915622a291cc7a501a1217e42f88771181214e45b8852a46f467c18452358dee16cc39e52338ed61f6a918c2ed079948be184922d9006208c458871ca2b303dc8d648b9917622e48ac4b9f974e16f45cf522b896a0392914c4c10bbd489e07a91fca44b01d41a58168a4470eec899476f81a21dbc3f4522191661f9a90fc1e90c8e08d290ec8a30fbd486e4518788a41f01bc90751d980da03448ec81648ed71dac3f882d6a4332234346521784f6099a8efd19f0e351e4e8ef8792a42b09dc909c26724231fa48efd1df05a5483e020807ea41b22d43c9520b80ba02da904c2ad23c947c6049806f03d247c413392078fba481645a87e8a3af475c3ef520380de47c2900c79d11661e428ffc0eb05020b4a8fec09700a602da8e9c05300aa070a3bdc0d10ef61e9a3bbc7db0fc61dac3bb8785106e474a8fdc7a101a11dce068879d0f421dac3b987851066474e8e98082a3f3034421687a123ef228c41951f58fc621ac41b51f38fee0b4a8f8c1e9045d47be0d681d8a3db0f6c2978432a3d704148f4c60303c1479e2fa85dea3cb03443ce876b0fe20b4a8f1c07f000a05828f0c79323bf22d43f951dd813a12bc07251d5a3aa03428edc8a30f5d47663d791d791461e828eac7a3227205823fbc7770fed474e004842ca35b025c0d691ac8f5722cc3d551d180fe46be06891af0f09473e44887c4a39b0cac1d251bba3761f6a8e5c1c702c1472645987daa38f22d43e0482f916620ba8e2c0d10eeb1f043b7c8b50f3d00360be87c10f8a1dbc3ba879f108203440068458a3870ef41d34189813206228e0c11502d11ec63d888910fc146fe0b0807f237b1eac8ddc8b30f091ea645a87a8a3730bb41e951b78eee1f8a8dac7e301a21ddc3d2418d813206328d9c1e90459063608e818ca3630b4406887f1235f22cc3ce51ad80b602da8d5d1090e3146a604c818ca21b1bb4886480b8eae1a743a647818f02202a8d3c513234b215c38e877f8efe22ba8d1c6ed22b21e0e3c188b8a3430bb48cdc7650d7d4566376873c8efb1c648ac88a90efa20748cd519f914e1ff645b87fca33b229c38e51918dd246423c1c783114a1c728cdc4c30d7a466616783aea32f1dac42384c8a32b13bc289519387061cca8c8c2f90645463e1d380e30bc14636094830aa3171b8c3ae8724a31345d42f451878d920c2a8c2c6ed0e39460e0f9803aa30317a4277887322ff2154289517d8bd245ee43a877f103e0ec28bcc6f90e7945de40c8805917620128bac853116e21c23ffc7ff07621df440e5173917222ec3fd517185ea0c2a8b7c5970e6545b60af833c913b2274365516b89c61af28b4c7cf10ab22ac42a486190c222ec3e551678e021d323ddc77f0f75459645d886090131df4404833ca2c7214442dc8bb10b5458645587fe85bf0bc416f80e4a2bf1bfc0af8534a2bb0b14139515b8b2e119c24751598e32455e2f39155915222ac43946338dca18ca8a9c7550e49454637c838d0675453e2778510851f07c41478272a29312f48a4514d8aa2152c093514b8b3a076a000c49d000144861f59120a29314fc2ed5147822a05328a2c2d322871f6c45987f0a28322cc406513f86fa1cca89ec0d903b544ee41a913991221ec20fac0dd01c200ea0f9c1f303ea1b8289bc7010e0a177289ac31d029944ce07e81d8a2631adc35f82c1225f130407251238966176a000c009000210ac89184c8a25b03f40ed512b863a0552894c115029d449e2ce8496a24b131c891c82f1166211a890c09d096e11b22ffc6070bfe1cca2f7c1d903b61d9c2f78732a23b02741f2911ca23f17dc25985dea23b11fc257846c84270894109803aa237169488cc3850e65445e368837f222b1694399511383ee09ca43dc8b710f544462ce8732a21f195c87f44e789ce0392886c71b22171cec884c8a5220f22ec45c51058de21c720c3c125030d440e379871ca20313fc280803aa1ff07dc1618242a1fb16a487dc4f50ae5) (ReplayFast.packedGroup 6 0xcc47f6908101a203cc229909281a30444048806f22921f8c3ed886b11661e943d987c70fe203440b284990a4a448c0c7817d0ade16ec7be9094a29301bc12a92bb205d3e3e1558f8f1e5e0cc40f4809300de46cc3ef88a30fd6099c13b8fa504aa3ee27c7c1e9012601bc155826b0fd61fa43f788a3116a21ac3ef87f30f8e452407992b903d201bc1558f8b1f1e112411786411f0145260e4806f055646cc1988f411022448e07a927b23f91f9e0e4806f0662494a043cfab010e03cc229906c8f5f17dc89140879eaa04440e4904b01260aac043818f02f61f1444887ed04d6079c81682d584aa415a043c0f5055647f41e88275242101fe16a807f20c642847dd90871c863dd403782a9012207a407781c7010e05c48048f2301ee1eba043c0ef03d20aa4037808701221e1445987e7242d1ebe0d691ad0ed609d486e82670fd222d43cf87f325920b448a490da8637024492e407f85aa0c6c827904b1c5e3eac7aa80930392044403f818102f63f8c0c78093055603dc1e887af0ed641ba7bec5f50bb51ebe3f488b5101e1e7c92f43d18126025c135826903ce09d4905902c80ff03bc04982ab0f861f1445188910f121fb41358269000e09d47f1806b22b201fc7874397872e47640b285bf0f664b941cc43978b7a16ec938839886370b5403782b506364b6c1988f2f1ec638047ae8091039203bc0f4826b0fd61fa43f788a3116a21ac3c487d90f3e203c3e380d109320e5c2b783d11f1a3d040e480f70f5e0eb40ec88118122063c0d6817b021e3ba23d7c2b5072a1cd48f343d181de034496484a91f163e042208f7d008a020a1cbc091030205fc0858005021e063c774805b029a0c1418e8f4d04ee081218dc2b500de0c6c7078fb71f623cbc077809303d207348d991bf1f3e1f7c0b888a31dde1fac8ac827504cd0c6e15a806f012220440e482b5012e41f47ae8e331b4e03bc7f691bf01ee42040b88f13035a016c05c876b07a20e5c0ee85fd0c061814399848f063614840aa476b8bea076a2d5c6d50cf90b56909876b0b561ebc827904b1c5e3eac75382ab012603bc0e4803f04f209a43f487ef116a21ac3cf87f3101e1e64052818f1fc6497c83782d5075a205216ac2ab05a9497e077806b0556034496485bf20da0e548a4c3ad18d3180c0ee47af86624b9c79745aba426497c909876b012207242d5904f209638bc7aa8ea7055601ac0778111007e09e413487eb0fd21fbc45188b510d61ebc407879902ca0e4c1cc80a50b7a0eb40c78fe320de20562fa81dc8b570724048806f056a16ac71b907d1ec63adc0f4811101d200fc13587eb0fd2228c45a87710f5e1f7c3cf801b02ca08d406883d5084a149431c8499214a10fe03c843e8b570ad403780910b5620460f485ef84d61fac45187df236516ae15a81c9012215bc7ae8e331d6203bc7f691bf210205c478983970b5617d497f81e12292176c082908d0a4a424c24e92928b5700fc84a92ef01de072415a8fed00de02442d5860321264a04964439782220ad403781c9012215bc1d683c1102a42542fa92ff0bde176c39a8525072e05948ed8810902b044415a806f03920244634839710222054451886b0f5e1e940b285bb01a131a615a85bf0b7a4a4a2d5c2b525c64a4c2df85ab18d14b8e2de85a918d1484e83190a11f76421c7218ec305520244909476ba5d61dac92fcfab1f6e3a247d8806f056a023c978476ba5d64b8c04881c925d2072404882b50ed641f47b181e9022249760c0880da49a09aa3b5c2b50392024492e83ad24be03bc96e92f3237e3fb40b883c11e264bec97f85ef0e6a0e5c3b5880c8bdf17d42f792f4a5ff01bc24c84bd0982475c8468647213117be2fa8da7056a06c42f7913d020a178484985250a7e4a4c24e908ca5fb0ad42ef85dd0932149494952fb9e2630942c8858d0a16140c27e85fd036205441b9856ca4bf07240488e010726044492f8180a4bb0f4403781c901224bcc088925d1c663ac47f680ef007e17d40ee818f02fa4be63e192f791461e2404152f58bbe1784281858ea4bb0ad403781c901224972979c2b500de02447ae8e7925e346cc13c920704d14bbe34b92ed8eae1d42975d2eb1f560cc479752eb8122072497392e9a09e412c7aa8ea70556044413c818104d2493692687c4a5cf024415a83311ec638047ae8e79242703bc0f4827924254b8e7dc90b125b64b8c82b52e590d6205296ec2b500de07241c992dd23654b8e15a806f039202448408f6b022249768d9818124ba1f8a970c7290e620f3296fc2b5039246cc1cc92dd8fbe228c40843d18cfa1b6c2c88c2487970f4439583caa5b7415c96cc3311ed54b5e17683a4a5ab16cc5cc4845902e2112969c4df091d1efe45987bea5a300dc210476f8ede09aa967c27723c94b36037822ea59712cc35e52c981e6127c06852c78c06076a962c25505351e8e3d180d0a4df01bc93752c3820e12c407252c1820e4afe25980e4a57b48040544aef95de0e3457d52bb83ca08b2951c07925454ae619891b2a56f024c8ec52b585de4a6203fc17100fd465e41787848f3b03448cb879ca5670b7407252b1a38e20c2957c18f03b14ab613a82d0a5570f6c22e51d7a3ae0342954c2af23654a9e418883d916a20f2952c09b05760392951c54702d54a8607c80e4a53f01ac068879d1166)) (q (ReplayFast.packedGroup 6 0x586036816088b3025422c40a7811e029a135c09304d5117604a845c84d3024c1344883915622723dcc8ab0f711f3645b87cc8ee3228c3b8487d9146220a3ecc8a30fb121de459927c8ed322cc3b4483b9166222a411c8b31075208641188209007208c40147d390461f4a3dec8230f7921d643b887490af21dc42b47d190ee1f421f0c89707c1205e44b887c8ef322ec3bc4687902e1a1a444c8171129221e40b888690db205c436484f902e213a416c817105921ae4358892910b21ac4424869912221a23b6c8b50ed920a645a88288faf22d43eb46cb91421b2a412c89f0d951de644c86ca8d0f222434343e1904a0f8200dc77900351dc63b8801a8edb1db400d47698ed2006a7dbc1c905620e4a3f7c06f25511fa6088806d23951f7e04d915c8f131b8c8a9428f81360a3a236c09d08d902fe04b80be8177025c05d46358dca18d2192c6e906490c9e37483268e4b01dc887424380ee090a139c09b04e518de04d911282df01d40b740b9812e02e205bc097016d02f604b80bc82db01d40b6416b80ea05aa2ddc6e50c6d148e373852286471ba419143298dd20ca2190c6e906410a663718724830f02640c34185813206120c5c0990315099e03b90fe845f014c0dec1ad0fd105a6166922a80ff01fc0b4906323823c8c7dd81bd1c86428403a816f045e072c2a190dc845f01040778091055201bc2a3854321aa47f486e41bd8122421c2dd90a082d301fc0de822f02d23edc827907d1d6e02440e482b503d209ac3f7886b0f8e0a620b4d20b23820aac04981691dde3eac7078e89008207a40778279235a099a0b4d1c1055601d40e4921502d20aac04981e904d61fac451878900de042c406921701de1f7c734803f0105485e6f781911bd148560498ea71e1e09e4087819104d249340bd51c180ea4702117c07f045e3edc827907d056a07a47f9921380ea05a4010810b0f8108be0de807f045e482e7d8920b1c65483e30f803aa417412c03a8169022a3c4c020816f00de072404882ab01de151c2a1908d212a47f62549282a3cf1e2445187f505ad08be0de807f045e3f8c03a91e723823c028f3c2ab012607a413587eb11461e240378e1d01de1f7e0208082845f01fc3ef822ea36703bc90747df83d20aac03a81690042042c3e08fb91ae61fa40d981b501ee1f7c0f085ff0ec61afa8d6c06f25ee1faa3f4c0f7012e02dc0ec829706fa0a6a3e0c0f7012e20340c780b9016e076c0ec87670b3a0df439986cf0cf908be0de807f1c5e3eac0e480f700ea05a408581151e1e08bc02080ef00d6024c1d681d9031e4be40bd422f821600840e480ef1b3a03dc04982ab045e079c8168297031e05ec3e088b50fe60b5a14bc0f7012e02e405b81db03b20a5c3b39110845f042c01080930556025c135880d0fd2063c45a80b70fe64ab20dec07f037a3edc827907d0122072415a81e904d61fbc43587c7045e3adc14cc2990f8b01d40b442998122042c08a817b03223c52117d07d056a07a47f980750fc605a40c7810b101906f603f87c505323ec41178fec837706f439881baa28b127c254909308924232891c4530d7d08be0e48091055601d40b78169021604548918eb121023c4c02380eb01fa0954817909703ca0a0411783ad0f3d448e3f181b5036601d40b7908101fa369c3cf87df878e1cca117c06f05a246c43fa88a30ee21f643ef801b040e08bc212862b211a1114845479f8abe078214cc2990f3d3e3e0858115101a20ae74d81911e011e66049826b0fde21ac3cc880d000a02923cfc1e901260aac1358ffd03d21e7c13b82551fa11e7e3f488b50fe61fac45187df00de0aac117879f01e6407481084490c8240523cfc2ab05a50a660f48093055601d407e8169021604543cf82991d123bbc0758279008e099c3f487ef116a21ac3f9879905a202941d692ae853307a404982ab101a09ac0c787e9226622d43f982991d7a064478d4299875a09541e08371053220ac7bec27904ee3a82415c2d1149e2cdc075812f1cd11e7e03a8169021605bc0f482ab0fc6063c406879f03a23f1c2a88fc11f7209547d28fc904ee19048f8479f85563ee40f4809300de09547d28fc904ee47c413386410fd23f0445a855108921e7c7e392c91f89203604981c9101a05ea3f1c0fd226644b48fe876706fa4b141e647c58556412c7d581c91fc6024c03a8169006a00bc010810b023e045478787c51d4e03ac13c80470322492413447c581fa36740689133225a47f405c876706fa4442068c0fd012636740c781b302f61f0c3e288a3112220ac3f6826b04d2006400381e704ea40b405d825508de0c8c113862308261004832407f80fe034483190a1210e3eec04885ba8bdf40e412a90b08b770aa485882550b7640e486f80f304ee436c8f884490c8243522ddc1e90552095490a903881a303447db904f20fa3d8c04881c902220ad40f4833104d61fa43f788b510d6203c3e3839302f60eb40c791331fe5034615580d10b7617bc7ae8eb106621e943edd02f04aa42023d2c0eb00de07941409145045917be155809303d217bc73c826b0fd222d43f9827901d60b4a2f7c33103d2024c03782ab0bdd16ee155904b1f563d54753809303920444075827904d21fa43f788b510d61fcc3e3817b031e3f8c07e82d1075a0762068c2ab010e3e3c7d88f5d0392) (ReplayFast.packedGroup 6 0x3df613c80eb23593b2687a80f301d637a476a844f1d923af40f482a704aa3df4750826500a21fac3ec82070c563b6287ac1e9241648cc6f450458e920e9a3bdc04d054e1dec70e9045018e03cc80e844f0892403c810901507ae410e32091b524051dee026807f0ef603cc8218e4f1c7a03dc1dd91e8a1e70b343a5504381e603dc03f809700a6410c12a90f304ea02ec26f925ea1e701cc44890f30892432686486412179410e12d80f321ea09dc82150f5a44606cc07b83bb03c2014c03980f3012e224487984dd053602ea879d0f30c8218fc872921f21e9173e1a585cea4bf0954862525d83d2024c86290c91ed6071c22590bd0c82127487f525387ae10b2926c1e1036617fa821c4532085491e385874aa417482c12a9246a493139435f524783d23af4919c2792359487e1669211897e0392905c1e91efa46b28f9c4df0d7d41168228fd104aa3ff2822c1e9050b0a9c13b82848ef7013403f877b1c7a03dc1dd91bd04ea09dc712805d016e06cc0da9044a39b1d2497a50459aae03dc0f4806f054e024c0f085ff0e66393c3ac85f91ca2072c24f91fb243a47341164d938e920b341d4477ba3e601fc026805301ee09d405d9227036606d46c9806f01ee11bc15380931b6e1ccc1df81e10bca17fc2fc90c5218e133c0e5849f0ef51fa63f787b10fd1364e02980f704ea02ec2379227036609dc0f482a7077609546c9904503c217fc2f29043099e212c90e822d24060cac31f904723fb0b341d151f3809a46f60f491ad854e0a128aec3ad074501360268fe2a143486c93b507181f6122405d488ba3e61e323edc04903ce0b56052924704c9013603f804d05a91e46195834b1eaa05c43f442d59d4e03ac13c82a701261f6c816888b1e1e064402380a50f2a1e4490d922104ca002c16a8e2f010205c482b8f55069605bc2a1854720de419c0e584a910ed222e82b8ea70fb640b40758279054e0eec12a8e2f007e222a3edc0eb04f20a9c3ed416190420ec2026c16100fe013482b43e787d20f9c370404d865636741a581bd1eaa3c3c0268e2f01de05c40209065810246f43f4416182c2415a117c4a1099105861178e2f01de01fc6ce906502c206f47874161877603dc1c481d903c2063c0b08f550b9f05bc1d183a5059a1d6438585cf0e950586020810f038e05c404087850f0e1eac3d4816102c604ec17a86ff06120cec40287faa0cb03bc3f9c2a704ee1f6e0f38285a4220992117cd9d045e3c3c0269056810f1f643f5404d854e0954816907104ee079c02682650fd648143ec87f3040e0b4c31580f320ca113c836407f80fe021c142907d214207a4158912a8f4b06448eb4285850a46b214bc8750bcd0a1603f808722ba3ec414b8eb10f4a0cac3ed8e33050a42028f6d1af236522d68f6816a850b00fc07591f105520cac11681e5205e22d401f80eb01061e1c9068285014922d60c78191116a3c4a3edc7db01d60aa402481e5050208b43ee91c9241a1fc405282d1031e45161d691328f4b421c1ac8f5d065603ac15481c90f4a38cc8df81711e2600fc8fe81e5205e0a1401f80eb228a0eb4445c88b031e452e3c980a4911707742b2888aa28b00fc07582d101a21fd23d2c2a904aa1e9481748b5822a44d214bc08700fe0cac8a59145010e01fc8ae8fb11c660a5c7f644cb916a425a14bc2a9210e0724048806f0656482c0f2902f2102369c02e8297036603dc077921f24721e9c3fb884f23ca0b5c13a83ad0176078423785ff0bca132c849521fa42a0dac0f052158bea180c84a849f2125482e6d381bd1e26010407782a923fb08b48f8d1b70f1a020a0dec05b0379203e1359205101d44ae195912aa3db1c4c1ad5145810e01fc195914b228a46b6043807f065646b47f651d7821e20328d6c1e9055244aa8a2c08700fe0cac8a2914ba14241f48a4c2b122950d8690e822c86b30d6436c8360a28b014c07a808700de01fc19582a922ba3ec484380910392475c8d683ad210207848a485e50fca46dc8e4884f24721fc48a290950bee424c16984cf04ea11bc05d51d78552031c0799093089e11248459097211a0f5c32091cb846646d68fa842ca35b420415492332291457604382a900fe454e195914b83d244ae3f791138fba1f8e902826a810f418c825904f0562021c753827901d648441344087a0c6412c827807f0656021c7178fe31f56072488987e3035a3c3a3f1cfab03921f8c889c0f7056207641e883ad0fda204c1c947e380823eac08780ef0392063c0bd87c301a3486c0414087812e3eac83181c920960ac48278d9d00fe021c0298fe30fc608bc787810f0f82078c068834720ad0e5e0e88396801b0254006479985621e62887c08f257943fe03791b4a1bb01bc8eb48bb81e6132245bc095251522d615492848eef01c43bb480d85622032459c06f25bd22ae07884c69147025495548a1856a4a4a44fc071243d227625291ec913316948a5489780f24b0a44ac49d250d224e047928c91230abc8f8488b80c244aa041c06b010502160358084810301ac040417b812205ea116c06f045902a604780a882fb02440be418181220602217c071085d10b6038842c814b023c052445b812a116a215c071085510ce0388432886301c4218417f812205fa118c06f046108d60378234846701bc119416580da05920b1c06d02c5))) (q (q (ReplayFast.packedGroup 6 0x204c96f52c9a5c60abc0f4826b0fda204c89983c5239a3c6a8fac25725b61fba16cd1f505b23874134804d214e4b8c15781e9012601bc406926f04d6042c3f59205243a496c97482570fde480c19590c902da11242a892c8a5d3095c7b542d9a3ea09a415781e9009a0b647218de9101a09ac08787ed1bde204c0d692dfa39a076216cd1f504d20abc0f482d91d862034937826b021639e43f587c52447487441242d9a3ea09a4026825705b24b7c91142d9809a095c8fa826905b24b7e0d692c3a16207a495ec80d021e3c6a8fac04d04d20abc0f4809300de47d496190a725be390c95e8de8a5bf4b7c973c2571d794b7e853818f055e07a4049806f244e09d4132920525be496a971c25721614b7e039809709320392964c257218e127c86252c585c2489a961d1f5031e09a415781e9012601bc9118e431bd2072495ec09704d61fac90291db24b61f9c24c8e01255b01d4072522384d20abc0f4809300de013403992211d860724135920524b6126446f80e4a443489c1709132a3eb0134160867aa14f072480443d1a3b61f9a16cc04d03b20b641e28ebd244e38f2134c04d209601fc71783d11d4e09a485380e9007e02043c3920d04fe029235ac6b50e65450601f8080a14f063c7f18103213941ce15991fa84d301fc71783d11d4e03a48258fab20c6429c7d5904b00fe38bc1e88ea701d200fc02680811fc6040c0c88f0f031e418c0e482b101d201ac04887850f1e48848a08877109e09a405191cd23ea41b43599073095a41bc2fb81dea3eb133c2f281dea39b0eb41e28fb70656470496d514b8eb61d321e8c3d11fc544be2d08732a14f1e443c28081000a001c406479185621efc91090a9002a09aa1e8d057214e01fc717804d07a206b478780410f221e14042502d84a240b23c8cfab021e0f143d587bf2152418c15f8791074542a60e4817aa14f063c1e8c04d01f2412c03f83d120c642761de81d887a338bc922902d008603e415883d121171fac90d8084a0fb0e14150407f80fe415a827c2bf2581021e0f38265010e081a818c14f02aa04641904ff38c3219f27bec3d708553d8e34c80e480ff095c026c04d00fe427275bc07502d1209619587ee80ff013403f90808fb70aa431f868c87c30f844124285859a44ba13dc6130cf906f68fa843080ff013413d8fb8809b01fc0de804d209e0a147f944cb84fa1f6a142d07d1d6e0eec1428e3701d200fc85482af01061e148e492872406036c06f80d7211513169438f14850b0eec83e82af1d6e03f412a922303c240c40c7827d0fb603b430190a6827711ec053404d809a06f409d8fb11d1207a47be413b809a0aa403781bd00fe024413d8eb11fda03ac1428e33027613147ae834b02de150c2a39095211a072c26544c5877602440e381711e2647ac758803f0776424c26292829e2b1e1404144c589324854250849f03ba426484a81b1239904ee1428e33007e0eec07582a901021e1c3c6920d0f5222142628f5d0696498c3e28f13006a0084085819102760294182827505020de48178717044e425c311866c898b00fc04087850776024403781c720ca21dc19584c52126041490a81e0898b128424f90991b264252142c0eb05520954911902f031e0a04024914a809b3eac026904a837b01fc14284c5209e38dc0de8ff29b5f0c243fe881b075d1dee85087ea837b41f46d785cf037a3d8c78a817100820eec85480f7055e025c042878523924a1c90180df21151316142807f098a412c6d38e330ef63c4c0de8feca3db21dc8d9c78524ed1dee7f691ed212603ec0208fb1021e03bc04882a900de025c1dd85cf1eba071c0b8906523660cac3c287ab0f7e21dc0b18525255a426425690950bee1ebc3bd81dea55b126416680e5075201e43a4908d095242528f6cfed01de3ec404882a900de025c07b92ad0b9e3d740e3817123d9173e1dd80f70b9e0782956d2ad093a01e484652b981f606e424580b8898b131407b92b8a57712743d052b984f63e7a957c009085542ae39586be898b13140f482a7050a01fc13d8d731c1e3e7c1dd81e1037a3bbc2e78f2f02e246cc3c2922104d50a162298284898b01347d5428580fe0a1482790a71fe603d402990a920fa0abc0398097077607842f2908b1122480c13a87e50176213c23790ab09894aae2978164a157126425080e5059a42aa845c63f0c8242ac90f90a4850b01fc142904b212603cc02980f504aa425c817908b04ea02dc05d846f25563fb2956c499094203941669098a557063c0798fb1077607848ac85e50b9e3c4c2678f5d021e21240e391c702f5422e0f282a905a61fd43ec921d259a19048468445211601443158206850b09ec7d58fc503d203cc12a82851f494aa63a08732a1e743cc1d152938ac60de2946c54302dd4a2e1f1843ea37b01bc0498ed51cf2071c1d383a306561fbc8db9239093e12848de8ed6a50f07a48e49285845a4a0619583a28b8b07a403780930776498c0f08e790bca071c30185f51daa3b5c24f92390f4646dc434822d0656057c2e28735074946f63a48eda8ef715bc8de427b809a09ec3bd51bd831e05f213dc0ef04f646f293ec3d7202949ee2928639087d49c680e84a1093e408c3a4901ea4bf07cc1135233810646ec3f7520b8c0a1cca87ac6e90dc60de2764c7790ff51dee026877b1d91) (ReplayFast.packedGroup 6 0x418e34b86b6a05b013403f8f55205a063c08182af012e497483182bf077a0e9c95681e1093217449749284a0c74b0c03f502d82063f8e910909d205d3d567aa82571c1d3d561e28e2f020607a412b81d903c2063c3f482bf25e238040e385f51ca2127c9424e4f9d86132c81c43f9901a0fe408784cb1cd138be7278257218901fe03f8fe28eeb0d1c1a883ed87de0fb4370407f80fe38bc026877501e241b408190571e1f0f148f447758eea415a753c839085531a61e28c688eeb01fc717804d04d21dd47878f551d4e0f1408181d9031e40b401f827d014a03443ca4f55878a040c8f74775820601ac7d5810f02e2415c7aa83c5252e07840c786030bea41b483781cb093e1dbc97890628edf024c158877487a30e0c190433381260ac43b740ff81fe015412b8253208e45640d682e12062077405c85ff08220b662ce848e84d3013416c80e704d20f4471980f101d23fb484983331d61422e8dd92cc866742046d383328fcf46d496643d1809a4954134c2d901ce01341e880f101d209a47cf8fc51d123ee46b98333878a493494b426985b20f4407480c501ce09a402683331d36422c3f38ec31d7a498c96f8e788fcf07a413587eb23b648743f390651cf1422e734810f21163b0c1de82bf2425422e0f4880d031e4a5c26b433385b20f4406280e704d20134199908b23ea3ff41288fd10086485a845c33300b60b641e880f104d207a406280e7009a422c8048d85203a4ae413587eb23b61f643f38f41022a48ec937c1b70d6948ee02d9245016e05347e88275060a010c102508b83d245640d68275052a09943f591db243a1fbc19591c1211648ec96d90b0a4770f140ee90f50bfd422e86d87e71f150cce16c83d104d20134199908b1ffa0afc1dc92f124de3d0290bc2bf077202149438784a11703148458f1b057e03141de9213a50e1e14909508b877a0afc94387850b9e422c909c0410109422e96f8ee886670b641e8826903d203141998f010082422a199c2d907a20314134804d0666485c78d482587920f0c399433381ce03140788825078a0ccc94b81b303c244ac6e185fea25707a48959212866703141999217808207a4845d08b04d50cce79183331dd120960f490db1e4e043c406818f252e43121e8c04d07a220928fac3bd23dd1a3e315808687a30b64134804d0d1e0f428ebc1530b460702899c1150abe05aa823c295036e489a70ecdb70e651a3e70e92f304ae3ff415f81e9018e03141de8253074e1cd41d1832b0fde1f743f292051112099434786971db609f48234e1da266387471e85cf25be3802899c0e725ce4b7c1de82bf074e01cc04b80e504ae3dac1d181e106ae42662e8875924450f461e88def809a0f869738e1c87a30f44026826905b2039c6f783e11c7a031412990971d8640e486f80ed009209f404390db0c56113c868509783d209ac3f5921d23ea41963f7832b23810f860f480c504ae0f8489591c09bdf04a40d692c9252e38f21e8c269009a0b6407380c507a237bc961502fa16207a426b4def84d207a402682d901ce03141e882570fd3390c8eb8dee87c307a47218e010fce48ec13543d18fd23ff43f48e3d031e485c1e89133075a4b1497d8ec287a307a41f08ebd244e09d413287eb21620f447b547e98fd2095c70e47e9831e4a5a1f0ce431c020cce19887e885b3013416c92ff066642047d890651e26498c7ae83b9057e0944817804307c141967d883b9057e41949788f5ca0cb01041f0d28120c90cce16c908105b209a497f804d1f62421c84c8eb1007e02043c387a9241a07240378091056a1e1443b91c9252a3d74128902f212e079498392cd06560cb4199864107c2423478981152613151c0b65099a10e42647d8530783ca49d4982d1bb0459426607c8097056a072494a8f5d00ea02440378251205e425c0f292750f0a472443b92cd093218fc84c9303858203920dec1bd04614c0617c8320a5ff0b640268e3324ab095c8404f09897a10fa750c5f703c11dee01f847b01021ac692a80a68c1f1e3c42784cc89af135c75e43f99d421e9478443e18f7e0f8216cc26907f20b6227cc6b10e6510968bb83ae87f30abc0f4877b04d50f8608781910ed205f4053813d0c1e109427c83f907c14bee0f492dd06563af48e084d78f4a3c6a16cc269009a0b6426b8824a4471aac3a544d7a446135a97cc3b90745135e26b92f3a5e638049788e3ca5e74b7c70e44d789ae4bcc97352f78c2618ca979c2af077a095c899818f0996094c81a44d789ae4b9a978c2bf07720d2c1d152eb8d2e19ea973c2571ff94b8e0e38f4089af4b8c97383bd03c2179403982bf055e025c2e780e509ae4a1c42392eaa50b0abc0f4809300de47ec90e9284a5d70afc04b80e50932133486252e98396431a971d2e925bf0ef415f926f87460cac3f442d9809a0b64911c0ff0206387216cc04d05b220962f78e0e8f330f147dc45ef84ae3ee216cc26903d2013416c85ef104a488c721827f0f31488e15784cb04a6095c81a4825813e0abc0f4818f10563874804805504d61fac8ed87d90fce3d047c78253029a3f44182804904fa08122f7c2af03d2485c2f78e430f4a49bc1358def1c021fac91191c08bdf0abc26585ef055e07a4406826b02161fac90e91f5104a1f1290bc09f055e07a40c781912592390c90b826b0fda)) (q (ReplayFast.packedGroup 6 0x16c95c8d85055e09448108fd124de02dc05c82750912021c315900e84d73e7c2228f0104d64bc4804426b821e024c406826b031e04bc3f592450fb21dc47e8820504ea02dc02f844724fa403a1c9c3971e1e3ee4787839307863af21fcc3bd03c10f0e1e19159035a016c14a829303ba40c437385fe87273c3c2278ebd07f242c41c991e887f3025c03a82bf077a3adc82781d903c206cc1d386070e961b342ff43979daa43146ec83c5072e3e2c0b88f2722b206b414a81dd0bfa482a1cbcfc5055e173c89590da863737bc1cb831b08a638f21f0c1b30e650e5e18d80ff01ce3c3c026431b809a0f8407f807f009a0c6c71e844b101d0c6e71780ed078a039c0ec81e10b3e181418d82571bd10c6e12b81b31aae1cca07fc3f91f3e0fe407f807f04d2013426284cb06360e5c40892e3055e07a4049901f20421acc81184ad0c7e43fa1cbd26b25c635cc1cb853f202a12ac3599022872f17c425985e10e92408c255844720290c6e026826900fe03fc1fc831b098a17148539009055e07a40378093072e3d0218dc3f9009a09a403f80ff09960c6c26247c18c42483a18dd26b214e40240f482af04d61fb44098f4102220cc418d83990ade17c439a92fc89af010c04144cb89ae13143e084cb1023498c7fe44cba5c60afc26588108f83131493584d725c61f046b9c2bf10233ff41dc92848f830afc9388ffd07720e9a26bc4d709891e963d2849f095243923d2d0f1093a439a3ccc0370232046c21f85ef8c9a194c37044d789ae171608a87c50656452480444d7a14e0abc0f4806f0126402419984d71fc60e5e088833106360e5c80f44d783d24024853806f066607a4157826b0fda204c24c901d1e8212740888331202a0c6c1cc853f0ade1cd42f144c5888a3ff426292f1055e07a403790a720120ccc24c8107088a01d42e287a51d36135c04b901f01ca12b416090228b8b429c80483330932111426b84471b85135e2f892690a86176c085856f0635131603781e9055e3ff422292f1214e402426283328997407424f901e898b12642228075098a1e9480e8e9b0942025c07c93032045131624c844500ea3c9c26284a11e5649a4160802f25423e3a262c8111e4d11167a081711e010fe607f807f055e09a402683f9088a3bbc3cc8fb9020607640c781ad04a23a242658fa4888b040c0b880411f723cbc1e281e10c0617d47e28fc7088a4bc47dd4445893e0abc037809303a24a0a1fcc04d04d201fc07f83f9088a1f042624445855e07a41de8444898b0134134807f01fe0fe408184d7057e0ef40ec81b1035e0e9c2628103077a07843ac8e1c898b0fe41de82bf055e040c0ec81ad098a171226bc10309ae35cc0ec818f216207a403781c9066620340858111218a17bc7b5849f02d615448634d7382060abc0ec818f035a35cc15781e9101a09ac08887eb243a419473c84cb04a23d3226bc2af03d211161e2844521610f0e1e183c5020645640d6805b052602e481885a10dce20921fcc10307f2393c22784d7057e0ef40f083a70bee181c1d186b306ae1d2a26bce4f07f242c43e0839383d20e4c26b4e4f87f2383e1e287c09b873c8c7948f25039212a419947c1820647a21fcc103055e0fe43e082bf077a07841d38dc31d7a131601f84c49b87113c15f8097255a12642e892e9057e4a12227c44f1ed51f061fc81e92162135c1fc90b1072607a408181d9031e4af21c9c1e9055e09ac3f6881303920eb41c9832b25b23c6c3e2810f00421f02227c1711e350fe608182af078a0fe415f81d903c2063c70792f104a246f46e1844e9c1f040c1e283f903c20afc15785cf1b863ba402084c49b87071c0b88f270bea4a14408c49f1e510fe615781e910220fe47918ec3032235ce1288e4e87f3040c94b818f04a20fe2408c3c5020635cc010803d10223c8c0b88f7501061f143c2832b23921fba408c2af03d2072413587eb0fda076490e91cf1c1e44ac4084d73878a040c15781e900de35cc7df8dc3252e07840da81b324153efe15781e900de0724199826b09321fac3f6921d239e383c7df4fe39f16127c7c64fbf812e076407280751021383e19887ee9ae7040c16081d903c206d40d98d731b86482a6b9c1c906661f040878f2709423caa07fc0ff1bdd31a62d18732901f0abc0f490c90d1f444c90145efa162431485e849d0665113e2658f4c81ff01fc15781e9009a040c07f85ef101e01fc0268253089e1a3c0d687e920da40e23f4c1031fc51a3e12982af205a40bc7448fa51f7e3f24024827d0d1d17be08181e90bde383c634818f1fc61fa2634cc691c7917be2f781031ae6063c12b92c31fc70afc1de83a703c21d642fb83a30d663d56386874a9ae7040c12b8fe281ff0134081807f055e07a47aa80ff101f383c40781d9031e06b46f484cb1c4a094471e480f877a390c222c80f239903fe03f82af009a094c81a8d731f4a3f2407f8e89009209f404388910c5619047df84451f8140d6026825704a601fc157902f031e06b475e84cb206941b61579096a05f095c1298103205a40bc84e9038a05f45148175039855e3b0c81c90df009209f404388910c561904868844521a940be97d92db25b940b612b805504a6411c81886e701fd3d56026807f1eaa38f4026807f1eaa3ee4026807f1eaa040c816902f057e0ef41d381e10eb2) (q (ReplayFast.packedGroup 6 0x49b43cb8265000e02929bac57103010b5615382d4a6e7071c0888164a6e303dc0cf80b6a6df14149b6c3f30dc14dae2c29120a6d30abc11a536780c61484210454d824215340b65365839a05929b1c59708be0e4a9b0cf130e3d4d7e42a881c963b3c3c9a84aeb95d64d7c524813716394d7e097813915412bae5338aeb02622ff2466c8cd11ca04e446a4911a6be240c09b8910a6bf04c4097894ca2d301d40b5802f01c915d62ba886190c2065a051c0a322d14d7634e935b8e121d2a9acc6ef0e314d5e27d93558e261b829a9c767227d4c5e36086c3262d4d462cf8608a61b1c341ce930ca69f0ddc996534d88ce1252308c6110c654d2e17e8143064d4d262d68572a68f0e1405a829ea68b02ac249441b8816106c01d5169833645a428b52d180424b429a1c38d07613fce04e809b1fe54d06381932ca67f26a404b809b05c2085414e533d842a0ca2845d08b01054cee8428ebf04f2427a4d4c9a912694ce6428933790b614d22d5c09d013616aa99ac13123294cce999893c90171c244055333813a026c13d93318d0628ba983d30712014cbe0af8f6ea65b1d8414c531b8b3a4c6a995d1070e754ca636588570a214c9e2d28492a60f027404d930693b31a144ec53258d2a1ae2985c09d013609ea49cc593261524de49c8936a6471b9c7c74939813a026c49c522da45a0c2a49cc68104f624e2990c21905394c7e17a812f06154c3e1bf809701324c3a4d4c09d01361a0c13d89a8a63b3b1c13e903aa637027404b84e109254c2e04e80990b9a163277ac09b26164c6c0c88ef4a637025c04d8e92a61f167c0ea81c093b3027404d868313b12546278851291cf027404c8595261d235e98d895111ae04e44734951826204bc4a8531b91a2241c09b8914a2db1bfc8b653198dce1cca98bc513262b0c2c989c80310b1475e04b802f003e02648eb81baa623025c04d829ea61f13f42c7530d8eb61d3a97dc38125f54bf61be92fca617026c04c8f988fdb128c3f6530784f61a0c49052fd812e026c97e49d984f62762981c09d0132140c2ea8590a5ff027404d92eaa5fb0b8414f52fb842a0a82979c09701323e6e9798f9aa5e31bcc97852f39df6064474b4809901222fa978c33d0e3a1e0445852e9805e1f12973c883117d436e1be90daa5c71a5c35e52df8b5a267a96dc70b0e9d4b6602f80baa5931ff4143830ea58b07e40fd86e0a13b43f42d4909ca587421c1c280b8a57f128c1ed8433254f4a9c22e52bd8bea178295cc06f03ca1da2950c4a707b6191c219529d8c8e10c294bc597216108160f28204a52b03e414680baa50f1bd439d528582060392940c2bb051249f60f88272a4e30afc1de83a297671a0c5d948b991722292937c26704b949ae23984711cc9498e7899102a4bb041407b8e6aa4ab3e1c7c4863f1ea50d0624e877108610ce619c86c30681493601f8473014d0b5613c82d4a47701840a952218cae090a90bc75f0e6548560e3811102f5484e93f84c8a41f026c16280e4a3eb048c8d451ef8eda1e1a8f4c065007547360f3827d04c946f63ac874aa373186c38886e0a36b12ac31e842ca2ff0be41c18322a2930b141d1514581f202ea895d16110390f3e1e781b10e6543c62d280b50389439e8838738a1cb16cc91a90df8bd221d446050db85c20f4a868c215064143263b08732a18f166c39950b18a06162a0aac117030905460aa802102a1429e2098632a13b218c43885e8a1271b8c8495097816a0a8a84ac2191d35424e3ae8732a10f03ec05d50818b5a17a207fc46701fd41b645391848af716f42bd506589de214c288504b89fa148a81cc7130aad40d6389835ca05f1d9417686b8a05b16cc2f4502385ea0e3419e502185f20c92807c7630e65402630986769ffb07541e74fed8b2e119c2c44fe38bda455438e4fd18c263f1e20b86329f8b1cac35b4fbf8b5a15da7dec091012a38742788865a2fe21927d2c76523713e3e3b287329eeb21c443988531152144c360871c9e9b3d341854f6b828e148a7aec6170c2a00ea7a6c6c30e393d0626185e69e6714441fb84971e5f130c2f64f2b89fa1622794c4e10d6d3c9e16d929c9e4b1a8c35080e51e1e13ac3044f238d46039278dc71d1e27490c1d84f0f83a60392777c149064d3ba609c81989dab1a5c3a6428f858a0a3a74dc6130c69393e17083cc9c7b024404781969c5f22a438e44e78966139a70ec4f10af137be16283aa9b871c2c3a94da780de20dc8fb91b723f600449664d73812e03dc0724d578b2e163a408c05f0171203e40881c7101d20464088f2d039e3ef2408c1cd03920744799480f839607247bc480da41a20c23f6c3db0fd710b43b8d1970105061e25e854b030e160c0e985da8c0f041495f45cf80da14bc44e913b02c9171602284cb81de020a262c6190ced113e2cf81c4888b014c05c4397823a1f121c9c5d30a06162218dc11d0309061e2c1818684d718f434642698246061207fc5030b2617242c4407f81da012c23d80a880fb06140c481250b110136026826900fa412c7f6908100fe0f140818da703b20784043c1b1035e482a03fd2551c663c4c0b88f5d1f62040c1e281e10bea42540e58603212603c490a8f130082024403792f1210e0ad4941407d84d2013403f80ff01ce0c6c078807d01d20e4c80e8e9b1ffa0abc0f4806f04d6) (ReplayFast.packedGroup 6 0xfe29edc04927b54dd60e59374a69b165c9a653578dce4d5a102c04304094a76255929c827703b409d542b857e4a122bdc4f50af549263b192488ef703b43bd54298562099244fc4a311450ace159889e913b01c444e54078936501a9f7c60527dd256e2d2895aa1b71d9486d5427823a4a8a910c2cb244150961c69178a58703ec961489381d2224aa11c64713594d763ab935ca2cf1d548b34637858618daa10c6472711507e26082c701c950763bf9104a6a307549a8514b8e16452aa0dc6dd0cc150660779388a82f1b7c1af541587ae10ba9c4c78927114da60f493689a9b17548584d178eb21d3a37dc6fb0de21bdc6a64cff9a2e0fec67f4583824a160aa09c07301ea0a12a08c1e5056a08b2222c0f50889503e02a9128a81b13f42c5540b8c3a00ea8d5c6ed23561ce2a04c7650d79501e1ec847108b1161e092858723515016028862b08013d561d38f550745500e25c85850bbd500608e9224a7ff187c2328676a7fb167c1c2900e910307bc121487f893a190431481e50cd2220443f887d0fae20bc8e4884b085a4b3400480c5040e1a1426453fb80be02da9fcc1db26a607629c1c64727051f663ca87d9040d4fde2d08522a7eb1b443668556a7e7067c05c53f189e214423c1c7830e711e4e3c993daa7df0f1c9d953ed8be215bc2ed53eb8d2a197a9f4c7570e954f9e1959148a7cb073c2978162a7c70eec1d153e18b2e124a9e5c0df074518062fd86010e654eb69e593aca7bf01e403b870f0cc1445e88b85a50a454f763c28080a7b70a0405453d98ec61822436c5c110da1ed29ebc32b21b94f5641893d3907a116a9e8c1e504594f3e03c8075279b1b6c36a8556a79700a400e8381070a05329e4c1e921fd480e1579202917322e491e53c7850247929d6c0d5003a4eb29e2d21d25994f0e37991df22e14f0645387fd22e107b60f681eb0ef144563749114a77f20f43ee46638ffa0c3a32fc6630daa197a9d9c0d503c14ec60098432a75b06dc05b53ab8d6a09829d1d07f04f2426a9cbcf9d03223a628bac77f229d458e3ab87329e931b2436185329e7b05c477f4a038dda1ce24bdc4670ced256e05a849691e30eec0f047eb83ca4e2a3b0c70927450dce06a81e127510cde2b18569066d0da69cc9396866f1d8446e87eb02be0cdc0b8837301aa078447884c300f201cc014801d08aa0fdc4ad897b06d225d24bdc4ef231214524adc029003a0da44bd47eb866e23743b0817111e2130c03c8073140615a422a89e507ee17a48ba85188ec30cdc1b980d503c223c407880e100f201dc03a8f451e8e3cfc79b85e1093a19043bb87890ec24b323c4c019000e1faa3b0c2b7056a3d243a48f3c866f0dcc06a81e100ea01cc6fa837301aa23740f088f1098601e403b80730ec20cac2b48455275a388c70a8e1b07ee4eac3208331066e458c9d88e188ec30dcc06a81e101c201e403b80731c42388c70a8e1b27561784320878906de256a1b4c36902a60dbc9d4437386ee0dcc3b082990e064eac47c88c100ee4ecc82d53bd88024eee4148786a7730dfc63453b78f0a20bc21553b5901a029a1b9c76111e2130c03c8073265a158c2b4845507ee0ddc14c86eb0e064eac460837322c64ece32090cca2c726044fa8a0909de057c8b1532d8e0e0db499643698e0e0da49cd4daf85ea36ba9d8cd930cc54ebe179838906c54eae070870527554eb606a807303c238829d5c7010bc14ea603a90f900e6385a997c029003a053c1c18152a1f33be40b88f3aa1ef08d43d88164a1df0354874c1e106fe076a83dc0731c4123c646e88f101c203542b185690bc243a483d837703c141ee03a80731c4241ec7a250e991ba15a447880e10ac617841b9807900ee01cc9cb93a721de43a487686b304c143be07085e100ea26049978a08a0f70354014801d02e20ddc0f08f0506ea054a1b9c0d500ee01d40398029003a38c47ac817120b63c447f3815306e6078283cd0ed20f241ac31e907aa1db43dc876863f21dd43de320864721f143a603c807721ee43a43209074a1cf439c43753a78e06462a460c07921810a5e14b88c0a72f037c03b807506b21c1c99683a6a69f0e348bc83af21e320844614a2585ea0e3437c873d117a230c3fe8821061228941d749c1870a43c24add3a3130123c69cc836f0e024d3c1ba807700e6256c47888e111b24e5c46a495ba7320dd4380934f06de15a44e0856312b527be3fe830a938301dc039894d13de25d44e093978bd60bd443888790ffa208418483b5144b07fc167825c92b700a400e815301aa078403c807712b604dc77f8f071de61904512495b92a6256c4a084ef0bd64e5c8af4a25a74628929d2c3312015289651288f912c626044fa82f5026e17ac185916110e54e8e03c80770d3a198a88ac3832229233648888cc932326444a1813711b94e862cc8732a2c714d48b18510a73f057c4c0539d80f23fea9cdc07700ea0be41af53998e021e229cbc85b10dd4e5603b8075073a0d629c9c4ef2722458c8af5391826e46529c7c78b106a10ac0048080a71b19cc33a865aa7170aa487f53898eee4b329c3d17707614e160f29383856e4b329c0c4c701a30344425537f8c3219fa9bec75724454dee30c865aa6f312149bbc3e508d91f1e386874c8b07160c8d442d584f21f1c0bd8005002a0b523e3c7c7239e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4488586e0aaf355e4640559b827e0c8aaccc0410101565eac69008ab2b0d7cac9c1210dc1564606b83a6ab1f1c4ca26558d8cfa562e34d8272ab1304fc01d558785f60bf401d510b85fe442a838c05f20e156161a386e0ab07152429e86e0a2170c0401d4d1f8dda442a3c1c6ed0f05340e2d98d1e9557340c5554a298306163a50fca29143e16a45074d0b8e26141c18086e08e73342c39c55818b3e403aabfc5a72355342ea328c270b5a3092682c0b5264d308e1c68c22955734142de8d0a95532aa455a85bd155555f655d85a9156555ee38a86e0aaf30e34616411b8e0e55d208cc11902361b828c0c137230155de06c81e0aaeb0c041ad55738b4a1252ab8c9a10b662652199c1e9066555be285858aaadb1bbc695556b805e558a28bc3070a2d55a627286baaacf0e341d7536f8a0a4dbc1fa556589e213bc66c5563803e054ca8348bf917e51929a8c5a726a155861c6816182c25192aafc83d1091557606c85e29e4b1d642cf8f250e95556e3418ba6aa3b1a045f65261821e4982a05c6811715186e38786e10c36502a969c41125a5187630e951c881b1034291485f8dee057ca12885f0a69556642994aaaaaf137c8d052318eca48c2717d2351c5e22fa764c20105ea3b22aaac15f1e75554e106821b0075220e17a86f9110546e628291b8aaa3492c263554f8eae1a749ae86b9209e1ada904c0f324114676379919caa9b0bbc27486ba8d971bfc17a86caaa97214c8ca4ec98dfe3b24a51554985ea04dc1855547a1be1cf2873d0e70bd14b562d692d4aa8b50948b994a2955316b42d98aa8a2570ec4895830aaa871ff43db554189a2138a908c079242154fe1ba9398aa7b1afc1298454aa770fb421f5539837e0704a9bc05b02a553063198635089a530299cc4ef267154d606c85e0a217442c38e55338eb6452c2ed8750aa6304840b6552f8a0a51f221ac505086a0fd2a55c871117a52aaa96c5050dc152ae37b85b3295554ae1c49472aa5313d42d4915eaa4f1664849552587ee4fc2a59c1372965548e2d29092aa43169c2f3551f826e2542a8ec2390cc1546e21d9482aa33169c3a751a58de646949f85157a2ae1c72a8bc21f0b754e2e323938a88bf12cc22f848eaa2b12e42f055138b664e4aa88c6ed0de61bbc637550f82d60d62a86c4b9097652b2609d50d182616a4605550d8b6616b46015469a47a51a2a85c0d303c2475aa84c0d90bb5541e04c80970385541637986f11869540e0f081c0aa0306fc0e180f703c153fe07185daa9fb19c4370518d89da1b248c654fb8b7a280aa7cc129245953de2d991aaa9eb105c308518da31a148aa79c1790af153c69138454a95b1d54a56519fa33e0c3aa77c7c50aad53b616e8258a8eb16b4a3a54eb871a48d2a74c12f2921539e126865ea9cb016c07c80b6a9c743f45934d258b7a16b46924b7596f22ddc87e8b74a9c316f469054dfa47e1c72a6ec617041e18d2a6dc6ed0dde3402a6cc05b092d535e0308522a9ab455c91e4daf871a36baa69c2cf076951eea3d8718a9a304dc28954ab8e7252ac2f354cf85c649228cec2f511364672a66c4df12b5532e09b9458a99303dc05b54c78d121aea98ad3150a3153164428836a98716cc39c54c184a21afaa5fc2f50dfa1de2a5ec2ef0d7d46661c49198a4b3496435f54bb8e220d7a989c4ef262645c2a5cc201246f48dc881522f85ea48baa5bc75d295d52d604f819aa9674c549c847bd90b21ef40bb52b385de4acaa58c4df0d6d52be383836f053152b6380874aa957130c34486b6a953130c34486bc817f017405f54a7859e1aeaa52c20129470bd4184536d87e24db2a50c75d0d6d527e14c824b0d715276167949b89861afaa4cc4bb01c9525e02e80b8a91f0bd4a47549585c60a6a9acc66726b1524e09c9459a62e5162a48c38d28a9523e0ff8308a91b098c22282a2a9170b3c92b5489895e12ec35e5187a30e145aa43c2e30d7d46062d99180a90b0fec8a754838e1e196a0b0c161118548de17a9236a9030b3435e547f82723ef2a3ec70b0dc151ee453886321f951e618582f5185119963878664a87f0df4a1f544fa89e1c72a3bc1410075467e8cf871ea8eb16cc68d441f8b42107c7b54e2f8dda38baa39c755286151c61c69262a8df1684208814d0a4551b601b802502a551ae05a8f339e661c7aa34d35918350c3617a830ca42f1b8c90b5257a4ae1c72a33c2e30545519637c838d0e753cce2d288a7115e214c43a8f32a8a313843b19450a8c73c9c35e54618eb61d2aa2fc7090cc951761f983e50c65516e2098610a8b31c74a2bc8a70ffa214ca175313a626144aa2ac7ff22e1514e26e860885130984144825e9a0716b42d98d02a8a30b8c35e544f8cc6229aa26c5070dc1348e2de8d22a89703cc3ce5449876a490c38d543d89de50f2a23d16510dd51160989240a34f13bc8d35443a34a1462864c6e3219145568aa871ea88304e48ca543f85c20a8aa1ec139234f1bc48d3543b882a125a9afc3b126be46529e0d3c1220550261739408a87319048d55437843216eaa1ac2190c6950ce223865ea8631c043a7542fa30e144aa16c6ed0de62f1a9c0c0f127010b5615582d48edf07243b7433383920cca9c7c0f1271d0d0607883408b9f073c2e7426b895609aa3ccc4bf0f3122ee25088baa827025ca0943f98206) (ReplayFast.packedGroup 6 0xaac0e8849f01e601a446487a310260e64a3889ba873325b415581d10e2655c41cc48e39162208445788750bd603cc1da48c193860e344bb47e7865e2682362d1a30f060ae47f390191c42495c255943928310e5637594df13410cbe91f9104865b115c33b422ba772268411586eb29bd08ae19689a127723e3c1158395065d18ee09c91708227044c0868512872b1c3437586d70e3a229c3fe83950c761b144ab801d005205340af9171119a1654a37852311c6105c34088f28d8b25dc47489170c930bd479143958e1a1d6c1bf83950c9225dc2d489788c931d6c1bf8395132a16a40af88ea8c7726542d4899a872b1b349d0432f9f1e0cbc31d89a08457268411583950c7716cc4dd43dd8a46104420b89e10d0228c21cacf8f04560cbeab88a0e84570cb49dc8f8f065e1c344bb82f50e1228243ad87350b4e0eb4375807900ea1c7497888ad114a0e2440b88050ea20cfc344822b072a2574324863b1f0d0e560e886c50c9212a41ee842b106a204c1ca46498dd61b5403c80751ed2192433394c1140d0cbe38687090b4e0cb44d093b90dd616a42d888c11302286417a910525e22294402833f0fce13bc19789f48fcf0ad442d853703da1de41ef87e691834ee419686eb11821c74452880510b614dc4ab82f5067e2576322919c92af1c344b648c1934216a49dc85a70e2e3e3c36286c90a4e2304197856c918301e403a875b0e1a1bac36a80e112f23da488292f1115a0e2440b95330d12192433394c114290cbe3ad86cd0dae5852196c9a11f1e1b3436b895311821d6c19785a70b52255c19684ef2c2a2532196cf8f12a60cbc46093b90b4e1d6c375871d114e22b44528817100a457c196870d12821c244b186eb0daa01dc03a8f51067e0ce436383890ea21a24325866729822572196c85b0dd614dc38689410e12258c03a86470c8a1904196515f8e1a58844a0432f91821c344a093b91f1e254c03c807700ea0cbc8af96211ea5457e7c793b911820cbc386894112a61bac38e88a5100a457c364852b067d457e37593b91f1e254c460870d12821c74452885b22be2352197c70d12821c244b189530dd601d492a86470c8a190438c88a7114a0cb4295832f0ef1495638689410e12258c03c807700ea588c3a1962124a9588e03c80751f0a58860af88d4918326847c7895301c201e403a85e112d616ccb108f8511aa057c460836b128158864d08f8f12a625ac2d980e10bc24ee403b80752c423d64b11923d115e21d44d089532c4b40b44b5562392a625ac2d988d502be25043c187110c7a258ab10c07900ee50e44b1865f2c3f1a243c154398c8e50e2b0ec07506623dba9dccf8f13424ee44b38953066e1c042d9896aa7733e3c9dc856d1f1e268406a8029003a0cdc3808723143e054cb0c90efa75243bc0ed961b8b32432250fc9a1143e16cc2d689feac3323fc2d988e8a77315a47c78a0b0d9a3dec1b5898311fa057c3b28925a77223f406a807500520074492814d03b604bc76f56158b2a58542c55617947616cc505561580521ccc1bf8184ac2725dc2d989849f1f156c38289b312861c4c7c78975299623627c7c6eb13421c7445387fd0e16584c7c7899b114e214cb0a89fb2a3e23fab0ac5ad247d3e3e1bf86cd0b323e3ab09c8cd22e15846385807900ea140cb08560f8e26583ab08c5d50aad583e1b3939aa57305c47114f9780ee01d47cac6dd0daa0d7a7bdc07700e60bb41304f1580864ae478a432d9f2e1d143a18f7b1f2a0cb4293889aac1b165439951efa3de020ab05c7570f8d58263b282e70d71573603c807700ea1c44ae686dd06c5581e388939aac0b01e403b865eac07130c22a538f893a4e3aad4c5a72b5155ce05a9572a5a7168496956018eba47ca9edc0eb27b550c63aa9430aadf1664ab755ff822a05aa8eac06d23a90f3e1bf83ceabfb0b8c10a8262abcf1d642c995e6a8631c043a582cd286143461c090d0abf718cca6e841aabf30e0439955f7820a48aaafac1d72bd157ce789871aabe31d643994f23825e48b2350c6a11e45520615f9480abdf1a8c3a855ed8eb2431aaf5c2c1250957a61cf80e4abcf173430451798b5a45e2adfc099012e56faaf2c385016a0864a3355e3812e027424a55e1813202742c755df82ce0d7aaeec35d048e0d8aaedd10b2b1d576636b86d9024d575e16e869b0d7503d607a80baabab1854207863285ab03ac16a43938b320e4aae9c6dd0daa0d72ae8c23703f9573e8e387868cab1954370444f86fe0754227439387260392ae6c7110cc1572e5a98685188934ce30b82110c69349603181529a0734946818d32ab370e345dc556d8a0a0fd2a96c7132a591bee37d956c844b0894acd55c3870607140e0813f2b8557261a886e0ab8f1a6cadb86bca1f343e470b55c58d2a19e2a26c70f2899570e04c803aab831cac0e255bf81a6540aad7c09d2b5d56f61c68b48a6ab442c9aa55bb89661782ab7c1832add4d562819354ab734bd42c655b785760b0433c55b5a50219e2ad9c2bb04e556c603286328277012c09d55af87ca00eaad6c5a7117156ae0868162ab5312943d255a787e211b2ad2c16b06bd568e3ff8308a4c30ac4930559b8706566aa8ad5150b1d408e37c9022ab43184c804867d03e25632acfc2f926a922d645a8358987330dc2d68c38ab37084cac3959aab3b)) (q (ReplayFast.packedGroup 6 0x4aae15a82329e6b0aa43208f34a397190415a91ca9f67024c0488fb2a50712aca105279808a0f6423a93bd24ab03a404150f186d608fc12d45378d9214da77bd0f1268525a6517893d040225a23eccef71de20a0602482810fb24f6a91fc035029948be01f80a4a33b04440b1515f8c26457a8bac11102f9457eadb92c0a1df0dfc0e050eda58a09ca724ce4d0ae23922867c56f09724dda864d2c50fbd0b4693c82d0a0f70f6c251842ca0c3024c0488e80a06f00e401b830307cd40ae8158641206e18ac867502ba05618ac830500d823a05aa7c7c05502a53e1e07e81e09e7312dc1f5843e9e6b369c2168ee780263b8e00c90fe8d2712b43494d7386fa0b8414d4a3b88ce355a512c5930b9a162a50fc13713dd0bae1b5835b06be09841cd82eb25592856077888b0105281e165888093c350748a749d58c5248da4e9c49b0991273e0328226938713944cdc7630d6d25ce30c86e092bb087474d4957829245fa493d2e70e791ef63de8518924b12e423649178b42125a488c71111e7186432e48f1a9121a6433b48eb88d61622471c689281123863b282ed26490d961b2919090270194ad747f98b4e54ac1d847e7a2ea46123dcc2a928310f860da83e08d8b067c0c280291ae5191603592828c8703cc16984c9109e1fe22dac17d2b9e0202298c4a307b610aa296c27303f619da1dbc3bf076e1cca295c1cf25550f7e309867887bb1a5c35c43998d2e19e21cac59528190db63798813245d03060608994818b035447840c181820db40628943072a057c3aa822b066e169c3a78389134216a437f82f5067a201c3fe885327220cac2b489e922e208ac3aa83370b4e1d3c488859901be0e8c1bf90c8872b1d5411583370b4e1d3c4d085a9065623ac2b493cb072a0dfcb0d439591ca23544669312818b23740628942860f17a41c49518818b0db4060856d018a1d6c0af86e7124a030417a836d018a1d6c0af822b13424414978812b915e0e2443a874f0197169c2f440c582be0cac06a807503c20de479d40c19342035403b807500e603042d38337018a07842b688dd01962504463837912e6260c9d4939d220a1bc409485211e76385c7ed88e3289e3fe40ac8394819703042d3833713420314115898701960cbc4b340cb80ee01d403989b3220a1bc445388b124ae1ff441082cf07620e241b182f310260c22062c0c10b4e0cdc1b689a1018a0cbc4c140c586d64e52060c36d01824c344b640c1930e0f7406a81e10a56268446e85a90b6a01e40398029003a0304298852f02b2386c0b88eff029a054c290900d008a0e6406280ef24ae26ca062c18f00f201cc70d80df0056020c3c287870f7e4724906817d0fde3e747f581a504e63a6413a80a481830f7406a81e100f201d479f85270a5a01cc6fa8f3b11ba250c29580690c860ec440e88190f7207b40b98133025603040418785239208b411880cb084e47ba060c07503da01cc6fa80791e7e01a406280c101de08b479c87dd04a21db479a83df060e1de2321c36d04560e243ab874e8a5701e403b80751e6e14bc7f043dd866e1f9c4d9439587ae3c521b6c9a106da265488288af10ea58941b6899504560e54321864513421c5c07085e10ada0f742d9852b0f060de4344902e87bb441445888210de201dc03a898511fe0dac4ea83b107120d8c36f82f31e460f74916464593424414458882101c21784322836b27661b1451b89d507620e24ae646c58de201e403b80730b661e0c34496050d8a273a322d613130a26043c186892c0914ae88288a5220e1bc403c807700ea16cc91a878307121a241b182f321da14aa321c36d132a0e5432289ba8a5701e403b807520d63d64321852b0ef119161b689a1132a16cc3c1868906561c5c81783788c17499c200439593424414452910701c2178430583951375182e4d080e10bc2182c4dd43dd8252249c2d183dc8c174414452910700f201dc03a85b3246a1e0c860905b07121a24a1c83590cbe26021cac0770b660e5491a4399805200742b4815286db0db45078a0b2ae20cda1b6c9a106da259c4b585b3066d0db647083990456268403c807700ea0db437f82f502be26cc19b85b30ad227ec277813727223b9c77188510ef2182c3228661146d0db6470839906da26ca474c07520f63c140b88f4486db268419b8a1f2c260db41b7837286db03541b690ee91c32684014801d02a623842b4961691c30cdc4d948098dee202491a4399934223f4b0c8336872b587482d422b84560e54474833711e60e64386898301aa01d44704399873223a447980e10a4a178403c901904564eca1ccc22b11d223cc07085250bc2035403b839903c23f9a1ccc8f311d20cdc1ca8a3b04560e644d08917130625261c690e4922f1bac3888a350c8e439a479c22b072a0e64474833712ce01dc0398a0b0e261c2c4c18a25147523a61ca89b30e0a1c0411589a101aa00a400e85690e46054c0f093a92c31238647e81e106f255521ccc9a113a60cdc380870513aa16cc4e14395845600a400e8717073223841ca89c30e26156c1bc815306e50e56115839911c225241ca89a10e2e1bac2d989d50e1a25cc1bc82f529f20dca464c3b5293a17b21ccc3990729204e0ff825c87331bac4d0871d115e21d42f686eb0e3a22c441083b10712169c97786eb0e3a22c441083b1076a) (q (ReplayFast.packedGroup 6 0x110c2b689090a4a128c6f544778d12028448f891512424fc434e88511256441c9ca427f91ee235c097801f005e0c140c7814d141a20ac77a80971df2395c13f847711221a1c3cd889302ee37b43db825504ae1ff417b87d891233bd404b8e5704fe0284333862911223bc41238ef291ef028404d930b11ed20ae04e8097013220ac7cf48d7a616235c1828a0d012e026447d81bb0b4628f429095e3126d23ee04d9325124123de47b93250cce23ea46bd30b060a283404b8099003e00bc0a981bb11ae028404e809b25d64c9451986ed28b2513c31489f29467028451c8667146537ae29883db27a9379e2d0841d2bc528be2cf95f0941b034c51781e103b60dfc97e8a0d005e24dc2d293232ac528be50680d326364c2c4ec81d9145e26bc49b8097013641f24d7c01f006226ba517c0d313b207649858a0d003e00c451782271bcb0e149884a2fa636025c04d829d126d27661769248926f276449b4a0da67e034c0f081d90706248e37495809243028449186671241277677b9424936f239c0138097006600bc00f8031029e054c2cc95c2814302844db49af85c6089a4cfc09d012e124a4ccc7572961262e06e809d013256e2050c0a101ba00cc7f98563087d24f6394872b2b7d243e17186b881430284487836705f24344a5b9332921f3fcc05080db0062090c99f83a3136e262c4d78375273226fc4b890ae8b57027404d937e8b231b6436e865a814302842d5890f05c64c442c8872b145e1afc26f868113b9243e98580a10b564cc449e490182e23c5a2d5c999005e52dc3e289012c1a036c069801f01320e8c2d5814d03b2243c46b8de5137e25c479692f302e22342487c0991dd916ae06d960d296e0e8c4cc802f012e007c04c890f0376054c4738de5141a15742d54999ac1a262a4b8c38d12e12406b0680db012e00bc00f80991202243c8eb81bb0e56054ca5783a311ce3794506855d131616ae4df802f0f8a237c4b88999133e0e342d54de59bca51ca487d60d01a615ac0f04901ac1a034c0ec8901003e00bc0a6809d012e026448789091056036c04b80311cae3be4074803f06de1fb431c864104863bca6f2c0dd11ce159c2ae85da947b0e148eb4919a7463aea484d3971dfd028698580a0920f1d7435c45ab82be16f47bc4591812e026c99040a1814216442d589b6910f1b64a0d45ab8eba221c1ba85aa910f1d7444385ab8b560a62443c02f04ae0ddc44389070ad23e3a483c097013206ec9248f86910f026c12b809704aa0a741bb824f01a6158c0ec8887120315a446b4887803e00bc0a687c5110e242449089071202234448c820102be3b82443cef51de63bfc32092030cd6221c3f24a279cb218ac7324a1d8bc222762c9858e90870bb43b29122814302842c8d4b7136d0286050859125fe210c32089ae9087036c0188243075638acb06898b12e20e344df4841813a026c33e40a181b627e405088410e220eaa420c6190cc202844fc80db047e0eaa407c52502d502864fc86390b2201c404e8097011a026c04c89b7143a4ba47058a3d101e22746f98de51bf238147008571056212a41ed8a271c06028422c8475089a37fa050c2b10ae2210c420884524da473c3d3937502fe028400a9428944f01c407691f8941b03742ef85610bc5227650e93a725d2382c31c8097005e026c04c889d1bd6384c71a82b1141a20c490291c7239a4854713818f032244d46f84a0d813a41ec728489d839a18e404e809b095214bc44e8e33056210c404e809b1c66025c6f484a900e2023441891f7240a47ec8e680eb1c4a094471b489d8c72025c04c889d1062471c5068a271bce04449ba4a0d8136026470381111419289e31c889d23ee12a40e68071011a02641588a2723f603ac0768e091c22092c359865e9c1718e404e80991c86382c51e8dfd144e391251ec56b01ba158c2f04a278a5e15c495f4a1d8e060dbc11f86610dba0d6a506c09b0132381c6fc8e35113a4ac49ba49f98e121a749bd45918b2258741bb80d313f2078470d459193f24bfc2c849f98066007c272931b277a11522c8ca3d145e037404e8033003e0264513859125ea177c2cb88e713ba10844fc83fb1c8d164604c8e0d013a393472485b3143a28342818590ac3b16ac8c5561b8e56521a181c039006e0c0a6abc0370a1206146ab5619854203e405c56178702085414d52478baa491ab0ac5a71fd9583697e89a8ac0b1c9c35f4163821a073c0b155f38b0a176a0f5c1e503d60c22af5c1e50461576e37991df2945573e31786c706115716042957da32e14c2ab8c2e323e555561d8924326b154ce8cb8084aa5720bc4135125893a4494298448989122042a5fc60d297d4ed6076853108e64ed2a8cc1cd2b5553e607891e2a98307c440951318de657ca2ecc5d926f92c7e39384b322612bb658f813715d952f635186b8a93b1c9ca44c4e9297951be27486be95872aa4abe8ac2a7671a5c3aa94a127661ae2634c6e7070a31a2a1cc119007505560aa8d56a843576c01d541d898257aaa0cc37904b5503626084b909894f2e38486a50cb94ef62b28420a4eb03bc93a42f785ee0c2a93ac0f31c3d0b461689274a7731b9cb0653b3a95a413c8b353958b5a280a07ac05301e94c9630c95c4a603168c29152f186ce4c02973c69509894b1604d82c72bed42be857864120a1) (ReplayFast.packedGroup 6 0x22246fc5043856e14bc3239042a66718e432b88951ccd4cc618081212b9148ae160922aa59f024c9675323a36e4da2990c0f125614c1e2258de2a5e7024c04a92f31cb9472e19886410a5e472c00c81bca5f74a0472e4909856e242297ac6190ce61972979c6731cd14b2e2238e66a58b03bc958ce570cd2378a936c2ad05ad487e7088e62a43303c424f8644a40b12ac25091f99dda399a8f4c52f0861475e7228de2a39b397c8ddc24b1cc1457602287db8886399211ac0790002039490782a505920afc72e8e5b1cbe07a411a92cd0fca22243ed4df9856e126425e84b1096e1a447368e6b1cd203c46fc85b90999450e0788644a26b195c87bc4bf087d422e08192aca0fb126c1ec845a8fe309343f88e5e8cd319a4722c24f1cc119a6334844b1ccd384e07989148cd3396c737864108a239941eb8e451cda12a42168837236e480c72e86691cc2095412b8e591c26397a334ce6f08a6112c73586691ccd38dea62866a9c270b1c04d80fd00e64b147358e3701c908d600086410c7e399c90f8e70802b073403683311c2647ec8ec921d002a08d2709c00f002243da701c0f3054a0b241628e5b1cba380c72c92032286384a83dc2a5057a0afc72d8e6303d20cc4821c2350f624dca7cfc53f1cd90d4e72983531cc53e3e08f95929ef3040c72b4d938772364a796c7c51ca50b46153827722ba0b42721c1cf0396390a77bc2c91aba00d40918ef70dc2563c38782429def00d4164864f1c22090a77ac82f1c221c941338e670c7210c2776c4471cd53b8650e85e29d774be47304e519cc2091c72c4e019c023962158c093056247ea2a6c0c7093a126c24f84a11cce39a47368e71013a3ce4a0e854d1cbd393625a87490be21782724c3e723d1391e730834d1ca5391603980fd08a2399422584531cce39ac1eb849d1cde000433484c101ca0a9416382cb1cba410c72d4e3783ca0aa407984c1097639b47348095093a01c471b883723ee46dc8fd822d039e072c1958e439ca60e5c72a4e3787b610b471ac6411cdd38ce07e925d1bc638ae0218e249c4f010c3f64e2581e2020a334c4511cca0f5c738826b1cbe094c3344e1384ee0b4a513c34d1cc119a631e8a27236a53143344e1186923982706c06f0f4e43fc422801908b9382e04993c89c07381c7014e0980324e0a703c0f3056e4a0a702c2a900de43fc8f281e303d209d43ef8e5c921318fc34f89089c07378c700c2551cc121360668e6b04d6399c4268e031c02398a701c1d1039239b42c28e54909b448423784c90fb621ac4264e019cd609ac73383eb00f200046ae8e011caa071c0e58e531cda15442c08f3902d605bc01086192b3938062c28e6d039e394ca008e609bff39ac31c82a90d3e4a7c24e84a1093e399c7388e6d0a9a395a34fc0030022422a2a6c4bd00f239bc000869f0a9a03926fcc09509364a7a2a6ce6f01fa378c32b8e5b0c7235746fc8e630a9a394c22183311cca4aac8dd85c48a9b10dc21d80010c9a18e403c854d06564aac8e48785010600f40b581212b3937e621d84bd1be71d2495e454d82da153408f85ee9be337c473181c9039a39547298585031937c66ae8749076e0e9a43ec7350bc11fc6737826b855a18f424e9219055a03cc13582d30c7a21f4341866884d70ab413587f09077397c15680f32506396c41d8deb848e398241dce5f1cde0ab40798e590086020c3c2826b907609aa6f2c7c5023a05bc72a81cb1b47150c7364d47a706399a67fc64707ae12ac2194c7f8eae039435092cb26f92e2617786bf0202098a59eca43197d2b5e3408bf4947f28fc524ca5b0d0a2a5a521c683281528fe341868114a528e651c8964947b0b8cb0b4a398d062baa519c9d314661a0c65f4a338d06285e63e8a0d871a30a24f9cc7f071a30aa4f6c5450a761b824e9cb5d2b7a2dba4e8c88104c52736abc8cc4936f440c63649718d022e222aac5550dc125964b2897115ae04dc5664971825e04c459e496594aa28fc09c8a4c92c3169424740d181e2034448a492b87ae46d2490ccff1a8d247e01180b8923b151c0b88d6c922b11c44e94909856e4a7a150c9af054123ee47d863f0c82375a47dcda30c7a366a47bd24b099123ce38188ef8d2a23ca46bc017085515fe2bf818891233d1c9d28fe890cb14b433d485189e221942b9482b871a309a3ecc5df131603921e0c5f1020a0f040f0479b94921a0452146878d361ae223bc4ef2ab2144213fc673092502863ae92ff0d2e4ecca5686b70b4e17c419b403382920e0c2d19506804f007c0188227135e3792000c6870f36000400f8a0d012e00c401380330d0e570c2d28936800309fc050809b00024c2c23b4001941a00044db80a1267e1f64415885111220d9c8c84891813a026c04c87310b1e1b6c33e4851936e239c38b80db07464bcc4b889bf12724c0c2b6482b8f364c1a3ecd33f2616026c99287d88003000434e86868fb302844e6866713a11e6e04b809b25f51a7604b809b25f624da343d30b04fe028404d847792c2199c99289648003027404b84df09224c6c24985a10826007c017814f08de28340508717013211dc477891d13da285c098882b0cce3c0c72b844308a215b407689091bda149400087ec88ef027404b84910826007c01784930b42053c39486b707ee4c6c2378a0d01421c5c04c84771056)))) (q (q (ReplayFast.packedGroup 6 0xafc731811f0d12038c01b843f229a370c7368e6f0e6e18fc661444982020d5c72f82bb1cba0af472d81e9243e1f8a1abc4491cce0d5c72d810101c600dc11e8547087d11261ab8e5b0fb6378c035811d1caa04041648e6305863974962833301ae024490f810b095648e43b787f7031e11241d681d91cad1126962926c86af4b14199811d1caa02441ab8e6d095a11246f1941b258a129a2a8d2c50c8e129e3f58e0088930ccc220c9091cdd0d5e90f8357094212aca008e6b1cce18e42a88441089239946f185c50f0a4724119832b02dd0d5e96292b10666047472a8091243e0404071803706ae399c32390dd06564a321abc551087e18e494f43338202038c06b811d1caa487c014802f018603340e581c91cda395c73182850cd20b247388de31cb608d49418e66846b08d47374101805200bc0808e5b0b86039407383571ce2129c7348e57020a422c72f8333109a39ba199c02f0052170c0728e5724ba0d5c738908b1cbe128407383331cc6040472d811d1caa024470287e91cce129c7348639111f151c79c47e986ae39c401780290b8603940808e5b243e1fa2253c3571ce200bc01485c301ca040472d921f094e399c3f4ce5701ce1d1633492831bc5129e3a285c30242047c01b8d5d094e10fc3848972894f1d1439a83571ce2129c01780290b86039407381011cb601bc08e8e550122047c90f8525229a39b40e585710f4621a42e347458666398c3a2816707551d163a28e6706ae39c42538457005e00a42e180e501ce0ccc73181011cb6047472a8121243e00dc21f86390fd23b84736474586ae39c40808e5b0c8e223a1abc3331cc6040472d8121023e487c6ae874506ae1b8433883ab22a639721abc33306ae398a447c02f0052170c07280e70202396c90f84a31cae19a49c48de28fd302440e5928f21b91d1601780290b86039407383331cc6040472d806f023a39540488121023e487c01b8d5d0e6a1d143a486e11cda072c3378e69094a15c43d187a710d221142e385250c32117487b83db1ccd0d5e3a283570755170e2e183331cc64c8473587db1bc603bc72f87e91cad1f6e3348e568b870ccc73185c31cc20d2c6f245c38932040472d806f023a3954048921f247247ec3d391b723ee21142a98e710b8612dc73386471c121a3624c842c8b87047472a8091243e12640808e5b00de1e9c42285531cd239c424c8091243e01bc3d38845247221ac2e185711cda12f473386470d19170e24c845d07b60f643ed8e668aa7126425f84c10976399c73685531cd10cce0808e5b00de047472a8091243e07242e186930666126425f84c109761e9c7338e6d1cd221142a9c57111450cce2e18693023a39540e481011cb60244090811f243e357419986390bde399c4478e5d0aa619cc7368e69095215c4706488fa43e1a3e0f4868e8aa719c433986a50dc21c3c50e8552866700bc01480e50b861a4c08e8e550202396c090811f006e4f5c199940b1cd10cce01b85c3111e47e47338693023a3954048921f0392040472d806f023e0484017802901ca4f5c3d3884507b601bc6ae845d0ade154c37086710665154e3a185530bc5223e2e18693023a39540808e5b006e047c090802f005203949eb888f239e042c736942526ea39a2a12ce55281701bc3398333866639729ebcd5d27ae39b425484a51cce39a42aad0f70cde15529ebcd5d23f2399c24e8e6b27ae128c73453d789d619bc34b86e10aa617828fcc55121ed223e2e18693023a39540e481011cb601bc0488121023e487c6ae87a3111e39b48fc849d0936399c73485510bde3ce28fcc5c3023a39540e48091243e040472d806f0d261e8c017802909323b8e9d280e4911f127c25491f88d2700a401780e72642039425a8e6a8b87047472a81c90202396c90f810b005200bc7388ee301ce4c840728e6b096212cc7338e6d0c8e1cdc2e1888f0d25170e9908e6b096639b42578e690ae2031c8e7886902fa170c0c785e5227a395a771ce71023a39540e481011cb601bc048921f274650048fd91f727ae14942a38e670c8e3b8c21953d7823a3954048921f0392040472d806f280248e443593d71cda502ca0dc63f1cdd502e39b921f0d254f5ea0080371e12399c0b781011cb6191c08e8e550122487c0e493d6a803047c08e84ad0956129c7368e671cd2453479c53a3a7461c3c388816ea747048408f8d5d12e504065138100a72f12ac3f892a79bc61dcc722c63d1cdd0406090811f006a357412181011cce194632886590dc104066ae8121023e00d4121864f1ce218e408e8e55243e040472284ab264239ac25784b31cd239b41ed8571254e10b2722ce45272e378a080cd5d0242047c01a82430c9e39c4014802f01ca4e8c6f187f1020239aa9d1c02f005203940738121023e00d4121811d1caa487c9cbcd5d0c9e39c42558639012237943b9521f854a4e8c7388035272e487c34a8242a79314ac0b28e6d0a4a17849d9c5f51cad4e9692e8e56a43f4e5c8dd8e5f0556487a713ce670486091431c94e71cb2389c6f153a3a72e0ab48e6465582ca44ec298464f8c9e19529cbce5b0552397c0179397056a398c014942b1cad4e5e72d82a91cbe0ad473182a5272e470c72b5397856e1aac738537f8e8a53f29bec74b0daa19da9bdc1d11bca0d2c7314df98c7e0adc96687e5109e) (ReplayFast.packedGroup 6 0x39c497981011ca6487c0e78e610882399c297810b23b20cac19887e91cad0ace6d38ee7086506060c082b31ce200a401782c10d26170c1598e710202394c0e380910882399c036921f093212ec26087a71cd239b441c83db0a5e10aa0c0ce5f0202394c2248e5b06ae39841988e63065606041d1845d8776395a1abce5f030211047338029005e196c72f83571cc64b141598e710202394c0e380910882399c90f810b23b214942978e6d09821d2472685e10be61afa1abc181258a0acc73884491cb6040472981c701221104733806d243e0d5c92d88a10cb220f4292852f1cba39b42a986731cd20f6c22e856f0ee50d5e2208e67005200bc32d4181a58a0acc73884491cb6040472981c70882399c90f810b059a0b1c7318e5d06620d5c32c8181095212742b78e6d1cd61ab42f892288567112472d81011ca6071c2208e67243e191c25585510566397c96287eb0662213473142b38aa2038c2208e670892396c32381011ca6071c08582bb057e397473181e920f60cc4821852505661fac73687dd2642471c73593ed030115462208e670892396c32381011ca61a442a892c50b9e397c435c3311d76398a2a8c4411cce12ac2248e5b0c8e040472981c7012201b490f92390f4e46dc41c87eb10d6397c2a893831bc60064003843302be4742435c1011ca6112472d8e610882399c25581c7243e02440369239236e191c12893851cb11fae2208e670956040472981c7243e02442248e5b0c8e4372348c4411cce12ac2248e5b0c8e040472981c70122487c19590dd0b9f110473381011ca6042c014802f01ce4c840728e6b096612bc73685cf1cd111262208e670202394c0858029005e00d4224869101ce4c849628e6b1cbe0af494c922b2582090c2578e711cda0cac7348e6f0c7a173a348c6910202394c0e380910882399c90f87eb1ce2398412792a6902b12cc2f885da8fd702440808e53038e487c036817908921a443d191390882399c08580350596090c195830123b214ac09385251cda142c2608773a766176a348c4411cce00a401784ab093a39c473582cb2bee395a32cc4411cce04047298091038e042c90f91d90a5e39b4036923925ca496c8e390a91f6e063c1d688151cad11260bc84411cce0404014802f08920b2c32c865b893212747714659820211040bc844905961a4c31c81011ca6071c04884411cce487c730824f0ee6378a224d5d90b22196c36d812688830404729806d243e357422484410c721fac43e8e5b0cae39c44518e550122071c48492390fee21ac32c8e632376397c936838d0d2119660808e5300da1fac6ae844110fa396c4518e55038e487c04886571ce208f432c863908920cac014802f11112426220887d1cb608f4014802f01ce4c8407284b11cd522261d183ab0e6a518434884bd1112039407387a69147048c092865090fb1f6c6f184410c72112419581011ca60cc443e8e631cc2030c0ad8e570776452472e9203239246ca43ec1011ca611241988e63243e110431c87eb109a0cac730887d25f2397a43ed21f258a1fac22086391c1639740808e5308920cc4731832b10fa0eb48a4487da58a381416b8011278a1fd2426c2bf058a397c72e92c51c151fae224832b0202394c01a92051cc2395c73892211cb60cc43f4c7e91cc515560808e53005200bc2aa444188823bb22aad04f020e398c94c83311cb5110601b8555087e11047cf40d1808a4c8406884c91cd211bc9b54441a642040472981cf093e4c1c224832b0202394c2218e611cae399402285ef1cb60cc42208e631ce21fa61dd91fc8bdf487c1338e5d012619122aac44906560404729803501c6126425e84b1097e090c7368e6b1ce2396c0e793210883112c2208de288930404729806d243e112424c84bd096e12c47368e691cd6073c04a93210f4e213c22189151cc911262aa91390f16112c6f184491cb617bc72f84430b8a39922f7c02f256911262258de30aaa44e43c587b3236e487c3f185ef1cbe031c22445efa43e17bc04147e3899617be003822c8aab040472980371aba1fa473187e3018603340e781c71cda395c72a8123024a155472d853f087e1fac2f7925d046b08d473847eba43e00dc6ae843f0c7217bc1198e710fca213c44484cd0d22179443e4555859215523f1c7e91cc60404729921f021600dc014802f02ca1494225843f1bc618e42238e571cd650ac990854d0fc51fa60808e53243e042c01b8029039a4d94292843f0c72112c6f184471cae39ac2a6932108921f8e3f18e5b0cae1aea3f1c69f21b911260808e5300da487c08580370fc60af415f82bb1cb6398c72e81cd012611248fd93211dd91ec63d893688fc700a401785c39ef203922aac02f005203940808e53006e35740e781c71cda395c72a81870246194429f843e894f46ec72d4449a3b648740b2927b26d10d5e3e1921d03d20cce198822c8203487c08580371aba047408f81211caa0244080833306ae39c416082cb1cbe396c962806f2746112473391f91cda15547349375094a4712224c10106ae39c41658e5b08920b1c72e81e9243e38d4966444982020d5c73882cb1cb60b1c72e81e9243e444a1abc10106ae397c15d82bd1cba396c22487dd094e18e490144a788921f7408083571cbe0af472d82bb1cba07a46a3810106ae397c15e8e5b023a)) (q (ReplayFast.packedGroup 6 0x480c97d4441893a494a0fbce71098239b40389321093207bc0fb8e591cba0a9c96783531c850e7e72f92c5073e07bc0fb8e590fe639721cfc4b71cd212f473684bf1ce24b1400a824306a60d5c8eb4353839e07441a9435780d60254156849928961914935803d07c607d21aad1c9105e4e0c00c91b48593130c9628dfe856705ac3e2853d0a9256120efce57258a397c9908e6b1c1e39820c0c107245505960008e6e802b35742208e67030239540918125002a12ac25484a3093a39c47368e691cd619bc37087430be2500a00ac0151cad040671a82b2802b00540b28e7125e60d54736835703be0b2472d84411cce0404729806d243e00a40178669283a378c72f87a1073e20dc41c91b70f1e1f8c0ad9276873f110473381651ce20d5473686691bc60404729921f00da077c00a835725e61e8426081811caa00dc298842b1cd20f5c2c2846d1cca120c6f84165802a0d5473684411cce0b2472d8357243e1d1472b401583be0b2472d84411cce0404729921f073e05942248e710c8e005473182bf058a397c72e8e03240639ac3f28839254233fc734911d1cc9059607181df0592396c1aa8e6d0882399c0808e530216030c99092c51cd6397c2aa82c1057605947388e5d0f66191c991444983be0b2472d81011ca6487c08582cd058e398c72e81cd06624ada1cfc1df0592396c1aa8e6d030239540808e53243e042c2c28e69012a0e7c2248e71059a398c0e692908893060472a83551cda1614734856f03be0b2472d84411cce191c95f439f81c6077c1aa8e6d0202394c08580c326424b147358e5f0aaa05943d6883d0891077e1648e5b06aa39b42208e670a4a077c99092c506ae39ac72f80e30be2155416082bb0bb639c472e864726d24efc22441df8882399c0808e530a4a0b2472d83551cda060472a8029005e154c0e68e571cc619a42fa86591bc639c40ef86071cd6381c72f9285077a55da0efc5f501ae038c95e85db073e060c0ef45538592396c2208e670c9e398c2a982bf058a0b3472f8e5d1ce2024c0f4938a8aa714942a992f30b9e39c22a9c2c91cb6154c195864f1cc611047338e350592396c0808e5300da487c01a8e0b21fe39740f287df229239649408275075a46c472f45538882399c29282c90aa6396a327c4411cce040472985250592396c19885538aa639c49798e35243e0b2486e8e5a8aa7154c1648e5b0882399c90f864721ba173e2208e670592396c323868906aa39b40c08e55005200bc0498095135a397473484b90b0a0394aae867528bd154e1648e5b06aa39b40c08e550882399c07185530126025472e8e69058e161473885e30cea191ca2f89ac8aa70b2472d81011ca601b490f91fb243a154c73882c70fde39722a9c4411cce487c323823285930b2472b4449830239542208e670ade161444f8e68859319a46f18449057a0b241658e7101c6035c1aa8e6d030239542208e670ed617d441d818303c239ac88f914b0bb511261aa8e6d0302395409281230202394c90f810b005200bc01a8d5d06ae154c2248e710c9e4bcc260824301ca0cac8ec81cd1cae398c3a48ef70bc2075c1d344498892173c6f184411cce46ec41d455388920d547368357030239542208e670202394c90f85250aa6057432d8e711cae17d42f78e69012a4e5a32dc1011ca6154c0ae815f0892130c1aa8e6d06ae060472a812502461104733806d243e042c014802f006a357432792f30982090c43b87a301ca1e1489c93c90e921c34aee835d1cb2092c1278e330211154e2a992b08b9f11043f88e668aa7110473381011ca6149422483551cda0d5c0c08e55243e042c01a85cf0aa6073472b8e630bea17bc73486591ce21104733844906aa39b41ab80351cde38441358e271cbd19662608df28bdf12e4af945cf86aa39b40c08e55006e02540018e69010212e42c2846d0f1e176c237884f0b871794263455380da47543d39273065620e400482430c722252224c3551cda00a40178e6b0c0e395a1abc029005e039c99080e5096639aa1aac3571cb60d5496291cc86ab060472a85a708920d54195803506ae396c16482431aba0494091864f0aa6397404986390202394c0e784411cce01b490f87a7107247a22a9d1491bde1d6c9ad435586ae396c22482c90202394c0e784411cce14bc0c08e55024a048c90f810b006a357429587b51072154c8ec8093012a004c72e8e69086618e4121867506aa1b822a9c4411cce1a4c2e1444986ae396c2208e67005200bc224855301ce4c849628e6b1cbe48ac15e85c39ce239142e745539cc6154c2208e670216040472984490a561ed441c91db06ae396c0e7852f03023954091806d243e00d48ec82b10026397421982c30c724bcc1218e7106ba40d438687371421154e22484411cce042c0808e530a561ed441c83571cb6073c297921f0496397c21592c500264762224c3571cb6040472981cf0882399c297921f065646ec72f8e61258a093c1238de31cb2010c041878f0bde191441c863927610d5e2248e5f0882399c2e18e710c8e19640808e5306ae154c2e746598882399c0808e5302160aec15f8e5d1cc60cc43d8852a8b87112472f81011ca6073c2208e670a5e487c08582c10d264bcc8ec8553865621aa2a8c6470565112696283578202394c0e784411cce14bc90f82b30c8e) (q (ReplayFast.packedGroup 6 0x472400888770586071c0e787ef1caa39b472e8185051e068c95495908023024c0088e5d27ce08b2007c00501ce004c72f800f075a479c064400f8026397c00181651ca6001406b87db1bc600f400781cf1cda395c92e80c90f0a1e3c8e4884f01a2399c70390451ce1034600281651ca6395c92e81cf1cda071c72a80d901aa034c3ed8de3002a35740c381df01a239920efc06507c600ec0f181f3259a153c31c928a8193001407387db24ee378a007c00f000900f60b28e53000a039c3ed8de30126032472e93e7237d004e7bc8004801f039c3ed8de300d647b2001c0050592001407387db1bc601ac0b28e531cc6073400191fb243a21dc3c2800f1cb60cc43f1400f801e05947298e63039a1f6c6f1806b000a039c00188770f0a004c73281df007a010c72c81ef000a035c06a80d30fb6378c00a82430c7200ecad783e31cd222dc73341df82ca394c73181cd0fb6378c035800501ce000c43b8785069d000e73181651ca6001406a8015012602540088e5d1cd2000c72c81f110263994009878523920ccc6f58e5a802700143ed8de306ae4e92001c2cf0fb607fc12e8005001e395c92e81050fb6378c0498e5d0026000c16780e704ce020c3c2882f26661aea007ce63000a077c72d81f7047239949d280951cd200140488e55001e000c19581651ca61f6c26191bb02120d3c3c287ab26ca14942218e670a5639b41a9c5f50bdd0d3e3ed8de3068b001407380828473001411c82c99ef2397a11cc1f70126397400293a5000a039c11c878d0fee0b4c13a863684731f6c1ab8de283ef059472981cd000a039c3ed8de300d621dc3c2823503ee0d5c7324235a74a00120fbc1651ca607343ed8de3000a039c06a80d3002a35747308345069e07dc72c80430c8907de0f78e4883bf0cac0b28e531cc6073400280e70fb6378c72b925d0206397c0ef8e650886399c135800300224c1426541df808a0d5c3228785002247241164165800a3de41a981df1cbe059472d82a906a614940fb8785105e472471a92cd003210ba0fbc0150f8a397c0b28e5b06a614941958da305521f6c6f180050952395c92e8e250fc6002475387e482030014073810082cb005451387c4800b0014733816503ee12f411c8e6c83ef0014733816503ee394c0e68e630592071c72a809900f2073c736828504690d4e00a816a83bf151c73341658782397404d82c9000a399c03c81df02ca396c15487db1bc64b14035835323f6025473484b701ca0b1c738843d0c721a7a21ec1651cb6506c4d643c18592077c0b28e5b05521f6c6f192c500d6024c8fd83538fb6378c1a98e6b24360d5c7328005073f110c7334357808a38921a9c00525950b260028e67059239b424f8eec85930014733853f1dda1f6c6f180cd000a399c0ef81651cb6126c73482c91e7107de0028e67002a4a8a002c01503ee033400242c3865600540ad8f2c83ef1f6c6f181df258a059472d82a90585031600a852502ba07da002c005101e001403a835309460314734435383be059472d82a9258a0402062c3531cd647740ef81651cb60aa43ed8de3258a4a0c7388e6f058e190472e92030fca472441c8785085e0024265400586a639ac0ef81651cb60aa43ed8de3258a394c73083570c720e7c7388e6f00024e2445b84a91cd239b472b85f70782001473180c50509001619892ab0fc2472489c878526ca001426543c186a639ac2fb85250f5e17bc2be83c103861daa1cfc7db1bc6077c0b28e5b05524b1494143579ca6077c0b28e5b05521f6c6f192c500d60d5c7388647095615444d690ff21ba21dc003815f27b90d5e1a98e6b03be059472d82a90fb6378c7378641116e39a43398e5d240647243c285c5089a39921a9c1df02ca396c15487db1bc64b1424e82c39c6a4e22135c06b10ee47ec32287a10f0a4874003927702be08b20fbc16b1ca505960b282c31cba077c9628deb0fe639620b2c07703ee39ac8ee8e6902ca09ac733416583ee39ac03b84b102c909ae0fb8e6b00ee09ac73684b302cb0594072426b83ee39ac03b8e6f03be1f6c6f1800101ca12d4738863d055a22dc11cc4831cc107de03b81df059e1f6c6f18e6f0002039411c839f1cce09ac73881f7098212ec1218e6d1cd20cac1a98e470a5e1954298800510721e3c71242398fb6378c73781df258a00542538e670cae12f425b843d1ce239b4734823f047205b42248356894f077c13586a71ce1120e9bd8449839e394a0efce5f03be39ba1aac60f1c49077e25381df000218fc3208e711cce0b0490841df8fb6378c224807500ee01e472981df1cb6399c241855513020cc47318e6104a239640f2804301061e1441791c906aa4b3473880cf1b2647a4736455588921f6c6f180771cb6077c19585531cb2094473044838fb6378c224807900ee396c03a81df110e120c195871106be094472c8553abd6010c8f844839cc21124241807900ee197c06f8d9307724d741d444838fb6378c03b8e5b00f2399c0ef8e63056a4e2424e8e611cd6383c72b4449894e112473887db1bc60adc24192a51cba077c90191c90f0a154c73384ab2711154e3ed8de322ba020a241c2b70fb6378c24c81df2712399c6fc81e91cba4a040f28e58889300043ed8de303020b0473580e5264212fc25d8e671cd24a2441b91b70fda010c72c82451cb6) (ReplayFast.packedGroup 6 0xe041be855f04d21cac5e98bc917a21da440e8873076217a484083890b4e4b6c5ed4769870209a45e882af10aa25442ad8bcc860f21c440d83070761081e3b487d5040d0abe2ad82ae9be72c0c0978a7c855f0e041c282af154a2b92157c3851be5099615781e904c9380625d846c9bff52041d34dc38762490c91e4da784da19ea6a6c6dd0db62ffe0b3812695db2f6c5848139193d2996105821700750d3e1a78a9f02722992552caa51be62982552c12f02622f32534c3b1103620743fe88a91e99292ea2c8c748b9317245768131025e2ffa2e4caa5149604e453443359e0e4ae47a342698ac60cd4389826908764b9c9c6932484d335346d385c90b4e0e141348dc31922536c38e88af10ea17a46454df188ce4f826d3c3350a060e1439890b1063640e4223961a9a9b1cacab84bb989c21afa134c5030e621cbc39585d5248e3534134433586fa1cac19a85d51be10cd62ad838507020df419a4afb8d121e9a19ac7311bca0cd46418c1d0df22f2457d82f514e63c8c2b18c80866b0e9419a8da717b62b945e68bb9071a05440ee8a6102623bea6fccb09193e524c6624da782a237cc94981dd1df10cd61d2856106f20cd45dc8c21185a37cca2c4335866a2f6ca388bd8866b054417a8df31dca3c5c19a838d1b4e33126f9cdf315fe04dc5204df3827204bc53b4df18e161d126e1d0951b8537be133824305960f7a6f5c34307493536337858884d3140c6a6826928f9370e2ad83850702158c3408dc29bcb150c18d90b0942f285c65f4de38d2e491a6e1cbd519322c14a498cbc9b4f48b45ed418b830a163a091c1230315368e37986ed18c134ee6818d3a82d304140b44333856a0cca6c9c4a923d1357637b94c29aaf118c6ab4d478066542a487c90f10150b560e482d48cb71d9432d4d45893a3df2698c7571da910362d0840c9a3b18649e54cff81d245025fcc03f24a92ba615f91c28df71c5c37d4a278b2a3caa32cc1ad0cb1176638585d8943b023c830448981f612224e8c3012b2925ce2509208921f1d84aa749098dd2567a37dc6ed0df5117e2cb845e916f1d74a58486d90da56aa451c9d104c1227e07b8810912b03dc9f9488980c2460a443c1c7233921f613c922e90ef07c43ef486b81d64f1a426c6d7282d21168aa85e8907b179c2b984c308ae258230bc6ef0e39107e20e95d50c661b6c30b9301083e51da41dc76505e251ba41bc3852125203e7a094088fe704c48d3445d8dce11723f8c7630b3a514a051c3fb09de04c405147ed86fa1d9472747eb916a1f123f4c0e50bae1aac03e872926f901f603e858c8fc703942eb86ab28c10e4e1c9846901c9131635284c48fc313942b647db8c26429a0aac46702aa142c0a7806300b64d323e4c10303c10cfe0af833e8cab057c32a433ba2ee0cea3d9c5031fd9145e429851711351ec624e84c88f5f01b4035817481a3034432e47a78eba243a3d1c4fd08ce05542914797882616ea3b9c023006a053a3b8c0d703b10c7618e923a8eb703dc05e4745a1e61d3a3a1c62b010a4eec2014725895e11b234fc2b522851a4e712849d276d1a460e0805b037d19a63b885308cb70df49dc465981ee016c05c4655825e05ccaa191708427142c28482128c9f1ba4ac386e08c1f1a5c2e7c70b0eae1d322bec5ad21cd155667b8685174d15462f494470ae5153e25d93788a9b340c6a244dd807209cc16393fe8963119c97544a78c420402241c763222111763b190c688b3085ca3344498eae0b74a5e441babf653747ae841b2a2d10f6a51917328c910be3b282e70d7d0f0634d8f6287770e140df439f87020854978427f853a0a8c398827e86cb00dc012814c869f0d3c58d812f17f10d3e098813715d10d2604e8077059652621a2c09d09720392168c4dd224d0b267b68f1d02e238fa161cd1d0b6634c2147c76706fe3ff211cc6e92bf108d634483de83ef0e0c77741e38d02322a0efc6811969068e2358676830f46141c688b11a3e208434494a7075d059622693008203119c33e40e781f602da068c6dd0daa0d6a064c49f03a221da062c2cd01c900f65358a85071a29ca00ac49f01da11cc2b8817d0f92473c422879708b2002405340138e525702008c37b06c9003e02f95ae800b120405e40039cae000c00281031cbe0aac73182a71cba0ab473882a91cb6033c0b28e53001e399c00887851dea149429786591cd9004600281031cbe000c1548e5b1c663942007c0030556398c1538e5d055a39c41548e5b1c221c92001c0051ef2000c11a849f1cda130c0078e67000a03543ed81090a7e1532007c005093a4e92001c00f1cb6000c00280d71cc2395c1a493e2801f000c730845d0fb6378c0078e5903ca001407380d7000600543c291c9045a0cac00880131cbe0b448a48e5c8023003c72c81e5002a1e148e4822d1cc2000c00280e70fb6378c03582c31cae21dc1dd8010802b003c72c87db1bc6010c1a2400f800a03543ed8de3002a003c72b925d007a1e141ab8e6501921f9490e8839018a024c04a8e5d298239a2062c7db1bc6001472b925d06ae3994073806b23f603142218e67255e3892064c00502ca394c3ed8de3001e395c92e803d0f0a0d5c73280c9045a0b0c0af8101073d03263ed8de3000e389201ec0030fb6378c0b28e53001e398472b83bb000a039c03580151aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19841d4898502be45b46fe83391ee61b2429a84a90f720eba330c8ff00f21494089807306ce0ecc4b587e113f604dc22a84ef1cc1181617a94b28c03522c1c545af870a425a1c5c07700e609721b9c0c301010cde03c807727d628da164c38925dd044e46e8337130e01e403a80730052007408982c90a1a054c87c83730bea157c1c58967141604dc7728f190a5e3c7a1c5c55f0716532c03a80770c010e2e03a801d005214340a9855f2206229c3fe954912a6057c4c88ee48593044c4c3807900ee01d40398029003a16bc302894d02a6232c87c837323d6157c16489e5220a229c45887fd10420ec41c4835912ea45c40af838b02663da46fd8f51093a1a7a302c113076518064a0895306b244141c48f128b5f044c19b89f70767156c2b280c082270cdc4c380df00ee3a243028fdb273a1d1408983b313f616bc4ba83a91ccd16be03b807506b2581c1c48e6f13e90ece37483b31cca25d21d9c8cb00ea01cc9ce80771fb6440c45788b110ea208430084a90cc2157cb0889a113d216bc79d8e170bda0cc4078826b07651986014801d2752053c9978a2f0ad9180688188af10ea229442d86f3200218042b689e50b9a057c4f484f50a6918062af85e91341044e3a28605275204a403a8e89066e01dc08990010c021d1c1ac86608e8f1804302811320021d1474493a902520cdc3a3939b0cc319842af89a11eea17a2330c56d1cb6173438e924113fe22944bc84ef02be4cda300c60500ea00a4744801d2752053c99780770dd20cdc4c380df0c023fdc1d4884d1f2e2424ac0856c8c0301dc03a838906b226ec1c6896c822700a4744801d0c0a4ea40a783370b4e044c2b6859f27b218147448337022615b49d4932f0dd21802089c5a70e8a18149d4812900ea4e7403b8fdb00f24f3c3bf81130e16155c276851310ae22bc881871f0c8219844c0477f80f201dc03a884d2071044e039860500ea157c4d08e170e8a4ea40948f750bda03c479d81cf0a4a4e7425480771fb6037c1d48ff7056a0cc48e588c70e3e47644538853022509ae154826a8e8b0cdc4d94605866e03540f087450c0a157c5054605866e3a243a289f70c0a04a44c3807700ea1dfc0af898306b20e249af477f82e6552c3db474581aa07640f0859f07061ba4af8877f0e8a0cac4c380df07523abc0af89948eff03543cf474581aa07842af860502523a244c3807700ea3a9c72d897712ea1dfc38e460581aa07641c181e122fe0c8c2fa86050abe1b643a2896d130e037c1d180731d5e24040af838d19553abe03a8f67071a26ea744c0d51d1215940f04e89866e261c070807700ea4e742ad85651e763a24505815f0a5e260c800835927361d1c2f04e8980ea268479d939d00ee3f6c7388e891d4f0d649cd83890dd63c6a744ce5b0e3a22bc43a89770a5e17a2738c33124c51dfe3bf91949cdf191c68f4e6d82920e0c9808e6b8dbe0c8a734c6f32885399e1c68ff686d3158c2b580c0866f0da406f80d500ee01d49cc83a90ad6158c4d083372c2607847ed8ff706623cea732c70d2735398e4bd86db1fd939861fb85149cbf16cc1974e5d87ee115272dc6f10de625da72cc6770cfa395e16390ec99131a046444b69991a1a145b44e558d062db2350d25701de05da2e7c6a12bd2173a609c7270d6d0b6616c8444981b02640724c05982630146064e538e4e1cbc1e94e518eca1ae21d5c3a328c20eaa727c47b00960f5c220952b0801393604780951d1139262c084b92b4d368e3788da29c8f126c23984c7249602a2722d1010a45390ea9694208b2310dc2c84e399c723e042528f849c7312a42518f8c82ff471c0bf4cd389ea334a2f1c5e30bb5142628585090075178e2f187590e9924064808e38901b0e0499e407f9a8a203403f4b098136507a445c0ef11161712577caef1611301660b85bd18093506a708d409c7f1b9c8974e35a2064424a324e3380e60154a1c4e2780b21082708d13b110d383e049808f1d5d38363b1859d09c2382e35f849301f22ec21eec75707b938261b3917e99fb1b6436e865c9763124c9fd848e92e325c467e8685176125c634189709c0f1a0c6fcc68116bd33dea0685da960f12ec9bb476984de1884ae8426984de18840fe400b870a002c2b18b070abe002c2b18cb904d2158c005876919ee425469a4cf7801609a42b187690e56292e340957119ed1da63b48e070272143400583850ac60df43958e0910b2214c401887122e230b438985e92102292c2d38df907421a5c7aa4e099c0e1da409c89509c0f002c2b1855b193930ee37a85ad0e7930c63408cf6949717a484085a70e9e33124f7ccbd0d02324219dc33b07612636a9085568d8730ec3408c308017156c00542af83360aac9ed91e123fd002e2af82af0ed2002ca2c8c9680171da4157855b0d860e14a2c800b15fd1b0e2ad8769055e0df452542f798e61a0463e400b801601261da925710361b0c4f7400b8e560b3c024800b061e200413fc875293617b2005ca69055618a413f871d0d860c2c40087d110ea06540cd8e3d0bd217b40e4849f08fa21ac005828084ff229c45787cd0ffa21d40cd82f70bda11f4140404994d20aac167872b04ea1c7c8cf88a7115e07fc3e68875032a066c2f485ed0392027c02480eb0986127c23e910f131a09fc35e4e0594ea380e3408a7e8ed3) (ReplayFast.packedGroup 6 0x388c32089f5086220d43de8869026e258cb0789810de6056c8d2833129be171c70c8735074d0026292817501aa07840968231031e038403c8171003a06f43ea87d7105e1efc3c38bf900123c0c80b90111d3a14c40d2901d1f424de40e38111067100262ad8525022601e40148e250012010c0248eff063a3f3a024c49d0855007609681710ab614944c380d503c2005418c807900e601a4014801d060a054c534804928b23bfc78181cd056a49d446592ba837b04b40b8855b0a4a03540f08015022600a410481bd0032001c0f286931e060c747e941bd802a03540f081750ab604b40b88209022600a4102826b063a3c0c24e8745037909ae7e9849d037a19047eb41bd8ab6149418c8337037a39a44fa4205840a0052104c11300f200a477f831d1f9e0794102c04304d608120bac07900e63972016c5db0a5e23a200ac12d06321c5c11880d500f201dc039801503c23f8470a81711de600b47f281751fbe01141eb86930a4a06e62b68149018105d606a81e100ee01cc70a80791fc20c6438b8113005214846928fe90ada0c7418285251f96010c71583410d261e1c33380190fae0822016c0d503c201dc03c8fe113420c64261844d1fbe00b43c2882f02ea1bbc7f14175a82a364c197402d81aa078403b844d1fbe01cc70a8d7704622fe42e28e911fb206e49d686b4802b139409681750462167c2b28077002a13cc28a8171005a3bcc7f38d77265e17cc399402d8bca063c0708077005a17d483a8f11033a06b47d68ea9038e044401f8bf927021e1423784730f7e0d54837451580ee01cc70a85f51c6113ce09681750462167c2b2855f0bca0c6419b811300ee01cc0e7852f14122794377871d114e214c2798171026e38546a8895327de464a279c9510b82219c8fb8f7d085613cc28a40158bca063c070807900ee01cc01690691c5a3f840b885f51e1a41ac0ce81ad039e3ea47528111007e2fe400a93810f0a419c23787bf06ab11b419cc56f02f905d603c807702ea0ce424e849f20d617d47f0433980f201dc83484a91fca17d483a417580f201dc8f585f11fc212a47f3412d863204b4377871d115e1eec03b807500e605d46fb80791ea6035479b817303c247ac02085e50b623d5a096c07700ea01cc0ba8df700f23d4c19b80d500d226b419c8f37114e22bc0f091eb0bea214c3dd855f0aca3d5c7ac8173141227d4078849d0a4e0104096878923de0f5c2884175866e05d44d54339866e0c6406a8075005200748829103141226042ad855f2c1e27d40f0815312c604dc76f417586321bbc38e88af0f76035403c807502e605d402083391e7e07848f585f50bca3e0c7c280f1093e0d5219cc3190dde1c7445787bb02e605d402080d500ea190419c81e123d617947c885b181e212741aa433980ea3d1a18cc3370226035403c807700ea16c419c88fd063215942ad83b303c2282c1b3860113050ce619c81128b630ce451a4319863226842b589b28633179418c856313650c662d8811284d71a0c1044231866e035403c8077005200740ec83190ac6156c0a7890b046228d447e89f702623bcc3a28efe84630c642af89a11216261c2ad833700d208c413586ef24ae1c7445388af11621f3443a88211c7a17a42f686618762127c07982ab03a214768f286850f3909ae47c813113e908c618c855f1342242c4c38029003a156c0a7852501aa076403c807700ea01cc76f8ded1de63bfc1358f750bd217b425480f10a3a1ee43bb878924ae1bcc118451d8dde190438e9361114e22843e6819484d703540ec80790632261c014801d0ab6053c77f80771de601d476f826b066e044c4fa864106ce4d84198897484d70c642af89871216156c2b18337022601dc03a88cd06f208ac13589f511ca25343778f23275e29a2135c0d503b201e418c855f1342261c4858029003a156c0a788cd1dfe01dc77980731bda01d476f833729263dd44b188c50bd217b437781cf095203c413592568633242c46e831901aa076433089a10ad60cdc03c807700ea1a7c4fa89f713ca14744c39105115e1eec19b89f50dde232c014801d029e03540ec811300f201dc039815f02b225d41b3894d119a513c3508ded1de63bfc2138f148d3f0c6406a81d9005200740a78661134215ac19b807900ee01d40988edf1de63bfc34f8a350e8b1904783469f8262261c08994591ce21fcc4bb836712a5198608985e50b6303041ba856c863303540ec83370226261c03c807700ea01cc2b48565076626841b38319130223e45048a350de6057c79b8df51e7e495c19785b10f710c661d9856901aa0764089807900ee01d41b38319130623f4505860182be147679b8f3f0c823d1a18cc565134201e403986ef0e3a22bc43a83190a3a580c2f643198766044c33083190dde1802330d3190dde0ecc33086018c02261a330c11306ce03540ec821d042a19844be8683125d1986377871d116220844c3807700ea4d0c93183891122199c3ab8a3086d31b7c291433782260cdc4d9833986ea0da219bc3390c7201e403b865f0d121d8433093df279e169c3c183368cc301dc03c865f0d12283c68f83892b9a230219cc76100ee01e432f8689130e0ce41c495cd137638d44b6433980ee01e432f8689130e44144588821114a216c40288a710a61bc438b863901be01d40398d1f11fe)) (q (ReplayFast.packedGroup 6 0x1ae241ecac9107a34523f9cac91a2a1fcc59848898e2208fc477487389be1aea434c6831701219e2d186df098a10647b5484d828600ea068c711057e0b04068483da99630622e5c5cb08d21622409c9d12b4917ce28285f29013045c0a74801859e559a3bbc5ad05ea45e445c877711791fa61c294948fc7057c40447d98b364d4a354c59d047105962d281648d4f1a9c35480e48f8f4d743e3880a80ef0b1403b42f185e245aa2e8ccf726b907b62e881ec8faf21842bc41119a621d2c08880768fab13d4a5f44fb89f617ca3e3d4ff07451f0606c81d88f7b1ef423984711d711ef685c847b1d791ee615390488a2326a4288479fa352070a3bfd1a921dd1db60ff876c8eef1ff431483088edb534c2d74761a01a54023a3c1491c111d163b983268b9f17642e740bd81f202f2360c1ff05c616ba004c0091c891a860048b088d3f002460645098012142233fc0091c85193e00488888c370024532439380120e4a0b4c00902d1185e00487e2883f002420f460780124aca109c00904250d1600483448c03002458e45f38012186a2f8c0090c9d0f0600483c08b9f00242e745c780124772007c009001d17060048812830300240c040c5801203122d8c00918fd14d6004959c8a6700247ae452d80121f62293c009163d1456004915e8a230024af444f7801257d2279c0092bed139e004941c8837002420d44e3801256ba26ac00926a90896004822489970024ac344c58012442a258c0092a81109e004955287670024952438b8012483a1b6c00928550d560048f268673002478743378012181a142c00905090c76004904e85bf002416f40e58012039201dc00900750c66004910085d3187ca97407980121d5c34b92ff08ce12c403c82e904da3c9c8b587e885d31a5c23384b112f614b436a82c51a6109ae1bf859904d657c203cc00901c6036403c422b8d2e1d5c977874b0daa08aa135c009127217343668f2484631ba48c940d58d2e173406080d525de08ae3869149073108261a5816e840b1a5ca5641ed80124c6c27087571e4e4b8a0f5c6d90dba0bec69887df073106f69f883f7107906e600492ff0d2e1d5c36686cf05c634c41cc88f10d7a0b14271417580120e143ab911b05c64c449a386cf0d2e23c413684e30d7905961c280b52ae6070c22b94f282bb08fc68e415b898601ca0acc0090eae4264273946282230b142968111219101de9758077073104b61ee812d0d6d04d600486970eae1adc1ee92ff26fa19dc82786d51a6104ce17183dc825b002438687c7209e1d2a089c9f922421312088c6d72b4e392491140e18c321a9433f40df80121424475803a81ab164c2e686db0daa162433780c0819700243e040c18b9a46f203cc4690fd101de30f892480eb1a5c8174073a2f617b2034c009028a5622024c009016a16bc16d82e90b4a070c60684d508c23412015cf8f02d50026004802b06ee0122016c3d707fd00ae00482ed00ee01cc130800906d601a44c1807300ee09740ff88fd005a259c01584c300f201d41d989f7026e0c34400885710ea254450d80cb134208ac06085031319032e2af9391141501a6016802b00d213940154069898626841d9800906d617b4438887310a622a438e86c10de6250446c94d112e900ae015802d801201dc039837104c100ae015800900f201cc016804906d62504379871d114e2294457885310b621d41d988d5129a01a44d0822b0ada397403c80750a2213b4065855680d300243b386f30766157c4a6895309de4cd40af890326a214d2016c02b005a0024034836b11b20ecca65897480d301dc0398260805b00ac03b807306d900ae016802b145900b603c807700e6115412e84130432276c342893a805700b4311800900f201cc0158455071610bc4e740499ef60022016c00906e23dea014d139271d007637395ec802b1654825400991ba044c19b83190012157c00e88af0f76229c3fe8565025a00b40af802912ea0d9c4a68015026605dc021830e802b00544c38113066e0c64004855f003a22c44108565005204b4016815f12ea0d9c4a683b1114e1ff40f5833323921e143f2884f0fba0ed446589f502b21bc4452885b0bca01e4039806909961db427b84271c3614cc8f58e4b01e6127c2664029825a00b40ac815f06321bc408983370012157c00e88a710a62294118859f002a01e4039806909de46540b8813500921ba41c1802901aa07b419987dd01be1db42138e1b27de1cca06fc367118d035619b80090abe261c18c8f130039012618c83370012157c00e88a710a600b48ca8137128500b6004855f132900a65048367273d007638e91050dde2822004c015025a0c6419b80d51342078400484c3003a156c01481290bda21cc7ba88a90c2e27d2014c0490bda21c4439885311521c7c8c291030c8228dc4fa89812c22583c50c951f12c5007600480d503c204b418c8717046203842b680c10372059400e804909fa00b2004c9a101aa078409683190e2e08c400480c10372007488288af10ea012429780290bd5012603c80731e7a386a014c319130e002406082310e2e06e400e910511622084096815d01aa078400a8073093a0ed493a8f3525723c1a00ec015025a0c64089898706ce39c44bb400982ea268406a81e1002a04b418c833701be01e403985250ab6002470f8e1b093a) (q (ReplayFast.packedGroup 6 0x523267bc8410782334a06ec8e701b90ca619082fb065233dc1719311291a213423292d299ef0ca428f86e91a86114c67b4d438652147c19082fb02964d2c6ab8d930c6e093435d82cb1a85364e19082fb0dd2096cad984f919a5355e19082fb04be098c31b82dd1a874c9412149bf8b3a485a3cdc0bf1f361e6a06ec0dd03ba177c80089a325be26fa468d2e9012e026487c803d1f3623422a0c5410e2926165468ac71592061c538437bab1a19da0c5c0370b2a11ac0c54371a67e0dec1b886e91309163e235858e930b1d9417689850e6535069288d368d4f1a9c32f4d3b8ada344c0044d39908219fa696c4650cf9348eaf180ca9a2711441304d0faa2a162a58ecb1d1a2645e46874d1d88a2125a685c2c31a7216a46954d038586350a21bc43707de55ea2a6cd030a9a34ec2d48d2c8be73fcc30c944d0be600ea1e9ce7b1ebe09e47b2416987a605a41e64cf78d6a098a26dc4db21b52e7e5cf8bb699db39ac2914cd599aa18fc32090c299ab415431e905e99a719e433d809d01953346031896289b74bf426d4cc3806e00940a74c7fa0620ca262fc0d703b5232e17c87111195315e020803f0005314e36e83f4986b0c841918061225128be5178328981b1c0c1ba8298977313840f693d89727355c2624b919866541457887190272229c4298c33232a30d25becf39091d2dae4a893f102cb04a40b242a18136025c150829e96c703c404049ffaaca27fa299c147028214ca58fc95b09c6341258ecc5318ae316461d8c5096131d5c88a48a388a6228a11cc75704712b7e15e824294d308742dd487d8eae31a2068c2bd01a101261c28048829303a443e403380660522532c7571bc5149e06c8526949304147504a3781223932206c4ff08191e8603887a0946b01ac8f7474380861d0a4c3c6f30c911e8e2cb87a2883f379c20f452781ba149a28ad30b0a290896112898694631044a664a2f80c640c2516c0b308b1286e8a78b629433018c2104a0f946642da435c08f10d5036e06d83a694170be43888367047e0d7c37481672372109a504c84d084e0ca229bc15f0a6e45b24ffccd319a1113e0ea859f089e045c877416587ee05924fdc72b05350a4e149914488071114937401b803620b420149f98de21bcc62e49f7882e50da4facac914e20e3454649f3882e16ea4f4c45304c127961548a149353199c4d448efa8ea23ba4edc667183126ee3408c4c93670e1405784589357524c62a49a993e6330a4d0c66715592656221855692fb1bbc4be42c3858616b46914991825a31b43338c6e91fb137c2ad85a1082223f4969488185da098c1308881059639420a4c149070639b4191898d883210242654069930e086c1068068930f0e0c1e88329028a132a034c38300d2132c191474585f61d124c2c8a125c21afc0b483d29307136435d4981969e1a0c62a497d8de21bcc62f451d8a3a0a6a4bcc0fb053d1226149848889f71b9c27d497781f6525a4bac689112125b63b18bb892d7136435f4967a1ee3c243a5427b87be09ec355c6ab08d9258e08c814e92a702b4249494d8eae1764351948901c91a8e1d086a32c15250610e92f0843f087c107803a825b04b492482ef138624be00083c08feb0e1c22e412d8fea3f4409649038dca184c68547f58e2e15b409680010837106c01b802129ba1b94309823086c3113497b42d385a6001c1b087f4907b43dc35b47f38306049a28ed497053d122624486ba89b7582421781690fd9117e22f85e08463131433f412d825a136c2b289030a3a1fcc26d94cf1276136c2cf87630462292441e94cb12131a145a1483da9962fc23f9c4db0a3a240c1ae87f318fa242441e47f38ec6445228ec90309b6533c1ae8889125e2504485851d0fe5250e589868515bd250637d876317723834167845708ce495c4a047f38fe634a24a0cce719aa2c345468cdb19be04c42de885092772e443428cec92172dec3428cca9207136ca678889121624bc70386fb120524be2af84da9217199c26d94cf06ba222446349098dda240e3b1948b1771240626f85a125a61044ab888fd9e7253c424b44db89b604b63ab80010d2e04b2330c71d1162208445788750bd217b433092568b6f397c65244db8b6e32d42db8cbf11fa29fc4d384da91fb0d7463e45b78cce222447e85b7198523fe3408a988b6f2224333855b0b6d23f633388891936199c44488fd17ae0e7c3418b6a91fb199ca658a8091d31a0468048c78d062df23d7c683176916de8c288af10ea32dc8168ca68a3b1bb492b82cf2491136e8c288af0f761ebc458882110ea1bb42f485ed24ae0ec42dc85b701e60e3c28e435d8eca00041ae88e907360dac17688c71f4a075c07284db0d7d23e63418b92918f0bb400090ab205e12d446348f1804202ea474c35d06d60bb427288e886bb0bb43b286bf11e200041ae48f186d60bb491883cb11d20dfc08281da91df350469746918d2202ec87748eb889a148a474c76521560f322c7c4fd0b2a062c08b858e9197232c1af48e58d2a1ada120c71104810d761cd84d884830d6c1ae824122d123761d084d891b31b9c18c853489b3136427480e491ab419445e48cd87ee453a465c2f9069605ac08a8322863b0c7435b484d82962132463c4eb01c917ee3b185fb0d6d23163b18f2891831bb42d6915691431ca435c4891859e) (ReplayFast.packedGroup 6 0x28cc7038c2924c6242a051c371009a0dd4282869d0b2e119c21d807d0b4e1a0c051469d809a0dd428283710d3a01341ba8e548a0b0dc438a8a3309be54441d281dd0a0a1c7445888210e42347c34486bb059e231c80545059852498c63e443b8876141428196148e430ec44344715a5ce1a547f9846109be5534aeb80e48d3b34fc6358d4b19ca34d42d689dc8b831a0c52945918d021a0c5b8450598d6352c4ee8ce489bb137c265c411122d10ee69f8c6b1a9633944a48d2683ef07dc2b643f591de4b543408b8487d31a0c5bf43e38d022a721b4c7450d4e27844e64323881221320fac3810545028e5ac8b7f13ba2eda03fc6b306461152026c07f07020e0c398872b009a07d405184df23e60c967e282ef17620c4e04e821d8976181a0fac21d0c6a1b7419240a380fe0e041c180a3009a0fa41b883a506d24b440fa856b03ba11441fa41f581460da4968804d07d201fc374843b08a20f8c2af820d04360c4c38a81f488770da405192d100fe0e0421d8e2700720f94504443b86e201fc1c181dd014601341f483a507020fd646883e3041a109c1f3c5c114110f8e19282fb0bf50da603f837107061594507807f07020dc44ae8a3281bb0c8ca9e40a386e201fc1c183a50e560e0439883e901ba028c2b58a69146626a206ec4df23e6125c1779227248a02dc01185fa814701fc1c18371074a0e041f4804d14d20374519872b087649244e184e50abe1a2419184552a7a02241268325216e000426583e308d60da405190ac86d3381c4c240a3874a028c490902b1979028ea888d1f1a6e42bc05143239e7243dc01c83ef06f50376026807f0e620da2026c07f0706013418f83e907ce1484026c07f063e0fa41b883a507020e0c37485bb01ba1dcc19185e50ad649244e184e50bf6539412695b30d1202242af844b05a2202438a89630cde013451983f512e242cc68f90af0f7a34021fad0d320764384763908900a203b498e8e46864701fc1c180dd0ee60c7c2dd83e906e20e941c087310e5617ec913844b08a6496424b8243146642dc8598e0703ba401474b8fdd200e190472740dd8aca01fc1c1814b07020c7c0a185bb062a0fa41b886e90ab603741fa856914660c8a1fac72b08a61ada191c55b074a146c1918001216d037606e826304be032c133867d19a63ce43cd43e980fe1cac1c08695264a239431b943287cf1dcc22885fa86d30da4291820d04361ad21b4c36906490ea660f838d18e5048e35a852280ff048c491807e83eb13940fa845507ce4ef20fac3ed03ea54ea069c0e3075101fe091837100fe01a4adf85a50d3901fe03f81232a9a009401b803906e24ffc30f867719a611ac06990d1042a0b8c13685910486096a069c0bb2b66228406943e38dbe314a069d1a92a0501fe1b8812300fe034c1f485a52b7e01a41f191150d5e123a1f4c12307d21a7403443e9824601fc069803907de48841bd821505c6096a069c09d07d601a203fc12300fe169406991150d5e124c4b08097016201a401c803707d20dec10a8b1f0d6616ba1f8c0690c3e06ee26e8d2c81a7048c03f809d08ca01a203fc12300fe034c8c586d90daa43441e8820d06f5034e1b8807f0246034c03481bb21a21b7c36e83f508a257f2069c09b003e00bc0698d4725d256fc2b6859924524f3467b41bb824600cc2b6850500fe00e40dd83e906f506ee30f83f480ff01fc3398a3c80ff048c04e806907ca39b437481bb07a24db403f803907ca15b4381872107e11a9e6118caa87e31a6ca9e82430d6627a203fc6e90cde048c04e806903764db41e8821d06e20fc43878525007219cc1f2869b048601fc35988a280ff115407a82530d120e9403f84371c0e26348578d4880ff0e9451990d921a6438476386a700fd0fc61f28c7e8377048c04e8069004a0dc41f894031a16114c8438a490d66098c18b81ba9a170fc4a018123013a01a41f2837108aa022c07a92290b32540a4c6cd1f12e10fc636c8123013a01a41f28e6d07e22632611cc2318ed0fc636c8123013a01a41f8803729dd340e6858d02927724ec3408683170531fe382936e984311ac1fa4adfac320a6a517c6951385282630f837a8e8b327c63a838d184117ee1318adf04bd0c8631b865e8317239c0c58a0882470c842b58321024617ec10e832109ca1d8c1b883a50dd2403c47285fd1fee10dc80145fb89ca1d8c3748745145e31fc044845504be48842fd8732814734ac5998bb51a02028c68c4b1d963a346269bcd1f1a2a34dca228b3099db1a0c5db48c7aa22199c38e88b110420ebc463432186e20e940ee8321042a08745198ff6887728cc507432182460c843a28a2f087631fa507c3a5135307747fb443b81121b74131825f057a090c21d86d9131b462c2b6443b8876520c3cdc6b308a9048e2b281228d6b1b6c42083188d4f422485182791d8d10de50b89a913990ca61d28a0e8647032c34a957a82470ca410e821506e210dc191812308a6112c2288ced0e5254f2091c55b05fa05b436f81dd01ba43e44c693f7002a048c3cd4437865208541b883a50ab615a410e820d062e146c21b808b089609243538001141d10de2ad851f0a42146c1948317028615a4106837101ba213410d82150dd210dc22a86b504c218dc39986af19a51a9e374884d0c3e1a9cabd479b874a00f43cd4d4385c6)))) (q (q (ReplayFast.packedGroup 6 0xfc417d86d904722034192897106be09ea1f8d53f00aa08e486883f0881f14dc37584268473103c1b382388a331c9435b44278daa0e62207c37507eb01541f8c95d12e10d7e2078a68864b09cc3ef80e30d5a178c3a943238cf219ec30f846c80ab01541cf8239814608e434b82e311410c7e56f867d0cf20094355412382e2000a02ac95d0b72015434a85ab121e2224026406989be382a02ac06900aa1e6c38a85b90246156c12cc259048a25b41f8823b06e201fc18f8676824701a438a85b90246255c47e41438d3a06ea091c06900aa1c542dc87170dd201fc06ec31f090615b203fc4df22fe46443988325215501a638a85b901ba255c02a820d0f36086c35a806904b204b403f924904c2048c18f81430316114ca6383f482471144091407f81ba16e438a879b00aa01a412c821b041a0dc4177825325020d7c0a1869d19a60c8c03f435f8aca04b48c88123089a3f1434483f511ce0f0206ec5b90e2a1e6c02a806901ba096610d820d05f20dc437487131a720d7c1ad861f02ce036c21340dd80aa083410d82590e2e15b43f0876301ba270a034c05500d21c542dc812d0a31048e8c8873102451466122924906e2255c0ee900280d30154122806921561c5411d893709b101a6374805504361c5417c820d0f36146469c861f047616e41b88677126e01a233bc2f9186a163e1d390348a3301541228717249215b21f3c5091841096696883e70841015638a85b900aa09642ad837b85f20f4497890210dd20dec26f87730e261cc428c809d0cde19fc66894d886f7137c7e2425980aa1c54978872b05f216e41e8890100aa1c5497887310e560be42dc83d120421e6c12c84df23e6097ca728d1c84b31cac12c837b0cde137c28cc7310e56124ca7291f286f71c5c3f08fc484b31dcc12c812d06f619e479c868909be08a437d8129100a0fdc38c88ad102e229c42985191932175c47c40558e2a16e481082f900aa163c0a5814326ae24dc065458f8e2a015438992f10e560be42dc83d120421e6c1b8877319860964325858f0f7a19dc6ff903502ce053c00f8b8907811ef633d87251f89192e17c83d10c95163e398823b074e379481a40558e2a16e481080550296050c2c787bd08a6097a3dec63719a619de22987bc8b1f1c542dc902100aa050c0a583710f361a7406582f925e21cacae3858f046e0e9c45a458f8e2a16e481080550286052c1b8879b0d3a032c978872b2b8e0be41e8812d007609cc2c78cd30d1215941facb3d235623bc34183f480ab1c5497882f90b720f44810879b06e21dcc661825914322024010805504be08ec41587bd0cf20e9c33b482b8e563f1487b8804901316e438a902105f20f44978879b0e2e0dc4374814f0fc204543958809198628643958fc50f322012404cdff06b1201622a824d0d7d06ee06581bb00751ef6359826284b318dc3ef95b304b20d620d1ccd30136032c0d1803a8f371c54390c6a30d2e1d5c97f84d90d6d1c562e380a28dd7112493e45c78d2e1d5c35b954d026a11242e346a98eae24947aa92ec8d3b036c420867782d6574a325c2f906b60dc4810924f06be0966a0782588baf183432543f187060dc42d295bf07e116e62dc836701461a5c37489990d2e14dc36a83990cee1d5c34b83dd0d6e56cc01c87248b730d9c05192ff06e208ac2eb860707b904463ab86970e16299408845378eae1a5c0884505814607d634b89c2814725740fa94cf014507d61b88a33014601341ba86e903ea14141c0848313dd141602681f506ea0bde72a8cbc83eb028c0fa8a2f05ee498c636955518dd0bde0518a2f03ea498c6148c2b0cce370a0fac37101461d8c0fa86a905ed07d61b88c7d0d062d72051c04d06ea0dc4051821505c607d428289cd0726285c29b85b9072626f44dc8c2f0de619822dcc09f071a46143408c1f114e22bc05a87cd10ea2bbc84085e9032e40b461285a702f24a5c35345378726320c04f82f7016a2bbc8c288af10ea229c3e685e9032e40b484085a702f21a9c63c929705ed141602683750a0a32e42828cbb06e2141429b8c7a8a0b01341ba850501460b8c10a81f506e20e946408cc513de09d405a81dd185a26d44d886f913ba0ec40398fef0b7220644b9932a8a0b028c171821503ea0dc428282f70a6e498c4dd8c6c8a0b02d41d281dd0a0a14dc9b092631f9a18a463645379e264612282cc832346347c2d385ad0d12398c63c40a386e228cc0514393997620ac63d40a3814601341ba839312e110ee34a83e98c32546a1c9c0a306e20e4c1f485912a223c6a1f4d5110e3a22c441083b112150e4e0518371264a4b9c34a86190c6e4bd4a8d865f0dd6108c38e88a51162201442d882107260ec42c843939852498c546853719b507de2d2850481470dc402683750876028c4e681f7197a445449e83e907261a743418bac8d3b1a74676439389be575c1c9469d97660ec440c91071876556a1c9c4df0b4a119c96984930ada02ac1c9450588ce4d141c9443b86e228cc21d804d06e2028c0fb95110e3a22c441083b12a221c7445291070d062e045bc8b4b2346347c8bc85a70d12398c5bb443b809a0dc405181f72a2230a438e88a5220e498c6708ce72346347c8bc85a70d12398c66f41f786ea4c9434a86190c6e546c26f8cfd2bae49f40fb40a3809a0dd41b880a312e2) (ReplayFast.packedGroup 6 0x3bc3c9442780661a0457e8bcb292632120acc7630e1a1a5c97f8158880704e4187862d230d0fd63418b5e86f7186429a427f8eae09fa0acc6a302b21d2a13fc6e7277214da06dc0db0731051607b827f0d020514000866706f60fd43798403084e522c1ee44278de633ec4ef89e30cc1103e5f9890f17e9100e667890f19990fd662583a9921e31321bdc66701ee00cc38b83e707520e341f882f50d062d7c171837b0452454440387fd0c52528a1f8cbef17e638bc21d8bea8753199c6648ccd0876331c1d48e2e87cf311c625843b1cbe310a0a2c6810d0605141f38c93183e1bcc38d88b11042534c1ee43e781ee2dc40998cce80d32994034439f97ba2eec5f786f30e3644c445788b1071a21d4410804d17e90cb65e08bc50876243c5de8e5f178d09fe07b827f0cce1a040fac32d145e07d4680432d8cce28bc0198ccd17e6312ca6789c316be1a24100843c853700cc0fa8c1a84ff051434081f51925051607b8735074a00cc38b83790d020ea485b40f780ea03da0a1c143182904fe5ea8a7f1e462c1207bc0331d36051407b812d027e30645988c6d0de60bd47918ac882872af4596931f18cd04fe37680f7025a276474d814500661d9417686bf0536130c7f140f7828a03dc74d8cbe81ef050c0a289d91d3603dc67c813f1d36196c67a85ad29aa46ac26188e2827f03dc74d8145170e2c4c0198bf1247a229c51f87cd025e4b240cd40f784fe48f445291071ae6050c32d943f05da1d9474d89d9028a00cc07b836b05360c9409f8c0e85372af45968c15130e319a13fc2ed0eca276474d8145247a1a14457827f175505160a286670d02055409688e115322c544c38c4a82ab00cc4708bf2828b05540a2832d0d02276458b82e106fa2a744c38c4d287e0a6c1b580f6865b051474d8b3c828b48f4452910702861a0c3408df90cb650fc6b982ed0eca00cc4ec80f706d6322c1928145162105560a1803313b22b5c019923d114a1a041e891070eca0bb45f7865b0659050e1cf814306d604b44ec80331d360fd40aa439f82860dac0968e9b073e00cc0a883e6873f00cc0a1812d07e251a445387cd0d02298c5f48ae707a204c4a5a943e828700cc74d8143205e1a541cf8e0715d64f04a2c8c5482870bb43b2803313b23a6c35f902f09861a541cf942d0e3a22bc43a81430bda30521fad43f01ee35ca1f8c2ed21e10f9e5758f2082ab28e40aa893a87a31a0c3408b3a873f0b841be943f08060a6a1c1c59d17710bc63b282f084830c04120437b806650621bac55b12010bee019925e81bf0bec06f4371831e2a921a7c18f069d0d9e5ad8ae3168e192452f4143947e1a040a186831676261c56a435fa61e167c2e580e4827f0d7c32d8cb5027e32ba07bd0db0fda44f407b838a86bf2c14a498c9886b71b9c3ec432d97da0c969ca94a911810c7e3418b8a862f2cc40c58c1885f7026404e858c85ef0dfc9d042db82e23cfa164c68906590a4e309867d160e0f7a132c6db0a664c0212cc9651e41086e2d18021028e1e7a0f5c8f103d508560ea859f06fe1a42106d5752a1d07ae0ea859f089e1dfa0c5c13902ab4c5ca2b871882971a5c1ef4145988a2fb44c38a9482871a043418b4c827f16b442240e196ae1a1462440dd839e21b206dc61f0d2e1aa497540a38fde481c132407f896a12cc3a8407780ba0a4a034c6970eae1c2c307831700ee1d2a02ac0d705b60b1428e829f09161af2026c5e90b4e0b241d840338e2a0d9c17c804d047e0154019870f06b60dc4034809b013a038406d4069809a0be43878367047e52ec0b38a0b00d2243c3254069829613ea02ac04d00661c5417c83670dd24084106821b0be500ce026803306ea3034381872b0eaa028c17c823f2976464408a95a4806700cc06e856c806701a4019806900fe13f402a8215070243449a582fb0315015602a895d05ed01fe06e8069009a0dc403f80a305f21c4411f94bb06b6569406d924f006a008408a88cb0e6234ea03fc04d0e1201a4374813f05f208fc03f413f81ba01341b887c681bb1414026871105f201a411f86e900ff18644094069809a0d9c0518371101611241d1404d809a52dc026953f014501360aa80a306ce0e7c02680dd00fd0136026806907060dc40aa80a3073e0d9c70492f1028a04fc106814282ab01a4584804c81bb013403487471612028a034c31f014601a40f58367073e01fe026825906f501a60f5804d0dd201fc06e81eb1d360c7c05192f10e621cac03f839f009a01540aa8cbd025201a422b8683173e2e9c4288b9480ff013418f80a306ce0e7c03f41eb863e028c1cf81ea863f013413dc697133108e63ab906283d723f40264111859a0e9a026c111070608e402a81eb009a0e7c4a0827a83d704441c182390dd21d5c9d0813303d6103c1e841118472044402694b704720444026839f07e909eea5b8970822308e4374827b02220e7c10a90d1101a1b7417d831f0ab64c0c3858cc31c6617ea18fc111073e0e0411c90d10dba085418f826d06e209ec3858316822309ec3748110862f0e8c698431589761d2a17ec3e7007509ee1f8831705fa09ec0a7805b064a0c5422c432583d60fc218bc3f1047220340f5427b87e20bf417d86df047209ec0c5838103d509eea9f83f1047209ec18b83151a8609ec02a83f1062e3a6c4b8427b80aa)) (q (ReplayFast.packedGroup 6 0xc56940825e861b119401d41f383e600ea164c7650822445a06fc5992ade037a145c465080e187c21a42599742297c5d78b5b2a522ea210ac62b061907d6190867883db0d1418a41eb822e34920c5c1152a71055610a81eb235105163418b6082671d94176902f0d7e1a6cb0684d880f300cc03c40f78aca055203cc0f70266275403c413380f2036c13d80db0266199c26f8c1d18561a5421d86bb1b46522a07bc0db04f6036c09980790002199c07b81450cce137c0c58bc917ae1a541f486bb180a0b3c9a78bda8317199c4e18a2f0d12306c71a8be4828b199c23384df25ce306c0c38be481ef2f14517832c80f3036c09980f7028a06e40c581ed0516096406d80790ba225f40fa82c884b304cc06d8079031606e40f685d112fa1a5c3ab82c90e3622bc43a88a70ffa09642d08c1d05ea576c312889b05c6463497184c308fe179c2d3937c859325f438d88a5184e32b465187d5196d0a2e09980f701b601e40a2818b037207b42e8897d17a62f240fac71b115e22c443a8821009907b63ab86970016183c8b180550745062e3ab838303da1384977927125c503de099828b01ee07d40c58c83059230bc9e1812f15090b260998aef22622be20c5c6ed247a2294457910710ea0b2418b818b0e710c5e91e88af10ea229488388a70ffa04cc18b831f263e4204544431f9872211218bcaef161645e457842c9a47a22c4410813307260ec463d41f597922f6cacd8dc28317370c39b85e881ef0a2c06d815502661c5c14580db028a165c4c581f5052a137c059915b07ee0da4164818b01ee22e436d961485931c5c1b48bdb179e22e43f385b317f50a5623385971316140c9b18fed052a124c056852d0782369a14ac6af1b4e12c20fac28b01b605142cb898b03e9062e0c58aed278507d613f84670b2e137c0fa428b81b605143b1957084b31c6c45288a7026627fc12c8b912bb618b4312851684b3335ca5f8c3284574c6c27087630b3a119c13f81f5892602b414a83c10d79051606d827b03ea08ac06d81450b4204cc0fa82590e3622c441088a710c61ff4452868305160b2420892d3231a115c18b95db05ea18943bc431796aa4d245a942c9862e2cd2145c4fd1fda169c4e988b8828b07d4145813303ea096438d88b1104222bc43a88a70ffa036c31186830592051418f83170c764d0c5b9431f95a62b7456d8acd071a1dda18bd34316710b262cb8467146656b403e41f58dda1bcc0fa425984b2036c0998763070e38fa145c71b114e1ff43418b9715c62d1c31d8b5a84b31c5c099868306f2054412c418b95f2062c62c427f8b2e119c8b786cf12f61a6c1e084b112a508ae341836683eb1a0c5ad40f7820203dc1378508816702cc20a934c832b4e54164934882ab119c2ad841108be289a0a2cb5521022d4a099d55701b503de4bd8fed0d1255fa06dc033003a07fc34080db026603dc0008667246e312c1f383a882671a0409981450cce07d20a2c13301b61a0400e866703fe48dc4708c4a82671a0406d80f7803a07fcaed8c1e81b71a045dd894b01b62f7407b81330cce103c1c683f0826703dc34080db073d03dea6783d081b71a0406d866702a9036e34089d917761bcc38d8683167622bc43a8bef1e5e10ba00ec0db1d36007464640db80663a6c00e822b0266036c07b812d18fa05140ca86f10e3622bc458887510420cbc65f4195803a3a6c65241458b6e32d209fcf231519036e09980db04561a1400e80f71d3604fc3fa8159197d04fe096801d1d360a2c0ac831681b704cc096822b01b60c7c74d801d0dda1c6c58288a70f9a2f546528145027e22e20a2c5a70b7a32bc1ca81791c0a04bc0ca413f871e0e44376871b114a216c45387fd0f9a46ac00e8e9b134a2f54702813f025e3d2492b819b061e12ac4354133806609fc115813301ee3a6c00e89f90e3a22bc458887510420cbc0a2442798ba38bc633432f809a32d20a2ca17076104ce0a2827f04560cbc74d80f70fea00740998cbe865f3a6c00e832f1851051674d801d04fe08ac4fc831f028a1c7445288af1162441c43a8821160a524c4d58d071a2253ac0268d14865f27e4506871d1a3e1d8c45886890d7220844004317862e345218fc22b0d0a533c145c01d1d36250c49d8b43287a2e7213fc0f71d36007458686c300662f8c4c38a8c845700cc06d827f04564bfc4a6422b81b608ac74d801d04fe0a2c5b48cbf025a3a6c376923d114e1f34a2482cf063d0a2e00e8e9b160909fe07b8069003a03dc74d8a1704fe498c636427fa8e2007474d8c2884570074101ce9b17a9051660a8bc30de6537c93194710b4e0e249778c1881b73a6c07b8c7d003b00cc10180f70d020074213814504fe036c2ca8c930e1a31cc0898d31191e0e24aaa40db884e1b9c340814501ee0cbc227822b08921c343ab86a325fe1a5c8b180db0e960a2ca8485b088931b9c00591628457051438680f70d0204b464587570d2e34c41158a650712169c2248c86889f1a04649432f9992333c38687570d2e458c3a5800b0b4e0cbc66344498de21df213fc38714861c3413f431f80160a8c04f819b025e381200ec203084e1a040a280f7003a0564649401d870e007418f42038d022bf43418145025a03dc74d8c731c0a48f445787bb114e1ff43e686ed26c2495c1c78bcb025e0c3c0bb819b0406) (q (ReplayFast.packedGroup 6 0x126c24f905520ae416c1f585191132125a028c00108f603b47ed80fd00a2384c45d84cf0992415c82f85e50932127c062905b20a20d1462f82c7031e0b54824405188f6012c076884b1092499c906813b0152063c0c8827504f23c2c8248151044e143431184048037417407e846f017609d40288253252a006c814904907f60ff40f3820680a3413412d80f505221ee200dc253252a40a482480510c56079c00d45b98122413412d80f505560a9c82885b9209117b62299058851b4154038849d01fa4a34096828d050a1a84828876f20910a3682a905f19aa38dc8da427385760a3413942b980660542052c08f04e619cc13a905f014a0ae490045eb8f1e2fe22f3c1711e15178e08f92a28baf11ecaa8813a8ba3112c82a45cf88a238a22e5c5251a8903f67ed80fd020609822ded21b17f116e614888768b6f110c82945b1a43617122d5c5431ea116766d78975087916560198bfc8b1b1424514803a8b17060c2858a3a8a8307fc74d41278f821dc434f92ad024d0a4e3ed829325ed14de258831f163d14d62588d04883b107497b42f18b9e1a5c1784533939a061c50b451d8dfa1bd4638416589e24414453885310c646540b2914e852f16cc14b8d5c8a33161449245178db61b7409343ed8a423492114c9ed07d9080e0198203183608a428c8c190dde091c28b871b115a205c2eb824b0a3a25b456b451d8d121bbc28b871b115e21d460b8f2f0d7514661238e9a8a2f3a6c4ed420380661c5c0998203025a0de2101c6ed006604cc125824704521c6c45688af102e21d428b8e9b04062f8c2eb86890d721aec3b184c30bda2f82101c0330dda1c6c4568817115e21d410185d70d121ae435d876309862f4c2f5873726c1145e0198bd68a07008c91f44e1812641ca18ad30b070d004e0098634862704dc18382138ffa214c109421f90a61ff4201421386161b24a68408b86ee136a032c36128ba019423692f71d3612ec14992810d750196a2e84e106c2027437283130d761afc337875d0c6618d434a8065011607bc6f784d50a2e15b2045c31506c20c4c8cd86bb28ba1afc3ae866f0c661a5410f809d0116084c1bc8d12842718d431980650d7e1d7439482130be215042c5421f81160d8418986bb0cde18d4319806528ba12ec35f872909c20c5404e86e509aa140c10f451786c20c4c35d866f1f8d087e2f0858a817f1a145fa408b86c20c4c35d945d062a19bc2709403013a087cab783c12336077431a9435011602fc084421f843e18d228acb6d0d0a3242282ca4d0d0a298a27dcc5701010c4e3098635062613ea281c50b043d13ee30995b489c30d8404e87630d7e087435b4459a5021ae218ac75725de1a5c35b85150d7108f644481330c3221040198695264a1c5c1bc8315047a18dc1718982862b1a54992865f2866112c18a86ba87e311644778d2883e320f422a40d78eae138409a401389b20fc4113806103e209cc3b180d70eca01740f0801287e34bdc22681f125020fc435d44e18ce6146226cc1f104e64a04343422783e200cc11344ab8b66437c6ae448b80ba4b0c4bb87572741065645388a510c6441c0ca4465893611c445540f581e647943ce827508de03d222fc7ab105e14bc25488d727c911664778d4087db0fb44b341c58f920712227d36d08d911267818e1f02e23d0a21bc06b00e238ea106c70d073a08321c3c9d906d60e1a21ad1df061d10be2cc8d0e8013114400443398dae0ce220cc0350042089a20ad0550952416a207c001012e026c8488ed104fa4102132c41704ca18ca1c7c713071d103637187552235086e180821a817b489c05e80bf04c50f2e26c83a8870f20ec1768387246243a41e543878eca0bb41c3432f8a061b94309832e87e319c4339959687d3184c4bd43e7844e273ca6b43d19662306409c8d1487530f0435b439f870a549a1cac0ad02110e4eaff876087232b840978a5c871f0c04aef436586ca10321c3c39b12d5082e17f820a870711844b0411b8236543a1b4d00d1a1d0d9e20a80b126990ce636d86df10250c86806832085fb00540a3814101960bf211cc70d1a62237411c429591aa357213fc00b052a09fa197c4671cb10c862ca83208417082c3b4432d9fda25ec08095350d410ca63868536864313f4687431780c2089a14dcb1f0d5e4ffa10dc50717fd02be057821a842f1d5c25892e280cf02bc10b80890832051c0334259806a0bfc11b95a4830f137c0c3807905c64d1c68286730d75061e26f818683eb11942038960830f01e431181870ec64c6c0fa8667118a575c11c88e50d121a6430085a70f0626445da94b9053507d60c38033026601e438b83792636270c34d86990672400a0c3c03302661c5c3118317030e199caeb82390ab603dc1bc82590c324c9434a81f524fa18dc225825e84b317741d284371a0642d20c3c317006604cc38b827b0ab603dc969871f06f2177422b88a7114a4334431885b0d0609645ba92d5030e2d5218bc717062e575c019856d00f204cc38b862304f6199c000843b03ee0c8421b95110e3a22c441088a5220e229c3fe8b1d075e0b3c35d86891a3e2644565954918350c863338133187a27545f2431782661c5c01983790c4609ec19441eba63600cc4ad8d0508c20c5c05a83850b4a27040f581c0863f1694058943a862f0ce41aa826d268d) (ReplayFast.packedGroup 6 0x1efc90680a7249a11bc82b83e526ce08941f681e702163d440e3845f02fa433c82d413581ea04d4714844b20aa00cc24e8151031e06b4751804b00a311ec028413581fa076c006818f035a1dec75140f581ea41642868d990a42146c28f90530ab604d423781811c52112c82a905d042a110466a8497044e096c82384f8844f143407a90590a361484829855b026a11bc0c08e290896417482a82150882335496984bb1a8a54f43ab822703b108561eb883123ee20a44258207a80a40a4129904d01e61ec20c0c00d1b3203c402294f90f0e1e3c414884f005a0ffc202905507aa0f6482b905d013a3ce4117862b20be40a43cc86530c9d04d609a852120a603d482c800d0ab611e4549413581ea41640068569026a2a6c378871d114e1ff4006856915361484829812920ba00cc0968a6325ee29b410a8a96826b148423c905281eb03d42ad813503b256ec51340f58a42060400684af0ab6111c2b492f720ba4154103872527d603d42e3822786423d4429785e120b5081e2298e29001a1434290905320ba111c82a83d70e8640a497b855b0a3e146c1f9803908d60764019839905120f9a0ecc00d0bba2b0c82d418188de143400684530a4238a482980451fb6111c82a802d105a1e3c67f80811d4603bc1e1904c81eb2abc4d08ab080331e1c414802c801b006482c844d001901661c3816e801b3f6c02c8e29003241648f5800d1d46414c2238bf920ba098482a87850002060416f83d7105e3354346400d80324164006807788a638a2006c01920b201dc240905708de089c7ed80f5033e3e9c0d68f0b021e06d40c78d9902e23d448f5820703b20edc412905b20a241342528571055603bc006407780b2090403b825e8483006482c8fdb01ea06b478580591c52111c82a844d20a60f5c82e81b502e23d4411391eb03b210540cf8fa7040e0104048810f012e41340778a350c8a1e2415284f319a9089e7ed80f50366006482c8d990bfd03d600c9059014b3f6c07e92c680b317b400cc01900b23f6c07e85fd03b5006607a85e500b2029482a849d00323f6c07e8d99023638a4078822722b21d6ca648f0b08de008402f8171098e414c7a8884b07ae05ac8fb85250855089e6cc80fd1fb601649fc411ba7f2489a07ac0591fb603f40ed4059814a415424e80191fb603f40d6819f036a3c2c7d380f51c5205c40208f5100b20784103811a83b349a42a1928d024208340ec42079fb603f40f081cb0392416c82892690a864a341ce812103b30da42ee411b9c5202446cc83b7104a414482682ab2285016600c8fdb036606d402c40f580323f6c0d981b51b32482c00c8fdb035a03d40cf81b3036a540207ac0191fb606d40528d99104a034e7ed9055093a01c426186bb209a067c7d380910366034c1df905103920aac07a40d39f4e0f34a09905b039616e2054d0550a6210c482b854f19a9029622580191fb60294785865922b206b422184c301fa3664054848727f102a632c8899091d0296714844320a603c40b88f510a8e05ac80680371f4e02947848f3921ee416c82b905f0ae211c4a03955f045d02967ed8e2902e23d442a3816f02d6006404b80fd08720904043c36d04c1007e22890528033006482980a9003e3d447ed80fd1b32114471481711e1602940ec80870f9102967ed801920a602a400f80a51ea2114471481711e1649c429080d3051e0ae2069c0a91fb60f2400f8f511b3203f400c9053014a114471481711e1649c41e781da814b3d446cc8f950066029438689d108a20fb42f38e28814b0d645748fda80b33664905401f8032414c2288e29014a3f6c02c8ea3015205ac017813b02de03f482e812d003e415c1408cd50cbe33042b583f90235007e239801e814b00642db40598a8e3a8c7ed805923823c2c02383971f4e064405487c5005e04ec29280ed20aa01c405293b520ad02967ed91c11e16011c1cb8fa703221f14085803501fa034c82881c90ede412415d80a481a71f1401782bf077a0db41fc80d30e161d640f640598a4a02a400c90531d463f6c389838f040e3c2c0238227031e4174000812d050e0db41fc85610522415402c861d276a330482b84bb19a90a4626184bf13350a1e751801920a602a41038227031e3c2c023838f0a4a1fac17f85e300b3417400080fd20aa4ed482b84e300b238a41a08cd505030b0425d92ac844f3c2c7ed80fd253607642b0855900221724096905c840f0064829803303cf04541f640a98032344c829405181da23dc053401f807e38943c3920d01da029c9c0818f0bca076a00ccea308f6012c1fb84c30032014405481e7013a415c24883d907fe00cc286802f003e252c0a981371e15079e714847b01da3f6c09d921306ad02a600c8e291d46015e41685ea80a30064714904d1d4616f423d8795107e212c44988bb04f2417c824867320fa415a00ccea308f6012c028801f0042015c814905d0c5602a482693db05021e5400c860a8153174423d804b1fb6108c1eb8e4f0802335441384e7105e416c6a2852f0a4a05ac7a84051a0ba01447518253205211ec0549267280a0f5c2e840a988f6012c0768795050e02a209dc4a1093e417c273905a80a341740198ea308f60fdc07684c31fb603f4826825b00a23e9c0f384c91092483409d818f03b607643b386be83cf130c7ed80fd093a))))) (q (q (q (ReplayFast.packedGroup 6 0xce47d3802f070e3e1c2b5889d1fb6003c82b800d0bea416c82e8571025a2ae200bd0551fb603f47a880170a5e416c2fa813303c1005e00b800f20ae41541ed84a3007e003c82b90551ea2005c02783db094610cc00f8f0b021a003407e93e5110e546482d8fa720a202641428cd520b9013e007905707b6128c9ea403fa7a61eb200dd4f901e21e3c4278914802f007c7858f51021a003c82b905509463f6c0068d9908de006c82c803f20a611d4751809708a638a400b905b096617dc19b804f0a4a176cadd848b29d9013e0278f7d106a20e489c878f06e656aa01fcf510036113482c401b88de003c82b8fdb08e611c4751905300be227c44a818f1f4e006c07885ce8037007c785800d08a238a40208081026a1e12007cfdb003e3c2c0079053009e03f400d844720aa114c82e805320be00fc4954053813a0f0201fce29001a54ca00dc0fd001a027482c806d003600fc82a84b71e72014c7a8800f20a638a4a7c921b20b238a4078806b01fa021c82881cd04c204ec1d982b12091014e0b78077255900fe006800f20a6006c71494f90f1e213c90d80f100d601b401f8ea301fa014c7a8816b201a05bc0108fa7012201c40e581c920b6414425c834507424af2038c49d013a03f48fd82a501ca12ec82f84e1055a41243d8904d08de4a52029c49d00da0144006800f20a6006c71494f90f0a1eac90d80f100d603f49f2905b0bea17bc1a28fa7054a02440e391fa80a3007c0688f0a803700fc751800f20a6027407e80530896415482e807107ae127400d821500a210b466a84bb018a029c82887ab01524134155864304ea4dc47d381c90b7102a604e800d01fa0a042738f5127ca416a053c3d7104e211c103401b81fa00fc75180530896415424e800f20a60f5c038905d013a007c785846f017222540c78fa70122043c00d80c30396071c82d828d1ea1021607e8053003e3c2c829804f001a351410a846f0172225405d818f1f4e50dc0878aad07f604f2036c00f20a60034042878529f201b471440858a4a003c829882f0f56351482a853f0192416a036c525007e3a8c0079053003e3c2c00680530896415482e807107ae351424e821508de22547d38091021e029c00d8f510396150c82d403f801e414c01f852500da021482a845320b2011c076847b1a8a12740c791f71096170c8964085889601b601f809f001e414c0068e2901d201b429f905b019244e43c591e280db38a4292800f20a6007c785800d20aa13ec3c2882f0f563df406684152b5616aa01fc01f1e1601b47d38191008e114c04e803e80db003c829801f1e1600348068f51021a0d4c82d806d088e415420a801680db40347a8835320b6073c00f8f0b021a01b4047800f20a6013c00680fd20b203b4054849f20aa12dc34f844b054a46bc04240a9893a005e9f2852f0f6a20e47be400f803e3c2c006800f1d46005c2219055089a416402380ed03223f6c7d384511c5213ec3c2900d1ea2117c1a9905a801f0f9400f8f0b001a03f4054848500be02e40c784511c520104226905901e202043c387a9001e1084286813d01a304340878f51201a3e9a007c05f01fa121405c92d91a66003c07a93790b32034207ac149089a416422880a90886415471480f101ea223424e905d00be03f424280b9097212ec82d956f20be335432f82c30d15034607e848525b234cc007800d003e3c2c2288e290082113482c80f101021e1402f80b926f255bc0c180d08293017c07e848501724b646cc93fc81a30e140c78e4909723e9c04e801f01fa36641dd8733068a17e413690490f2241441428741077e19e466983231a1e35341d24063aafa0202028c01f1e1604340878f511f4e509c80685cb20a9011e03185d120b2007c7858047093a0344028905281a31144031d059003e3c2c023800d1c5211f403140c9803e3c2c00685250a8e058c7a840a98886415402f848501fa204496c83e50a4a007c785800d08a211342ad8e2920b24174210804101e21274699808101ea003c3c2884b021620bc06880a91ea2150cab7401787ca149404e800d01fa023c2218451089a4154714843720b241740788cff093a03d43c2884b105e10ac218801719aa034425d8f510a86416c95680c5054a032482840d1801a4e3c89c849d110e4f947d3905b1066146201fc01f1e163e9c0c88e29021e003467f87850f0e1efc906817b003e3c2c0c880fd0396072482d905109720e2c1b6803e80ef03441304029a9f249fc232401f8052159415c8d990052007c75180fd00b601dc00f8ea3005206dc6cc848280ef4ff405d401f803e3f6a01fd0490292413200fc01f00ee414c0c78029033a3e9c01f91331ea100fe3018e290bca00fc82c41358f7e485201fc1c7007e03a4006806319fe11bc23987850f1e415c3df884f22ea15bc9bb84990999007e00f8077826a03b4074807720b104d60c780290bca04d4229844b20b2415424e85d6826b063c0068e290ef641643018fda80c733fc07486b0805300a40318d991fb606c40d7845327550216714800d010903d6714800d214100a60148fda814f38446a2406381ea0ae2014d05901ea003407e813520a6018c22884431c524154053876b029e44a482d810b1ea214bc01493e4814f417400090591c5203c482a800d031e06b40ce8ea31f4e00fc67f87850f0e) (ReplayFast.packedGroup 6 0x461c094804903fe573a02ac0f50132015453f40c58bb21a8c07240558d06293c005870b11be1a040628a7500aa06e48b140d78cce10ec54040c58d061a04527817514e902665418033013222a453080c514d60326096871e81332a0c0198a6101ea032406b8a6b0de61c2c04c8a7729261c7491b8a41114e07fcaf28853065e16eca928a7a81af032407a80330dca1c2c97b903714ca035c0a540c9903a03d438588df0d4603dc06d80c914e503de53a8e9b0d0a086452740f581ee03d40368a7e818b458406240f7814e15b207aca83006629840538a790de229dc277871d114e214ca209485148229d40c3812d0d06293c05a81651e6629ec00b807c81e71bc438c88af10ea40b2076c8570d95036e97f82f081b31bc4a3d40d5a616106a057c385015d001607d800480ef047c03b40d38fc61b2442f40d195f65192031c0631d35006e4298863003501fe2b1807f0f2d01562ec800b0eae1a5c698805506aa085a065c70d0d4603266989199042d030e34a87030eba527c479401589fa00549a687a3034a28ea060c6e50c26004c17b829281770c0c174407d80fa02ec74d8219018501f603e8cb50182030e0658b66818301f484a8cb480fb01f463d876501860b9c8f981e280fb01f40688c9700662f4c09680c1196a1a0c06a8b67114e21ec3fe80d3043e07fc58183090d8e0322060c0c101a2325c4d1890f0c2232ec1fb87e70876328a060c0c116ce1a0c0658cb4818304b465b86ef0e36229c42987fd10f6034464b803317a6034c0ff830f061204e436382f31606032465a86e50422088c97b86131a720302069c03317a6034464b80d30f2e137c65a80d9043e2c0a06cc8530ffa01244ad812907ee461a069cc8b1d36077a068c03317a615a465c80d101a632d406a88a70cc622242b48cb90d062d9c17181ff01b216bc0f140d985c6007426f92d306ea1aec33989fa81ab04b44d19359247a32dc4878cba81a715a465c812d00662f4ca7a89f3196e07fc377843481a300cc5e989a301a232d41328df281a315a465c803317a604b43418b6701321c7c09788a711622c0c43d8821047a32dc306868101921db464540cb8d0a1f6c64540c98c5e1a041fb94cd19150316a478e9a81871a0c5b340c1919a328a05dccb503c602ecaab8c7b0eba00cc5e98c27014232ec0608b6704021672060c0a1197600cc5e9875d0dc6446c58194e914f902ee0c38cb880ff1d74209945b09be00fa03ed4b71971005e00b80d480a7172403c8aea802f24e42e6875900a6005c27b81d72bde039200bc01709d6579a00bc5cd002e014c28892ee80a7005c2e6930d0eb2164c07180d90176579c25784d300fe12d4029807c81771d6406c80e30b9a164c0ea807d097607b43a886cd076d005e2e68593017609ac061858908d2164c2e68759017609ac061858912720df439986cd0e9e005c060861709ee19cc17289792bcd030e285818481771d642c98a250da244fa05cc12f165d02a697e8386814f02642b480a7013215a405489f7158d02a62b480990066156c558856515821a0454d841125a6020422b909d1571029e52e86831fa22b1a04cc23d1fa229fc04c812d0cce061c47f409981323f4453f40998132156c053818701b604cc38f88a5220e1a045498a8714da53ac54e887d0b81029e04c871f114e218c05380a90e420f8a054c55b0b424b4c26f899f08ae119c11c8ab321fa2aea053c0990e3e156c39a80a525a603dc22b8a79114e218c87e8a7a814b1a0453a40998aca29f2043c03314c1021653180851d36086428240858d02299a040d34d09fa00540238a3a80ef0d1c0b64071ab6218d2036c613214e4924309930b00da270c31984e500ca1a64583836d0b264f64177828480db184c74d92810cf9018e22c83de80bf4ce49c8405980662ef2029c3ab02aa1b5c1af405189e20652027d36102561c7a023c05b022e06940a6403f8d7e094c319953d07de07c2014d5d304060d8a00fc58b08ce4f8468281f70162032c0dd82710201006e2788b6a802f173406082cd1a2d003e377851c801b007c7148017001e415c00684470886416400d9052803f112c00bc02908a638a400f8f0b0082005c007905720aa0034ae24029802e41540079057003e3c2c00690590a6220e43c780291c5201045b140298052063c0238ea31fb600fc0079057002e415429888310f5241642af8451010a417201fc0291fb6063c0238ea3036a41646cc803f01e203cc714904d104a3e1a01fc00f20ae005c82a853110721e3c0148fdb031e011c75181b3036a067c82c801f1e16003407e95991c52474c7c3803f08de02ec17080d2807f003c82b801720aa14c48fb884b20b2128c2644029802e41547ed800f20ae007c785800d014a4164014912d1c52010407880628053029482c80171fb64154007905701fa36642f28029007e3a8c0768473224900fe222811b091a0b62014c0a520b2003c82b9055094638a47ed800f20ae007c785800d008203c4014808120a61e3c42784c708de11cc44f8ea2802f00fc2928fdb002e007c07e816b005e048408f8059024d00fe2928fdb002e003c82b801f1e1600340c7803f1c5201040b58051201a04840b78fa7009e17d4301905b20b2072c2b880f10b69013e7ed80fd03c2083421781d8807f14947ed8017001e36640b7900d02d6)) (q (ReplayFast.packedGroup 6 0x24404a80931f620b1443280950122024c7d880bb02561f7c0fd81f90c6e3eac35289ad0eaa1c043718091012a08a47e086411f9104ae3808d30824b1d543718123835206ac39940e38e021b8c04a808f01263ac451b80e328e6459c2c186711cb1038e047809501263ac40a5914881771b8c04a808f012605241cf80bb01c63ac451b812328e652b48d491f5024a4dfa091c5630292023c04a80e3146e0e7c0c68e7901763b5c4cb852f1d9628dc0478095070a424c22581a71586048c6f440e381760e7c0a486e3011e0554071950d097612dc1d3814f02fa06348fa858708c219d437081310e0e1c0c0b189ad04ce0594095415581760e7c0a48155070a548c049808f143a06347398eb3224204c4707852f132d053e0a480bb070a52b40a7924f053d053e047814901263ad405d94ad1d6628741cf83851d5a053ca91813082ab02ec1cf8149011e19cca5681550e0a1c1c38183a5135a3ce4133817d025606340ba417d817652b40a48091011e3a2c7478e850e6e26f20aac67302aa0e14a91417582ca058a0aac39f0dc611b42278037235205520b3c4c3294105964cb808f029e3b4c2978e7c82c7023c7628ec11cea14bc5028a110b5a28020aac0bb295a0e7c0a48091011e3a2c7478563029e3a146f58e82829f1cdc4cb8a2b0b52288205dc39f226e05243718091011e024c0a78155097224942ed85df006e4db405d91a91d023a0c339834322cd055689b86e3146e47d42c186e102aa176c2ef855d00661d5409e86131446272c4af89f1062623d20aac08f012a130425e86191db63b2c4d6863d1db1053e20685df097212cc993414b86de3af20a4c0b5027604f6340898e827742544d34139933a459404880951f7e26f2098c18d22421c142c3855682573aa476e86471d9d049e341806d11e902de05b87cf22c221540938139285d049e530933512a902de048808f1dd202da07ac1371f7903ae4da80bd86ee04aa05bc19902622982057c50109fa13fc05680af007501a63408069030e04cc38b80b70cce321c60f805502de29d40af8f70816f061c11e8c8e80d31a04099818718e601a40c38c93030e51c460f40698266061c03440a380662f22013c5a512c2125c05880b6800f009c17687650256049c18a86bf000e136c1769557017a0d74229826104c607bc31b8317267603d4790400789b60cac1768765025a427caab80bd003a3afc26c80eb2676421415391ad0146001c0068a1504923902093c8e1024d009e3b282ed22462384440837f24620bb43b28315073625ac0138262826b047cac1412ba68252dc093c8431101046e71e8904817700cc05d410da4ca0a8a056c0390c42043204dc09b0159043613780ac82131d9463440b7813a0c32056c6791c0219f2008c9030ab64b44086801126c602b2008c71302ce0c04017801101ca02dc1d0823b06c502de0108011021202dc481855b25a2157c226810d04361c4c2838167132a177ca0193e08213059c017810d04361c4c28389950022240c2ad92d1089a114418081890afe161424980e506aa08ec1b1825d050a1222008c0110abe0774481855b25a21134228802f02120d541ca41098022157c0ee844d08a2046c084802f0c0d046e2ad855f0022077448192d10ac61134389816708a2043428383010042121407c812705f642ac193811b025a0cd402841278022157c0ee844d0ab61144481810d006a1ba44e7811b025a362a08dc5250886157c2b181dd0b923bfc7818f011bda3bc41ed80430d250046389850702ce26542ad844d08a20044017811b0ba60dac16f826282370434056c1890435004608680110436049c0c48301005e1c4c2e98585015a046c0724127806e008401780350dca049a056c03525a2273c05693e0824f18c4118411b84760baa086c5210571040630a956c81fb35a439940f587222d1206dd53100ee1b8206bc11f2899029659981391a3101c63ae9486807f00fc0618050807f0144540803f14ea035c06d8071150a1bd404c807d00a203d453d8597212602942558a78814b002c05240f5813201f4038857d1509036e03f8a7e81af1a2401f8a75116e014201fc051007e1a24701875d00c500fe04c807d00a21d740388a8501ae130c2b1856914f229dc14a83f707f629fc01f85ba81af026403e8071150a014414b856314f102662b5805080e30284028405580660de2028c05114f201545428a8300e2036c4529107013201b403e94f7246a1a241c4900908ae036453d83e900c9026603880db115e21d40288a7900aa2a1404c902d00f902963418a4e813329fc03880db114a441c0288a7900aa2a145418683149e02941158a7b29f61a24a28407180a229e402a8a85150604b40388a7f0cce04cc540803d145e38bc03e407195063a6c0ff807080a32a0c04c8a7f1d3607fc0288071825a29ac019923714c1014606d88a5220e026453f8a8301ae3a6c3728055150a1bb446f806d00fa184c7e892f700e229dc205805114f6135407a86890e760e2403280f7a12a568207ac06320121d941d2806481b70154542923d1505035e04c87db14fd02660198055150a2a0c06b923d115e21d445388df14c21a0c52780991482087c53b80a50ab201f413f908114f5026654180d700aa2a145308683149e48f445388530ffa21ec052855b14ee01241fb94cc8093) (q (ReplayFast.packedGroup 6 0xd1c3379582806f00ac252849f018e151c2218037218a42ec1f58f39008a44d431c80eb001900de24c849f094a0392015c4a50952127c25684991bba432c87580370a8e01dc04a8651122205ba002c4a50952127c2568499075a00140158ddd1f26432c87580370a8e01dc04a86510c32244406d40958dae1b6ca98834d0cb900ae00283ad095212b48f5844720350016254849f0b4e02dc0158005012a048c092c4471c71048e22380d781ae19cc7ad40d784ea09e413b8e77019a3d2a002c02b0952001406b4107888e42f206bc3ad23d6111c7fd40cd80ba038a002c02b016e0eb425284a923d60014223866f2029001622383ad23d612a46c18ff1000a560c1a38106800b47ac06b84a9200e129480a8275201a036c7ce832b069a19cc7f08feb04f2033474c818f0009036e06d872300a9033606688b30fde16fc0bf87dc820f158c02a40d7869605bc91290f5026900ae05b84a50952127c24c85a7020e00ac06b90bf2b523744091853d0a9219bc09286e081af223c06b4125868e046e08f87c481af00dc862402b818e033c06b87a51bb2151c329864d0055035e08d90bf024619bc6e880d70565048e6e8866f02de4cc40b5411b8c720eb403d85470cae194c32684430236011404187850f1a4724442812304c2036e87a80da82470cac1199077025a19aa08dcdcb0055041e1d68f6d1f163e0c34a8f911ade3d9413a84431e723dfc2b185450a76171402a878d025a221433686230c563d3c33982fb00ba0f4a05bc3ad094a12a424f80c7019e1acc05b8f6d1f163e0c083844304963dfc2b18f57008a015408d808306564c1208dc1e901e9041e1f58443226a3ce47bf8f570c72011407cc0830f0a472490180f58ce63d7a05bc6b3094a12a424f80c7016e42fc862854707d63ce422191350c7242ec006804501d7020c3c291c9240619cc84140b78d66129424f849904a202dc072c695006f151c79c843f1bb200dc3ba9308816f0b0435984a9093e1264ad4840f207e039407c8ecd04fa19cc84740959eca111c7b0408981120022029c5c9025a014a048d0cd0c824302031c6970eae018a046c08d016e025404888a7137a206c07583af07121d5c34b880b00c626b49ac89a681d70b3c1ee4095811a41b4048c0f501d6041c20885a110c61ff40488095002a46342bc899c820f263c34289330d0204ea075c0eb01eb00cc4a240eb811a264ca65808d0e2e014205dc36b000d02de0998988811f3efc03e408d824a02ec046808f006624b2047c08d0176234c04680bb020e26d4048808f025e064c3e79161263e52dc498408d8066041c4da808d14c238f4a5b87cf11b6458434194a30a8223d2046c0b7006626d404680eb17a6046c3ae87d30fa221e440f88c881d7041c048808f025e064c3e787d122c2207c1878283076902de09380b7020e26d4048808f025e1a0c0c987cf22c24c7ca5b806d12fd02de0198107136a158405b8567129d02ee046890d0176267407580f5136a048c2ae8091011e04ac4e489c50b5213d42ba412b825626d404880951c7a1f2c3e89165103e1fe42bb4123806602ec0468091012a023c0988959120a04e4091413181ea26d409587550e0202ec0758107132651fc50989c7062623b207ac9b50ace26d4048809501ea1f2c8b281311c3a15e427a856113cd04c605d899c81eb00cc05d808d0122023c07a891b12b23ba44f540f5811a024404781970066241448980f5119d04ae05d808d01220254047812b144224a409889fd027313c43eb4131936a04ac0468929017628840488095011e157450884f50fad04ae095807d212a02ec4ce810702621a044d341318122023c43089b50122025470e857b0262002c2b389e6826326d43af86e30e6626fc2cd89d68257041c05d8e3d02721f2a05dc0bb137a005c03e89b50eaa1c0408380eb131238f43e68306824700cc4a740bb8176263c34089a7024604ac4da81071c7a1d749dc87cf10aa458474d822113264bdc4a283f706e2461a05dc123017604ae046800b121a38f43e98879205a265a092c0eb1311048e03e806d045604f44d34107811a243205dc9b50b2e424a046c9b501d615ac04640b1826e5242049c137192d0236046809306de024404a808f1d7a041c7dc408d812602340488095011e0e944c489bd12de0e347dd81071d85024e4c480930b4e02c4a5b89dd12dd02c604689bc8127024c05d81230162023c0838eb2824702ec09193251359048e2b180bb016218e479c8123020f06ac08341239c1e023c04989970a5e403473941078352424a05dc0bb0ce61d7435c84af020e0eca05dc673294102c60588673016202ec31b8091011e528448395b30046030c4d680e31cfe3a3c31f8e8c81c7120484340b18eba2874371809101260f847cc408d840a1c0469880e30176048c0928749012602447da808d0cf202440498619135a3ce47d7863d1f6502360928a1d2a1a1d54371808d0baa19e419186210b4a1ccc05881bb036e150c28b4125aa1a1c043718091011e18dc33a867322ce43241c58e490b0202ac2ed8e7f1d1e152c33294231d0d048e071870101761b8c0918673295a459c2c190c88247038c092950d0eaa1c04371808f0126048c2c291f5089e169439981a11d25048e047809328e650c41d1836f1d55038e3aa80bb0dc6038c091812b0176) (ReplayFast.packedGroup 6 0x439386e30dce13a4223844d0d7200146d88dcd01de17143c687f7006a4fd43f04035800236c402e8dc505560b5c6c483ad23d5001600087270d72113422384df09ca13a437186e70fc214949fa815700ba00146d58dad1b5201141eb84a903a210ac4188839238e1e3c04180351af6076c32c818f033e359c6b8810f02f5001600284a9007236fc7be91970b8900e625480ef03a20aac046400581de01ac6e48dc10b8a0744155921b1116001401c405d86964ba475b40239afa00f48f584e50002394c082872f0e4e1cb437386e903b655ac01186b880a700f437186e70fc1010e000803d0e4e13a435c892f1ab100f60009604806b000407780e91ac1008e000872f0e4e05a2000c03d0dca1b8c37386e90046362c000815100a63592000c02300ba095c6a7802300ba00fc6c5825104960004396872f0dc61b9c3748d751aee031403b8d6b0ada033ca9c81c1006a010c07884e51b0d010e02181e50dc6135c3c291c9066635fc1dc8055065648cc1398d78819f000437186e70ada1ba4a36872d0e4e045c0d283ed1abe0b446c0862b24f2361428c84e50c110316396872f1aca06fc0b8900d1ad501de396872f0dce1ba4806818a80bb35f4011c6cf2b6e040c39383ca801b153403483f0800310ec000802304a6095c6c7800d1b76112c2298db510fe36e2000c0230dc60bb40678001198200fc07b81ff04be43d402e8da11ab2010c6ac82dd0da2181c24c85271bbe03e46ea90390c8e0d2c6f08dc70d660ad40e880771bb5017601186e3019e0004660803f01ee0b7402e8d510086031430380f9912e12fc60940c58a4a366c47d86b31b3e03c4334821d1b39017617680230dc6033c0008cc1007e03dc0ff825f21ea190431f80c50696181c29380f90086151c6eb8dc11ba61acc15a81d100ba374207ccd55097e356a062c6e3019e330431f864100460bb41778001007e03dc0ff825f21ea1b343698363018a375c14293f4818b033c00082dd0e4e031444b86b6818b008c36986cd05da1b8c0678001198200fc07b81ff04be43d41b182ef018a044207bc2e301ee03e41288d8d0c8218fc6c88d97097e181a07cc72d0dca1cbc39386e70dd2097c6a9800d0832190491d8db5123a03f2067c0230dc60bb416e82e30d9e033c07b80f9025a1acc02a867924fa097a07cc2ef182624bc07bcd9504a236ea067c2ed004607fc12f90f5025a368419582e30a4a033c3598de1056e4f443f28839088e4a746ea40cf83ca35642e386e51826376c34480f109ae1e143c791c9109e08b4a0880cf221a13242378b3c807b1b3c420400185c61b9437186e9000226bc4b48d948047092c176824d057a1cb439787270dce1ba46a980f70486008c01a815301fa1f146b681710b8e0e9401e8db281ef092c12686e305da354c1228d8f008636ec17782bd0a4a04b466080f70a8e36d431e8dbd0d660d246dc8db701e219a207bcdbb00020314369858e81cf166405a8463080e1252024d45901ce143c02440f589e216b40de40eb81fe09fa073c12d28d503962cf9118817302e45e940859786303c60395290109038e91b8c288027004c149407f80fe0284a5b92d701c501fe071807f04a23a6a048c091001901fe03f80650eba0a6436a80f70c69038e3ae83610d7d036e1d280652b41035e3ab86b90e9a0c743a540cd825a46ac5e985ad17a1013e386812d009d02de50d8b60813b00cc6004095828a3262046c08d0f4101de046914280bb023490c4041811a25ca01cc08d23f500de27785b3124d00be2e38cb2805700cca8e40259a1a524c5954021826e084a002c0050056010401b86b3094a12a413a8025088e19cc0108da51b5a00e413b80cd1b21008625484a5004a111c0178077068e19cc337805d0042560c0b54077895212940128447005e19cc337805d0f8a008613a8021023e048407186e10073358c6d282791b5900be339909b04ea41fc48c8277019a40ca012c107088e4294012802f0042042c08f8121023a3f0401c805d86a215240b740399b9e09d43708671211a09e476580fb20e2039c75b90e3031e435485485b10f85009622390a5004a05ac22390a51b9e09d429e85490072423413c82771d9640f404b805d03e500e62a4853d088e373c72b40258072111c13a80950a7a152403b80251b9e09d413c82771d9640f4838810105f5025601c922521aa40340b68fc106560d3483392dd00ef562c8464037805600dc25484ad088e394403b4037895a12a4015803705da01de8f5901a808312a42568041006e3e22020c02b0b4e049401584a9006e035c3598f60806f111c015c005094a12a424f84ad018e00ac7b68f8b1f263e0c01b8eeb0082025402284431efd01061f5809d1ade3ce42a2853b0ab619bc08c89ed0c9e0c447a795371cf609f407a4037893e12b47c984a91f0612947c58d6f018e010401b8077012b18e432b80f91ead01de79c866f13d900de24f84ad1f2612a47c184a51f16033c24c80371e860274339869b07821b1408183d2806f3cc43398f5f1e8600dc79c86731ebe3e442ad856300ee0cac1a182f9025a3ddc2e4818f24c101de02a83c7078a1afa01bc6390cae1a3c7ab402b8952127c0158037217e56a403b8209201a435c7e1816f06560d34339906925ba423a03bd5a9093e12a46e880770cde046cac140779ba2)))) (q (q (ReplayFast.packedGroup 6 0xb400c854d0e1a00d2016c55b0e42177200cc0330032112c1279019204e19047f340198822404c2d0855b0a1a11bc71080450032011c02d8fa3228e01ac80c8f4507ae00b4413882d0f56208c3c793731c4a10a4812845b0902407a00cd013008a11bc24a8e9f1e722fe400c901880af000401980030a060d942ad85a10822578c1c38569065618e430c871102ba08fc46c8e330aca17742a6806100b607747108fe71faa3a7c07485528007004c019855b0b421044af183870ad200fc2b2852303ba13b4001844700d6057424785dd0a9a115c78285510171000e02580570b42104429185010ab6578c1c3856503ba00fc0018e1b1dfe05ac16d40578b42104429186df2bc6114c12a824f0112132c1349226800715a42d084110a461404019855b2bc60e1c2b281dd002600fc28680030172015c02f909c800700fc77e816b07ae11bc6f68045005a209c41688230f1e2fe40418e250006031c224845b09023c0202bcc09025e2c9a025c55b0b421044af18387007e012c2b2852303ba1b5c2808259011205ac87c404b8002004c2b480330ab6168420895e3070e0d9401f850d08de04a42b2851b03ba3fe4025809f00b605341bd810b022a01ac7fd805700f6114c247817708ae1edc3e688630336538c03e406b882216842ad844716f9015e70b80451e760cac0168827105a1eac3c7852b1c4a400440a8ffe809710447fc850d08de132c74a8453088e012c70b8ffb00ae00b202fc45725a501762cb801280934bdc74d847f2b4100e600093fc806b1a5c9f4402fa30a26da012c00106fe1d9417383252742004e0098563004900ae27780ed27210096009807f002615ac0198bd1002600942b4802b195e00bc01a8c6318b629bc62885b309564e44341868910a62d4c438880e806b004c0128569005632bc01780350d06022c5cc403585ea00d45548aab02be04dc50f87b702e500d637c87350bba00d464b8ab502be017a01ac0352a2600fa01ac013153e057c01c4025805600bc012801319b233745ef8c370b662a249c9804880570094009802b265a2a22015c02f004a00d402e802b0b66337202ec02500ba004a01ac025002600d402ed32d19b100d60128013005633745ef8035009315a463a4035a3124e42015d32d002500960128035002600cc03f8c0e804b0004009802500921d7488d80350055012601a868300662d0201ac06b0d0600fc02e85e5005e004c02482f5071a02643f1855d0069012602480a080bb017403b80130ace0234009405d80ee012400980bd00fe017405d8d0c817b0124017809918c502ee009803f026e01dc2b093130069028602e801280ef1a0c035c06b0ac6004a035c049005e01ac0ff8c2505ea0e34ad1406b804a028406080bb0b4601dc1c2806b005e0eb40628c5b1a36524409480bc818b030401785b313ba3092060c0a1005e004c0248c630ad2026205ec68119e202d40e285ae817700bc01f809918a2460462d4077814200bc01f8ba300ee2e648c08b8f0ad2004a03bc02f00261574a5b80768143004c05080bb0ac22e6205dc02f014201245a9838d05ea004c01f916d0ace201c50f8b8e81430004009875f01ca009204cc099071a004c1d88819220e5194344816700e502661c68c97156a1ffcaa4408d80fe34ba03bcb53171e02c452c406b80fe004a024d4b7002700bc0128cb10266012403b8275002601ac66f947118c901de0358caf212a01ac0128013174901ae0248069196101260248b65009200940098683195d012684a8caf004a01245188c888093000401293fd212a01ac65780331962032445388530ffa21ec096802517a201f40248c9480d742546448cae809b1d9406040138c26004a021c4d1070500960128099004a1594035804d004a010c0358025006601b4607406b80662f440268683004a532c2b294cf171d017603f8c64809b32c42b58024808701b4a658d0c804b00cc012805d00862f4c0508cb3009a2efc4a485631805010e01294b7004a028402e8025196601ac5948af7148e0bd41c694910fc6010c2ae8b2080d73094659805d004a00cca74949113ba2b0c2ae834e809b52dc012c025009a31e202ec02518f1013603e8cb100d601dc02e80c91162208445788751602524c64a855b194201348168cb280ef01ac031861319662c04a498c951d3607fc8c29237114e22bc61287fd10ea0c2481682f326ae3282035c03317a10176012802300f23192029c02110e1010e097813716350096012803d806602ea012c043017a009469a8683174e1d94525402580a6010c01e80790049014e021803d00a601d403c8cb318ca2cac37682f51e462ada029c043017a34d402980bd06fa1d9471f8c3080a702f4aad404380861f6c05e90950aa9010e01e87db003a07fc84a92372b9500f601980bd182201e460787db006642545a0868517d900e61bb816f1edd00d603f8d1a8047008c195807900662f8c17a8b0d0de604fa011c02304f6008c00e869725fe035c1ee86d52b69008e0198023114e440a011d471065601e460c8b310ffa45c498f80a707a100160198c188003001400087272245001601a800500021cb439396052492527425980230d7100d6000872d0e4e1b4435f86b909d200d4af083c0806b000492487270d720014914860f00a5008e3a482cd0a5900160118043007a) (ReplayFast.packedGroup 6 0x465e401f8002145200ec0011981006e00089cc803300045ec40178002331200ac001192100260008b6c800f00046164005993a00060038005000600040124007a5ee105c0024001802e533c1718007000a0024000801d0432156c0118015025a0f7450b803c802f533c000800703ba002400e821905c6008c13a90031fea091c12a8fe91c460aa44f280ef05a5002600180048003006ca678007000a006c2ad85a30e2e0004004801700aa05bc3ab8007000a006c4fb80150ab60e9450b803d1ece029c0af8ca4802f001400d8007070a351c2d180670ab6082c00b888900320bf42048521005a00ea00bc0050036019c10580df0006001c1c285a30002005c2ad873f0726068c0a083010fe50026002801b0ab627dc0048721019222bc43a801507e217a403e4009800e001400d83851a8e000c05680130ab600544fb803300ce168c38b805513f21c7445388a5115e1ff442d887500fa0214071947903fe04a400485fb02264204022401b800a000c0128005000624dc1328004800f00147e88015000a001c0018b68800f001408480050152000c00e81ff002a425401980750ab60d6c32d960907e2038cb0f8bda800b001484a8006800b005453f800529960142003c00700363a6c0ff92370009006e00d802f000a1c5c00f402f8b8e00bc5cb80070d0a1f6c677402f800e0324452910700b5006e003801b169e1a143ed8c40803700bc003804d003500be003800529262b3c34287db15e5001e04a8007000a04dc00a8a7e804b00545b44007a8b200160028033009d001684a80070fb6007410780050dda46144529107007100162e38015000a184c0198c010c660fdc4f08c0b004a035400a80050c263a6ca1a87db01b5009601985c7002a00143099435168e468402480be800f0054003806d00662f52003c5c700ae001c84a804c800f1d941768033000e0dac8f98bd3002a00140178bf1114a441c012890880af00cc2e3801517aa425400d80c9114a441c02b805b8dda3a6ca6e90950fb600e202bc03317b5014600a8c98809f00545ea4045802a32fa01ec015084e31b201cd5a100ca0e243ef82350e7500a63d980128037184c03190a700b5005e27e84ff0db6026c05740158d0200a400b801500ea31ca00bc03d0052006c01c8016807b00a4034807d0eae013a014c029002a324a01cc15910fa01e2016c1832a0100a6014923d114e006c00a8017005a117401c8381003a2bf45e581ff0cc604bc01f402d80fa00a400a801b0ab603cc6434029825a01a200dc03300361a0400a87171796007ea658050803700543408c84802b005c00180150036061c06488a7070a0c142d2956b016a22c441088630e2e014400f803d0cc604a409b89c1038605e40149347021a09b429b85350962162c22b81eb011e004a014c2cf005a00a201ec0170d82005200fc01b030e03244538017002a1c5c02880030b8e0e1418285a52ad6214c64f813712a2004c1b380e708ce007c2c640158006555c00d83050e2e00f400a8050807b006c0c380c9114e11bc331945918ea017c57f4029876a31d200fc26f094d006e00f8033030e005c105801b05c622244a38045007a08ac07580b308ce165c5c9850914761624196831b231e1b54014403d802e061c1718033128e00f4022c6a3042d00f60198187002e0b8c01e876317b603343448872807b55c400b401b802e0e140c3820b006603244538623054228c401e858b0026006c5e6403d85c616bc4d980310536186a00fc03d030d005e0998033002e1a0400183f4802f005c03c80c9114e214c3fe8683028a2b442018b36802f381c3418069019222c44108017003e2dbc0658b5c803f4bfc49f4017802e01a406488af10ea0184431885309be000c2d2899f0d0601f45b080f50026007c8ad83f7016d005e0348057002e09ec022405789ca01ac2af80770fe2015caae80ab1be1015e98d805680ef4c6c272876303a60ea2035c59f09ca01a406488b110421a0c2c8806b27b2169c452910713861a245018a4280d7074c1da82cf126a0f04ab44061914e0324034405f819222c441088a70f9a04b49b082af0769016e06d8e9a80af0f044e1404b884a45b2023c681180d00060009118808b00041944043800234e201ac001090500c6000911a805b0004412402780021cca00ac37115fe04dc57240038ad2000a006c6ff067d000e20e8003006a00b4006807500610036001855b0aca00d403489f9005a0054019801308221684006871d114e1ff44318026806b156c2b2801500264b4c22b807d213a32a2018c069004630a2016c565083e09ec01880030ab600542ee800d059200b2018c0150ab609ec2ee80350062000c132800d2aae00b61d2802c806b137405a81470282025c0dd402d80aa14cc85a40278286455c261848f08ae15cc87d86c9180e2c947918aac802b104400a40199e72289c25e85e08007137c2b2807d000610442ad85a1091e456c00980c9025a115c06c88af10ea42043908caa80071594019855b0b421044af180030102010c2b484df12c20c7c0fa88671112330421f872108aa17742a680190db6348c0a093f6803300649fb8141004e08dc83c867303fa095404840198dae0c6411b825920f2095433981fc800700cc2088565010215a402b8cc10006012c2ad85a10822578c1c3832b03ba)) (q (ReplayFast.packedGroup 6 0x6c00f85c70006004c003806d004e00a43028020805334a400e8066804f2b2402e808900160582010c065003a00b200fc01b0b8e004c001800918da001c62a8a710016008445e807b250d00760059560800f000c2e3806d00322f6c00e8bd30026007c02c8c07071a1a0c59f815b000d007e00e8a6117a6004c01e8bc309561a0c344807f1669007600e804d00061a0c02a401da99e2f4c00e85c700fe01443448297005500762618006802f006c013400d80a617a2005c00b0d120024009807f00ee000c070400b80660034005868900ee000c02a868100c50036005803306561cd43448a6100da000c03b89c317a600f4023808e8017002c0068647002e183417a86f5003a1cdc198801f1136217429c802a803f00fc2ad802e803b002c17a86f5003e201c45e833d00da019c00e85290e7900760058017003e22f437a82f5100e01b4033860d297e1fec184862d246a45b49948065003a016a00fc00b0052005c34480350f02230c00f80650ab60074033923500fe00ea00fc2f50dea183400f889a806b005c00586f505ea183444d8035007f007c03240358ab6019c8b680a6803f13bc015400b802e183417a86f5071a4e1c81189dd0762206c44d852900da002a006c01f001900be03384ef0121003600b80290c1a0bd437a8689012201b403384ef1136201c006807f008500a63418017800600a4344801700ee1a14030402b80da019a014c003007e0e3417a86890052008c448804a805301b465240178d12005c001807f0091005e344802900da005a014c2f50d12000c1c6807f14b600969c3916c802f000c03f8b9c8017019c37a838d0d06183417a868900160ebc40d87fd11360c2c2768017004604a403394e9026e01fc5c68ad90b4623ac35b400b80ce1bd41c68683003e01bc9c3902313ba073c17a83b110361ff4185860d11360104344801729d201cc005401f871a011200bc0030046019c019807f14c22ab452b82010d720b3c6d7400980121a0c00b8b4900120b8c00b868100ea307a005c4ad0a52002c27880190036325a005c5a701ba04dc00d800a8013004c0018008802b008c23b4011805e0202004c0350032006c014801f006600fc00a800900ce01940089513011500465e9806900be18340154009802a00cc00c801b005200245e98c97001e0bd4a748605011a4c5459186810d060fdc67994cd173500260148015071a00cc00f8011003600f4aa385a70b5a00246838bf729d2002a004c033007a02c46038683167e001c17184530012098200ac01b00520064019801518aa319c62e9181178500560148019006600545e98bbd004a439200ac0290036006403e8023002a1a0c3408b512ae2310a00ad181002901ae306802300ce016c03284ef113652aa01cc02314ae55c45494029806601c45ed803f0052006c038806d0072318468482f5026e0214895403980e230bc00d80710c0a327a014c02900ce00d60358082805300a42e38056805300a42e380388053007c2e380330052014401a860d0056024600d8064811f2fac5fa8bbb007a018a046cc6726263482000c0c30001022e09980a2811304cc4fa408582661a9a041d18b0001020641b800080ff1e9c000407b8266285a03cc1330e8901de45b800080eb58040004071a7320002036c563000101ae382800080d304cc6714067826631da032c13318e9018e0998bdc80c304cc665405f8266338202ec1331519016e0998a8a80af04cc548405582662f8a028c13317cd013e0998a8e809b04cc59c404982662dea021c13314a100ee0998b78807304cc61f40358266339a014c13319d1002e00086830d021d740058b8300522e32005c03519d62c3c017800a806b00c402e800b1631005600080150eba01fc62a86830d022d3c0188c40802b005457a4027802a2912012c1332b362f22011c75d0001007e9d38000803b159c000401b8ad2000200ac0150026006400d8133192e31d44a4902d10de441c6ae8689000201fc3d389808037171c0098c59002a2a9c32a809c803315ac00040158002006400a8003296e315200cc0150266000463a8019003653a403f802c8037000403f8aa08033000403f85948017002c013401786de000200ac001002a15ac64b4015802a171c64f4015800252dc00a80170d062e3200bc1330c4631d4341893b169e01244ee40158002005400b94b7189d005e00c8681002d0066099873518ea01248be8001026652dc3a24017800252dc62040158266000463a93431032441c0684013a96e0002008c6f50dee329a007c09317a5002600082672c0201c43d384e90596281c121829d0fd2247a003c0710001000e03f800180063f4400040038046000c000400589de1bdc3bc4001800a007c00280150d02425400040058fb600043418009299e15b42e380170fb6000401d800b006a00442e38025003610ec00e800f0c1a137c01982e32ae2575c00c86bb0e52001c3449287117a226c00984f10009004e009802912a600e201dc7db00021a0c00440118fb6000434180090066002c3ed84df05160a841718a2d2ae2082c262872900761aec021866f1a0a004424740498b4e16b4014404585ea1be419d4039807214b201ec5b3071a034a009c467002500e62e98012805f1664009402d8b8e3452003c2f5000d009684a95570047000434080148003) (q (ReplayFast.packedGroup 3 0x1be43418681007216cc00a80370c4e551200dd491001100160198004801f006c007401f8036029200ec0230061005e00d8aa28023006c68c400b8036326a002c01b0042183400f85c7000e0074012800500ca2a9c00b800b087a009c10084f500222952002c01b004a01b430686fd05ea171c014805700d60014a6787fb294a010a014c02509de183437e802709de0bd42e380231d924ca452f83fb2ae22a72013c00b110622fa012c06d0b8e2acc033800b087a08043408038803b01b400f85c70026001c00e81370c0a0214036945500cd007600d806d000e007c17a85c70026019400e8d09004a006c2e380788043) (ReplayFast.packedGroup 2 0x8019000a0044004806d194e002c0068033000601a469e8007001e006a006c5b300660034003400980060014008806d157e013c56280170012021a008c0050066001c2e38011002a007c0368ca709de144c42c880322e2004c6374015802a171c3d7801d11d1005600185c71a91002600482f5071a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35095 : (runProg 6 (evenMask 217) (s35095,get4 s35095 0) p35095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R (R Z7450 u16 16) u28 28),(R u1 Z3 1)⟩,⟨Z882,Z4591,Z882,Z882⟩,⟨(R Z1735 u36 36),Z5381,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2497 108),Z6758,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R Z163 u36 36),Z3794,(R Z7646 u28 28),(R Z163 u36 36)⟩,⟨Z1088,(R (R (R Z4821 u29 29) u76 76) u93 93),Z1088,Z1088⟩,⟨Z1954,(R (R Z5519 u29 29) u93 93),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6920,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z4971 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R Z7076 u16 16),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4350,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1544 126),Z5246,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2332,(R Z6318 u16 16),Z2332,Z2332⟩,⟨Z3339,Z7272,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7477 u16 16) u116 116),(R u65 Z21 65)⟩,⟨Z908,Z4647,Z908,Z908⟩,⟨Z1763,(R (R Z5421 u29 29) u93 93),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6790 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z261,Z3840,Z7699,Z261⟩,⟨(R Z1127 u118 118),(R Z4862 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5551 u29 29) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2859 120),Z6953,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4100,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5021,Z1336,Z1336⟩,⟨(R u108 Z2177 108),Z5796,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3103 108),(R (R Z7135 u28 28) u116 116),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z681,(R (R Z4394 u29 29) u93 93),Z681,Z681⟩,⟨Z1597,Z5284,Z1597,Z1597⟩,⟨(R u126 Z2391 126),(R Z6442 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7302 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7550 u116 116),(R u1 Z37 1)⟩,⟨Z961,(R (R (R Z4737 u29 29) u76 76) u93 93),Z961,Z961⟩,⟨(R u100 Z1845 100),Z5454,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,(R (R Z6846 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z3885,(R Z7751 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R (R Z5579 u29 29) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7002,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨(R Z1366 u28 28),Z5200,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2221 108),Z5842,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3247,(R Z7196 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z702,Z4430,Z702,Z702⟩,⟨Z1644,Z5320,Z1644,Z1644⟩,⟨Z2423,Z6574,Z2423,Z2423⟩,⟨Z3443,Z7377,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7597,(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4785 u29 29) u76 76) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1900 117),Z5480,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2663 u116 116),(R Z6891 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3998 u76 76),(R Z7789 u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z4935,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2070 120),Z5632,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7039,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z514,Z4292,Z514,Z514⟩,⟨Z1392,(R (R Z5225 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u108 Z2274 108),Z6058,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3303 126),Z7241,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4550,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1680,Z5345,Z1680,Z1680⟩,⟨(R Z2452 u79 79),(R Z6710 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3503,(R Z7416 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7455 u16 16),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),Z4602,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1740 100),Z5388,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2504,Z6768,Z2504,Z2504⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3817,(R Z7658 u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1103,(R Z4830 u76 76),Z1103,Z1103⟩,⟨Z1963,(R (R Z5534 u29 29) u93 93),Z1963,Z1963⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4978 u29 29) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z7089,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4371 u29 29) u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R Z2342 u125 125),(R Z6338 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z7277,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7491 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z4670,Z917,Z917⟩,⟨Z1782,(R (R Z5425 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u54 Z2573 54),(R Z6808 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z270,Z3860,(R Z7721 u116 116),Z270⟩,⟨(R u7 Z1135 7),(R Z4868 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R Z5557 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2864 117),Z6968,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,⟨Z1340,Z5029,Z1340,Z1340⟩,⟨Z2202,Z5806,Z2202,Z2202⟩,⟨(R u126 Z3202 126),Z7160,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z686,(R (R Z4400 u29 29) u93 93),Z686,Z686⟩,⟨(R Z1604 u79 79),Z5291,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2402,Z6498,Z2402,Z2402⟩,⟨Z3413,Z7325,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R Z4745 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1851 100),Z5458,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2634,Z6863,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3919 u29 29) u93 93),(R (R Z7757 u28 28) u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z4893 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5601,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z2947 57),Z7010,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4262,Z485,Z485⟩,⟨Z1372,(R (R Z5208 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u108 Z2225 108),Z5856,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3257,(R Z7201 u16 16),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4443,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R (R Z5327 u29 29) u93 93),Z1652,Z1652⟩,⟨Z2428,Z6602,Z2428,Z2428⟩,⟨Z3449,(R Z7386 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z7613,Z88⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z4797 u76 76),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u117 Z1911 117),Z5493,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6895,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4014 u76 76),Z7824,(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z4944,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5646,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7047,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4308,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1424,(R (R Z5229 u29 29) u93 93),Z1424,Z1424⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6130 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z4558,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5363,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6725,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3519,(R (R Z7421 u16 16) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R Z7463 u16 16),(R u1 Z13 1)⟩,⟨Z897,Z4619,Z897,Z897⟩,⟨(R u100 Z1749 100),Z5395,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z6774,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7671 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z4837 u76 76),Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R (R Z5540 u29 29) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2850 u56 56),(R Z6933 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4082,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5004,Z1317,Z1317⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5768,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7104,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R (R Z4382 u29 29) u93 93),Z657,Z657⟩,⟨Z1563,Z5271,Z1563,Z1563⟩,⟨(R Z2347 u125 125),Z6374,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R Z7285 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7516,(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z4690,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1790 u36 36),Z5432,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2596,Z6815,Z2596,Z2596⟩⟩,⟨⟨Z291,Z3864,(R Z7735 u28 28),Z291⟩,⟨(R u7 Z1143 7),(R Z4874 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R (R Z5564 u29 29) u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2913 120),Z6976,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z453,Z4195,Z453,Z453⟩,⟨Z1358,Z5046,Z1358,Z1358⟩,⟨Z2208,Z5818,Z2208,Z2208⟩,⟨(R u126 Z3209 126),Z7183,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z691,(R (R Z4413 u29 29) u93 93),Z691,Z691⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2406,Z6522,Z2406,Z2406⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7588 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z4771 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5465,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2655,Z6871,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),Z7770,(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R (R Z4923 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2057 100),Z5608,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2952 121),(R Z7020 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4276,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1377,Z5213,Z1377,Z1377⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R Z3261 u125 125),(R Z7217 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,(R (R Z5332 u29 29) u93 93),Z1657,Z1657⟩,⟨Z2435,Z6634,Z2435,Z2435⟩,⟨Z3456,(R Z7405 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R Z7621 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4807 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z5508,Z1925,Z1925⟩,⟨(R u117 Z2758 117),Z6900,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4022 u76 76),Z7834,(R u7 Z341 7)⟩,⟨(R u120 Z1228 120),Z4953,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z5717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7068 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z548,(R (R Z4316 u29 29) u93 93),Z548,Z548⟩,⟨(R u84 Z1431 84),Z5236,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z6250,Z2310,Z2310⟩,⟨Z3321,(R (R Z7255 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z4567,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5367,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2485 108),Z6745,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7437 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R Z7471 u16 16),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z4630,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1753 100),Z5407,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6784 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,Z7677,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z4854 u76 76),Z1123,Z1123⟩,⟨Z1977,(R (R Z5545 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6939 u16 16),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4088,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,Z5012,Z1325,Z1325⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5782,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4388 u29 29) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z5277,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2384 126),(R Z6410 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,(R Z7295 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7533,(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z4708,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1797 100),Z5436,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,(R Z6839 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z295,Z3880,(R Z7742 u28 28),Z295⟩,⟨(R u7 Z1149 7),(R Z4881 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R Z5570 u29 29) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6993 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨(R Z1362 u28 28),Z5195,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2215,Z5831,Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7191 u16 16),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4417 u29 29) u93 93),Z696,Z696⟩,⟨Z1637,(R (R Z5313 u29 29) u93 93),Z1637,Z1637⟩,⟨Z2411,(R Z6550 u28 28),Z2411,Z2411⟩,⟨Z3434,(R Z7356 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z4776 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z5472,Z1893,Z1893⟩,⟨Z2659,Z6887,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),(R Z3990 u76 76),(R Z7780 u116 116),(R u71 Z322 71)⟩,⟨Z1210,Z4928,Z1210,Z1210⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5617,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u121 Z2957 121),(R Z7025 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z497,Z4283,Z497,Z497⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨(R u108 Z2269 108),(R Z6022 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3293 126),Z7224,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4532,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5338 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,Z6654,Z2444,Z2444⟩,⟨Z3491,(R Z7412 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3764,(R Z7630 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R (R Z4817 u29 29) u76 76) u93 93),Z1079,Z1079⟩,⟨(R u54 Z1936 54),(R (R Z5513 u29 29) u93 93),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6911,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4030 u76 76),(R Z7852 u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z4965,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5732,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),(R (R Z7072 u16 16) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4338,Z599,Z599⟩,⟨(R Z1443 u76 76),Z5240,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6302 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,Z5374,Z1717,Z1717⟩,⟨Z2490,Z6752,Z2490,Z2490⟩,⟨Z3551,(R (R Z7445 u16 16) u28 28),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R (R (R Z7451 u16 16) u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z884,Z4594,Z884,Z884⟩,⟨(R Z1736 u36 36),Z5382,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u108 Z2498 108),Z6759,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3795,(R Z7647 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u54 Z1089 54),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1955,(R (R Z5520 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6922 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u93 93),(R (R Z4972 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2121 121),Z5753,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z7077 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4362,Z632,Z632⟩,⟨(R u126 Z1545 126),Z5258,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2334,(R Z6322 u16 16),Z2334,Z2334⟩,⟨Z3341,Z7273,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7478 u16 16),(R u65 Z22 65)⟩,⟨Z909,Z4651,Z909,Z909⟩,⟨Z1765,(R (R Z5422 u29 29) u93 93),Z1765,Z1765⟩,⟨Z2560,(R (R Z6791 u16 16) u116 116),Z2560,Z2560⟩⟩,⟨⟨Z267,Z3854,(R Z7703 u116 116),Z267⟩,⟨(R Z1128 u118 118),(R Z4863 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5552 u29 29) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2860 120),(R Z6961 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4104,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5022,Z1337,Z1337⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨(R u108 Z3107 108),Z7139,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z682,(R (R Z4396 u29 29) u93 93),Z682,Z682⟩,⟨(R (R Z1600 u79 79) u93 93),Z5285,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u126 Z2393 126),Z6446,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7304 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7552,(R u1 Z38 1)⟩,⟨Z969,(R Z4740 u76 76),Z969,Z969⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5455,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2625,Z6850,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R Z7753 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z4888 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R Z5580 u29 29) u93 93),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,(R (R Z4258 u29 29) u93 93),Z476,Z476⟩,⟨Z1368,Z5202,Z1368,Z1368⟩,⟨(R u108 Z2222 108),Z5846,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3254,(R Z7197 u16 16),Z3254,Z3254⟩⟩,⟨⟨Z703,Z4434,Z703,Z703⟩,⟨Z1646,Z5321,Z1646,Z1646⟩,⟨Z2425,Z6578,Z2425,Z2425⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7599,(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4788 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,Z5481,Z1902,Z1902⟩,⟨(R Z2664 u116 116),Z6892,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4006 u76 76),Z7797,(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4936,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 Z2072 120),Z5633,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,Z4294,Z515,Z515⟩,⟨Z1393,(R (R Z5226 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6074,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7242,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z811,Z4551,Z811,Z811⟩,⟨(R u65 Z1689 65),Z5346,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u79 79),Z6713,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3505,(R Z7417 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R (R Z7459 u16 16) u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z4614,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1741 100),Z5389,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2507,Z6770,Z2507,Z2507⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3818,Z7661,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1104,(R Z4831 u76 76),Z1104,Z1104⟩,⟨Z1965,(R (R Z5535 u29 29) u93 93),Z1965,Z1965⟩,⟨(R (R Z2846 u53 53) u56 56),Z6929,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨Z387,(R (R Z4066 u29 29) u93 93),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4983,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),(R Z7097 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4372 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1559,Z5267,Z1559,Z1559⟩,⟨(R Z2344 u125 125),(R (R Z6342 u16 16) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7492,(R u65 Z26 65)⟩,⟨Z935,Z4671,Z935,Z935⟩,⟨(R Z1787 u36 36),(R (R Z5426 u29 29) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2576,Z6809,Z2576,Z2576⟩⟩,⟨⟨Z288,Z3861,Z7722,Z288⟩,⟨(R u7 Z1137 7),(R Z4869 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R (R Z5558 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2865 117),(R Z6972 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z443,Z4120,Z443,Z443⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,⟨(R u126 Z3203 126),Z7162,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z687,(R (R Z4402 u29 29) u93 93),Z687,Z687⟩,⟨(R (R Z1605 u79 79) u93 93),Z5292,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2403,Z6502,Z2403,Z2403⟩,⟨Z3422,Z7326,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7572,(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),(R Z4749 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5459,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2635,Z6864,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3935,(R Z7762 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z4897 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z5602,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7016,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4272,Z486,Z486⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨Z2226,Z5862,Z2226,Z2226⟩,⟨(R Z3258 u125 125),Z7208,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4447,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1653,(R (R Z5329 u29 29) u93 93),Z1653,Z1653⟩,⟨Z2429,Z6610,Z2429,Z2429⟩,⟨Z3451,(R Z7398 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z7615,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z4799 u29 29) u76 76) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u117 Z1914 117),Z5497,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6896,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4018 u76 76),Z7826,(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z4946,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u120 Z2076 120),Z5708,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,Z7048,Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4310,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),(R (R Z5230 u29 29) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6174 u16 16),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z825 1),Z4559,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6728,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3521,(R Z7427 u16 16),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R Z7465 u16 16),(R u1 Z14 1)⟩,⟨Z899,Z4623,Z899,Z899⟩,⟨(R u100 Z1750 100),Z5396,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6776,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z7673,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4850 u76 76),Z1114,Z1114⟩,⟨(R Z1974 u118 118),(R (R Z5541 u29 29) u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2851 u53 53),(R Z6934 u16 16),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z402 1),Z4083,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1319,Z5006,Z1319,Z1319⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5769,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4383 u29 29) u93 93),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1574 u29 29),Z5272,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2377 126),Z6378,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7286,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7524 u28 28),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z4692,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨(R (R Z2607 u116 116) u118 118),Z6823,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,Z3866,(R Z7736 u28 28),Z292⟩,⟨(R u7 Z1145 7),(R Z4875 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R Z5565 u29 29) u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2914 120),Z6979,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z454,(R (R Z4199 u29 29) u93 93),Z454,Z454⟩,⟨Z1359,Z5050,Z1359,Z1359⟩,⟨(R Z2210 u44 44),Z5821,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7185,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z692,(R (R Z4414 u29 29) u93 93),Z692,Z692⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5305,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2407,(R Z6534 u28 28),Z2407,Z2407⟩,⟨Z3428,(R Z7341 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z4773 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5466,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2656,Z6884,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R Z3983 u76 76),(R Z7774 u116 116),(R u71 Z318 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4924,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,Z5609,Z2058,Z2058⟩,⟨(R u121 Z2953 121),Z7021,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4278,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1384,Z5214,Z1384,Z1384⟩,⟨Z2234,(R Z5990 u28 28),Z2234,Z2234⟩,⟨(R Z3263 u125 125),Z7220,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z799,Z4462,Z799,Z799⟩,⟨Z1658,(R (R Z5333 u29 29) u93 93),Z1658,Z1658⟩,⟨Z2438,Z6642,Z2438,Z2438⟩,⟨Z3458,(R Z7406 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,Z7622,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z4813 u29 29) u76 76) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1928,(R (R Z5510 u29 29) u93 93),Z1928,Z1928⟩,⟨(R u117 Z2761 117),Z6905,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4026 u76 76),(R Z7835 u116 116),(R u7 Z344 7)⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z5718,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z7069 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4318,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1433,Z5237,Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),Z6270,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z7258,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z845 65),Z4568,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5368,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2486 108),Z6748,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3546,(R Z7438 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7473 u16 16),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z4642,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1754 100),Z5411,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),(R Z6786 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R Z4857 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5546 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6940 u16 16),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4091,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z5013,Z1326,Z1326⟩,⟨(R u108 Z2166 108),Z5790,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7131 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4390 u29 29) u93 93),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1584,Z5278,Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z6422,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7298 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7537 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z4730,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1799 100),Z5437,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2617,(R Z6841 u28 28),Z2617,Z2617⟩⟩,⟨⟨Z296,Z3881,(R Z7743 u28 28),Z296⟩,⟨(R u71 Z1158 71),(R Z4882 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5571 u29 29) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6994 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z461,Z4246,Z461,Z461⟩,⟨(R Z1363 u28 28),Z5197,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2217 108),Z5837,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7192 u16 16) u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z699,(R (R Z4418 u29 29) u93 93),Z699,Z699⟩,⟨Z1638,Z5316,Z1638,Z1638⟩,⟨Z2412,(R (R Z6562 u28 28) u116 116),Z2412,Z2412⟩,⟨Z3437,Z7364,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7594 u28 28),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4778 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u53 53),Z5473,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2660 u116 116),Z6888,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3991 u76 76),Z7782,(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z4929,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),Z5619,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2961 121),Z7026,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6026,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u126 Z3294 126),Z7231,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4546,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5339 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u79 79),(R Z6682 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,(R (R Z7413 u16 16) u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z7631,Z141⟩,⟨(R u54 Z1080 54),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R (R Z5514 u29 29) u93 93),Z1937,Z1937⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6912,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4032 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R Z4966 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z5737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z7073 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4342,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1539 126),Z5241,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2321 u61 61),(R Z6306 u16 16),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3328,(R Z7263 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z856 65),Z4586,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5375,Z1729,Z1729⟩,⟨(R u108 Z2491 108),(R Z6754 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,(R (R Z7446 u16 16) u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7453 u16 16),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z4595,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1738 u36 36),Z5383,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2499 108),Z6761,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3799,(R (R Z7650 u28 28) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R u54 Z1092 54),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1957,(R (R Z5532 u29 29) u93 93),Z1957,Z1957⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6923,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4059,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R Z4973 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5754,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z7079 u16 16),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4366,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1546 126),Z5261,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,(R Z6326 u16 16),Z2336,Z2336⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3627,(R Z7480 u16 16),(R u65 Z23 65)⟩,⟨Z910,Z4654,Z910,Z910⟩,⟨Z1777,(R (R Z5423 u29 29) u93 93),Z1777,Z1777⟩,⟨(R u54 Z2567 54),Z6800,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z268,Z3858,Z7712,Z268⟩,⟨Z1129,(R Z4866 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R (R Z5553 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2862 117),Z6964,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5023,Z1338,Z1338⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R Z3119 u116 116),Z7152,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z683,(R (R Z4397 u29 29) u93 93),Z683,Z683⟩,⟨(R (R Z1602 u79 79) u93 93),Z5286,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u126 Z2394 126),Z6466,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7555 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z4741 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1848 100),Z5456,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z6853,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3911,(R Z7754 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z4889 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z5586 u29 29) u93 93),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u57 Z2945 57),Z7006,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,(R (R Z4259 u29 29) u93 93),Z483,Z483⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z5852,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3255,(R Z7199 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z704,Z4435,Z704,Z704⟩,⟨Z1649,Z5322,Z1649,Z1649⟩,⟨Z2426,Z6590,Z2426,Z2426⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7606,(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z4791 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u117 Z1903 117),Z5482,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z6893,Z2665,Z2665⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4010 u76 76),Z7818,(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,(R (R Z4938 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5641,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,Z4296,Z519,Z519⟩,⟨Z1421,(R (R Z5227 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6110 u16 16),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7243,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4554,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5347,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,⟨Z3506,(R Z7418 u16 16),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3606,(R Z7461 u16 16),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z4616,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z5390,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6772,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3821,Z7667,Z194⟩,⟨Z1105,(R Z4832 u76 76),Z1105,Z1105⟩,⟨Z1968,(R (R Z5536 u29 29) u93 93),Z1968,Z1968⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6930 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4067 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4985,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2136,Z5762,Z2136,Z2136⟩,⟨(R u121 Z3057 121),Z7100,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4377 u29 29) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1560,Z5268,Z1560,Z1560⟩,⟨(R Z2345 u125 125),Z6350,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7495,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z4686,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1788 u36 36),(R (R Z5429 u29 29) u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u54 Z2579 54),Z6811,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z289,Z3862,(R Z7733 u28 28),Z289⟩,⟨(R u7 Z1139 7),(R Z4870 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z5559 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2866 117),Z6973,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z444,Z4191,Z444,Z444⟩,⟨Z1352,Z5036,Z1352,Z1352⟩,⟨Z2206,Z5816,Z2206,Z2206⟩,⟨(R u126 Z3205 126),Z7179,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z689,(R (R Z4403 u29 29) u93 93),Z689,Z689⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2404,Z6506,Z2404,Z2404⟩,⟨Z3424,Z7329,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z7578 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R Z4768 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5463,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2651,Z6866,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z4921,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5603,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2949 121),Z7017,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4274,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R Z3259 u125 125),Z7209,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4448,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1654,(R (R Z5330 u29 29) u93 93),Z1654,Z1654⟩,⟨Z2430,Z6618,Z2430,Z2430⟩,⟨Z3452,(R Z7402 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,Z7618,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4802 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z5498,Z1919,Z1919⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6898,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4019 u76 76),(R Z7830 u116 116),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4950,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z7053 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4314 u29 29) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,(R (R Z5233 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6194 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3319,(R Z7252 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z827 1),Z4560,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5365,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6733 u16 16),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7428 u16 16),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R Z7468 u16 16),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4626,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1751 100),Z5397,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),(R Z6780 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7675,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z4851 u76 76),Z1116,Z1116⟩,⟨(R Z1975 u118 118),(R (R Z5543 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6936 u16 16) u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5007,Z1320,Z1320⟩,⟨(R (R Z2160 u44 44) u58 58),Z5778,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3069,Z7122,Z3069,Z3069⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4386 u29 29) u93 93),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1577 u29 29),Z5275,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 Z2380 126),(R Z6394 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7290 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨(R u100 Z1793 100),Z5434,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6826,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z3868,(R Z7738 u28 28),Z293⟩,⟨(R u7 Z1146 7),(R Z4876 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R (R Z5566 u29 29) u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2924 120),Z6981,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z455,(R (R Z4200 u29 29) u93 93),Z455,Z455⟩,⟨Z1360,Z5193,Z1360,Z1360⟩,⟨(R Z2212 u44 44),Z5826,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,(R Z7188 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z693,(R (R Z4415 u29 29) u93 93),Z693,Z693⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5306,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2408,(R Z6542 u28 28),Z2408,Z2408⟩,⟨Z3430,Z7342,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),(R Z4774 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5467,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2657,Z6885,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),(R Z3986 u76 76),Z7776,(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),Z4926,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2059 120),Z5611,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2955 121),Z7022,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4279,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1385,Z5215,Z1385,Z1385⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨(R u126 Z3291 126),Z7221,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z800,Z4466,Z800,Z800⟩,⟨Z1659,(R (R Z5334 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2439,(R Z6646 u116 116),Z2439,Z2439⟩,⟨Z3488,(R Z7408 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,Z7624,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z4815 u29 29) u76 76) u93 93),Z1076,Z1076⟩,⟨Z1931,(R (R Z5511 u29 29) u93 93),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z6908,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4027 u76 76),Z7836,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z4956,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5726,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z7070 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4330,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),Z5238,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6294 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3324,Z7259,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z847 65),Z4570,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5372,Z1706,Z1706⟩,⟨(R u108 Z2487 108),(R Z6749 u16 16),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,(R (R Z7442 u16 16) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7474 u16 16),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z4644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,(R (R Z5418 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6787 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R Z7691 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R Z4858 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z5549 u29 29) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2856 120),(R Z6941 u16 16),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5015,Z1328,Z1328⟩,⟨(R u108 Z2173 108),Z5791,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4391 u29 29) u93 93),Z679,Z679⟩,⟨Z1586,Z5279,Z1586,Z1586⟩,⟨(R u126 Z2388 126),Z6426,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z7300 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7546,Z35⟩,⟨(R u84 Z950 84),Z4732,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,Z5438,Z1808,Z1808⟩,⟨Z2619,(R Z6842 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z297,Z3882,(R Z7748 u28 28),Z297⟩,⟨(R u71 Z1161 71),(R Z4883 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R (R Z5575 u29 29) u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6995 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z462,Z4248,Z462,Z462⟩,⟨(R Z1364 u28 28),Z5198,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2219 108),Z5838,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7193 u16 16),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z700,(R (R Z4419 u29 29) u93 93),Z700,Z700⟩,⟨Z1640,Z5318,Z1640,Z1640⟩,⟨Z2413,(R Z6566 u28 28),Z2413,Z2413⟩,⟨Z3439,Z7367,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R (R Z7595 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4782 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1897 u53 53),Z5475,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2661 u116 116),Z6889,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3994 u29 29) u76 76) u93 93),Z7784,(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4930,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u100 Z2067 100),Z5625,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2962 121),Z7035,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,Z4290,Z500,Z500⟩,⟨Z1390,(R (R Z5222 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u108 Z2271 108),Z6030,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7232,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4548,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1674 1),Z5341,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u79 79),Z6686,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3500,(R Z7414 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3789,Z7637,Z152⟩,⟨Z1082,(R (R (R Z4819 u29 29) u76 76) u93 93),Z1082,Z1082⟩,⟨(R u54 Z1940 54),(R (R Z5515 u29 29) u93 93),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6916,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4042 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R (R Z4968 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z7074 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,Z4346,Z621,Z621⟩,⟨(R u126 Z1541 126),Z5242,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,(R (R Z6310 u16 16) u28 28),Z2323,Z2323⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨Z859,Z4587,Z859,Z859⟩,⟨Z1730,Z5376,Z1730,Z1730⟩,⟨(R u108 Z2493 108),Z6755,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3564,(R (R Z7447 u16 16) u28 28),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7454 u16 16),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4598,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1739 100),Z5384,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2500,Z6767,Z2500,Z2500⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3800,Z7654,(R (R Z166 u20 20) u36 36)⟩,⟨(R u54 Z1095 54),(R Z4827 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1959,(R (R Z5533 u29 29) u93 93),Z1959,Z1959⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),Z6925,(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,(R (R Z4977 u29 29) u93 93),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R (R Z7080 u16 16) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4370 u29 29) u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1547 u93 93),Z5262,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2339,(R Z6330 u16 16),Z2339,Z2339⟩,⟨Z3352,(R Z7276 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7486 u16 16) u116 116),(R u65 Z24 65)⟩,⟨Z915,Z4668,Z915,Z915⟩,⟨Z1779,(R (R Z5424 u29 29) u93 93),Z1779,Z1779⟩,⟨Z2570,Z6803,Z2570,Z2570⟩⟩,⟨⟨Z269,Z3859,Z7718,Z269⟩,⟨(R u7 Z1132 7),(R Z4867 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R (R Z5554 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),Z6965,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z436,Z4118,Z436,Z436⟩,⟨Z1339,Z5027,Z1339,Z1339⟩,⟨Z2200,Z5805,Z2200,Z2200⟩,⟨(R u126 Z3200 126),Z7158,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z685,(R (R Z4399 u29 29) u93 93),Z685,Z685⟩,⟨(R (R Z1603 u79 79) u93 93),Z5290,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7556,(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z4743 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5457,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2632,Z6856,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3915,(R Z7756 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z4892 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z5599,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2946 57),(R Z7007 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R (R Z4260 u29 29) u93 93),Z484,Z484⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z5855,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3256,(R (R Z7200 u16 16) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),Z4439,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z5326,Z1651,Z1651⟩,⟨Z2427,(R Z6594 u116 116),Z2427,Z2427⟩,⟨Z3447,Z7385,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z87,Z3753,Z7612,Z87⟩,⟨(R Z1046 u53 53),(R Z4793 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),Z5488,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6894,Z2668,Z2668⟩⟩,⟨⟨Z334,(R Z4012 u76 76),Z7820,Z334⟩,⟨(R u120 Z1223 120),Z4941,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z2074 100),Z5642,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7046,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,Z4306,Z535,Z535⟩,⟨(R u84 Z1422 84),(R (R Z5228 u29 29) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2280 108),Z6126,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3306 126),(R Z7248 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4555,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5351,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6715,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R Z7420 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3608,(R Z7462 u16 16),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z4618,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z5391,Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3822,Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R Z4833 u76 76),Z1107,Z1107⟩,⟨(R Z1971 u118 118),(R (R Z5537 u29 29) u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6931,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4068 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5002,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z5763,Z2145,Z2145⟩,⟨(R u121 Z3058 121),Z7101,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,(R (R Z4379 u29 29) u93 93),Z652,Z652⟩,⟨Z1562,Z5269,Z1562,Z1562⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,(R Z7281 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7506,(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z4688,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1789 u36 36),(R (R Z5430 u29 29) u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2584 u58 58),Z6812,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z290,Z3863,(R Z7734 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R Z4871 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R (R Z5560 u29 29) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2912 120),Z6975,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z452,Z4194,Z452,Z452⟩,⟨Z1355,Z5040,Z1355,Z1355⟩,⟨Z2207,Z5817,Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z7182,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z690,(R (R Z4404 u29 29) u93 93),Z690,Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5297,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z6510,Z2405,Z2405⟩,⟨Z3425,Z7336,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7582,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1857 100),Z5464,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),(R Z3975 u76 76),Z7769,(R u7 Z316 7)⟩,⟨Z1182,Z4922,Z1182,Z1182⟩,⟨(R (R Z2056 u36 36) u56 56),Z5607,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),Z7019,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4275,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨Z2232,(R Z5970 u16 16),Z2232,Z2232⟩,⟨(R Z3260 u125 125),Z7210,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),Z4450,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1655,(R (R Z5331 u29 29) u93 93),Z1655,Z1655⟩,⟨Z2433,Z6630,Z2433,Z2433⟩,⟨Z3454,(R Z7404 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,Z7620,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4805 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨(R u117 Z2757 117),(R Z6899 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4020 u76 76),Z7831,(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4952 u29 29) u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2086 57),Z5716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7062,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4315 u29 29) u93 93),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1429 84),(R (R Z5234 u29 29) u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨Z3320,(R Z7254 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z840 65),Z4562,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6742,Z2484,Z2484⟩,⟨Z3524,(R Z7435 u16 16),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R Z7469 u16 16),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z4628,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1752 100),Z5402,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R Z7676 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z4853 u76 76),Z1119,Z1119⟩,⟨(R Z1976 u118 118),(R (R Z5544 u29 29) u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6937 u16 16),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5011,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z5781,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4387 u29 29) u93 93),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1578,Z5276,Z1578,Z1578⟩,⟨(R u126 Z2382 126),Z6398,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,(R Z7292 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7532,(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z4706,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1794 100),Z5435,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6833,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z294,Z3875,(R (R Z7739 u28 28) u116 116),Z294⟩,⟨(R u7 Z1148 7),(R Z4877 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5567 u29 29) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6986,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z456,Z4212,Z456,Z456⟩,⟨Z1361,(R (R Z5194 u29 29) u93 93),Z1361,Z1361⟩,⟨(R Z2213 u44 44),Z5827,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3231,(R Z7189 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z695,(R (R Z4416 u29 29) u93 93),Z695,Z695⟩,⟨Z1635,Z5312,Z1635,Z1635⟩,⟨Z2409,(R Z6546 u28 28),Z2409,Z2409⟩,⟨Z3433,Z7347,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7591 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z4775 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨Z2658,(R Z6886 u16 16),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z3988 u76 76),Z7777,(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4927,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u100 Z2061 100),Z5612,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2956 121),Z7024,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4282,Z493,Z493⟩,⟨Z1386,Z5216,Z1386,Z1386⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7222,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z804,Z4515,Z804,Z804⟩,⟨(R u1 Z1663 1),(R (R Z5335 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z6650,Z2441,Z2441⟩,⟨Z3489,(R (R Z7409 u16 16) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R Z7625 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R (R Z4816 u29 29) u76 76) u93 93),Z1077,Z1077⟩,⟨(R u54 Z1934 54),(R (R Z5512 u29 29) u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6910,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4028 u76 76),(R Z7846 u116 116),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z4958,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),Z5730,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3030 57),(R Z7071 u16 16),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4334,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),Z5239,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6298 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,Z7260,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5373,Z1712,Z1712⟩,⟨Z2489,Z6751,Z2489,Z2489⟩,⟨Z3550,(R (R Z7444 u16 16) u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7476 u16 16),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z4646,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1756,(R (R Z5420 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6788 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z247,Z3839,(R (R Z7695 u28 28) u116 116),Z247⟩,⟨(R Z1126 u118 118),(R Z4860 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5550 u29 29) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2858 120),(R Z6943 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4096,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5019,Z1331,Z1331⟩,⟨(R u108 Z2175 108),Z5794,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7134 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4392 u29 29) u93 93),Z680,Z680⟩,⟨Z1588,Z5283,Z1588,Z1588⟩,⟨(R u126 Z2390 126),Z6430,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7301 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7547,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4734 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,Z5442,Z1817,Z1817⟩,⟨Z2620,(R Z6843 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z298,Z3883,(R Z7749 u28 28),Z298⟩,⟨(R u71 Z1163 71),(R Z4884 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z5576 u29 29) u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z6999 u28 28) u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨(R Z1365 u28 28),Z5199,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2220 108),Z5841,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3245,(R Z7195 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z701,(R (R Z4420 u29 29) u93 93),Z701,Z701⟩,⟨Z1642,Z5319,Z1642,Z1642⟩,⟨Z2415,Z6570,Z2415,Z2415⟩,⟨Z3441,Z7371,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4783 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1899,Z5476,Z1899,Z1899⟩,⟨(R Z2662 u116 116),Z6890,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z3996 u29 29) u76 76) u93 93),(R Z7785 u116 116),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z4931,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5626,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u121 Z2963 121),(R Z7038 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4291,Z503,Z503⟩,⟨Z1391,(R (R Z5224 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6042 u16 16),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u126 Z3302 126),Z7233,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z808 u79 79),Z4549,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u1 Z1675 1),Z5344,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2451 u79 79),(R Z6702 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3501,(R Z7415 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z7645 u28 28),(R Z162 u20 20)⟩,⟨(R u54 Z1086 54),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1951,(R (R Z5516 u29 29) u93 93),Z1951,Z1951⟩,⟨(R (R u117 Z2771 117) u125 125),Z6919,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4046 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z4969 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z5745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z7075 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z623 u29 29),Z4347,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 Z1542 126),Z5245,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2325,(R Z6314 u16 16),Z2325,Z2325⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨Z864,Z4590,Z864,Z864⟩,⟨(R Z1734 u36 36),Z5380,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2495,Z6756,Z2495,Z2495⟩,⟨Z3566,(R (R Z7448 u16 16) u28 28),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35095 ok35095)
