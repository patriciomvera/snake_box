import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s10653 : Store4 := (node (node (node (node (node (lf 286725) (lf 57731273252903) (lf 6641602571436743295004) (lf 286725)) (node (lf 118209782210711) (lf 3162383) (lf 963869284760207412) (lf 118209782210711)) (node (lf 24741897609229) (lf 98965106622488) (lf 16442982448) (lf 24741897609229)) (node (lf 55531042086981) (lf 1117009264881107028) (lf 999881586957139990) (lf 55531042086981))) (node (node (lf 7158066364012550996100) (lf 2023651) (lf 8412670146501176623132) (lf 7158066364012550996100)) (node (lf 121506840682645) (lf 3506485) (lf 8043744286519220420662) (lf 121506840682645)) (node (lf 434227) (lf 981870486713761803) (lf 5682263784414951669772) (lf 434227)) (node (lf 186922681647172) (lf 1117012563684425818) (lf 999900283486847014) (lf 186922681647172))) (node (node (lf 1155211) (lf 8523800679) (lf 9150404810258172526636) (lf 1155211)) (node (lf 10805829789) (lf 3391829) (lf 125351037239372) (lf 10805829789)) (node (lf 7010591510958326464662) (lf 94566456066059) (lf 6051225687487578062860) (lf 7010591510958326464662)) (node (lf 16644751572) (lf 136347898544139) (lf 16644751572) (lf 16644751572))) (node (node (lf 3288473609) (lf 1810621) (lf 9150611975841031946284) (lf 3288473609)) (node (lf 15369347237) (lf 3375481) (lf 9150611998930776129622) (lf 15369347237)) (node (lf 1548469) (lf 954863185621057590) (lf 693635709696950292) (lf 1548469)) (node (lf 69825498701911) (lf 6443073560) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 548899) (lf 1859755) (lf 9150359765465805717532) (lf 548899)) (node (lf 963870386419851398) (lf 3490073) (lf 1116991671688233012) (lf 963870386419851398)) (node (lf 103365704237196) (lf 119855827861528) (lf 16442228784) (lf 103365704237196)) (node (lf 5302214727) (lf 981902375571374166) (lf 87971265380378) (lf 5302214727))) (node (node (lf 11074183301) (lf 1859763) (lf 85768752857116) (lf 11074183301)) (node (lf 8117288054694580748428) (lf 3359035) (lf 1026920777310273590) (lf 8117288054694580748428)) (node (lf 1482805) (lf 1116978477548142603) (lf 6272559594774731063308) (lf 1482805)) (node (lf 1761367) (lf 9060532320) (lf 909820588183830570) (lf 1761367))) (node (node (lf 1155085) (lf 7986667575) (lf 94564443062316) (lf 1155085)) (node (lf 11476967587) (lf 3424599) (lf 136347898544204) (lf 11476967587)) (node (lf 12416639157) (lf 954862086109429812) (lf 7010501415318493364236) (lf 12416639157)) (node (lf 1558295504352788506) (lf 1026906483658555416) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 14161207443) (lf 1720444884563509310) (lf 8043600170231632674868) (lf 14161207443)) (node (lf 12282290339) (lf 3506553) (lf 1026940570264436826) (lf 12282290339)) (node (lf 1564735) (lf 1026920777309929483) (lf 738671705970737172) (lf 1564735)) (node (lf 14967062686) (lf 8456339480) (lf 14967062686) (lf 14967062686)))) (node (node (node (lf 1335429) (lf 827437) (lf 9150395794262824747036) (lf 1335429)) (node (lf 6107144219) (lf 3162407) (lf 1116991672091082804) (lf 6107144219)) (node (lf 3288719399) (lf 136348770959384) (lf 134702925660222) (lf 3288719399)) (node (lf 5839167571) (lf 1117010364392734806) (lf 909811792090808346) (lf 5839167571))) (node (node (lf 581639) (lf 2007269) (lf 810742496027377708) (lf 581639)) (node (lf 6375858207) (lf 3522875) (lf 100064014680118) (lf 6375858207)) (node (lf 169328347742228) (lf 810742500255236140) (lf 666609715228344332) (lf 169328347742228)) (node (lf 12618104422856248573974) (lf 9329164384) (lf 999903583229689918) (lf 12618104422856248573974))) (node (node (lf 774704907278172292) (lf 2039929) (lf 94566456328236) (lf 774704907278172292)) (node (lf 12013854883) (lf 3539291) (lf 8412697198885266473044) (lf 12013854883)) (node (lf 16711622839) (lf 981883680853491723) (lf 101164465569804) (lf 16711622839)) (node (lf 990912328639266970) (lf 954857684640038936) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 46732801155093) (lf 3449251) (lf 98962489573428) (lf 46732801155093)) (node (lf 1507494) (lf 3416479) (lf 1117018059967348836) (lf 1507494)) (node (lf 12819308705) (lf 100064618856502) (lf 738672806958759958) (lf 12819308705)) (node (lf 2883681) (lf 981902372551442456) (lf 2883681) (lf 2883681)))) (node (node (node (lf 1335435) (lf 679987) (lf 1026906483658948636) (lf 1335435)) (node (lf 156132597514252) (lf 3309873) (lf 100062403854390) (lf 156132597514252)) (node (lf 1369121227842879504) (lf 810733703893778460) (lf 134703730999366) (lf 1369121227842879504)) (node (lf 14295916739) (lf 119853210615819) (lf 855774093315014692) (lf 14295916739))) (node (node (lf 106507) (lf 8523817079) (lf 9150395803058917769260) (lf 106507)) (node (lf 14966595743) (lf 3227975) (lf 116556688949324) (lf 14966595743)) (node (lf 11437512784544503578646) (lf 963864887586111532) (lf 666609717644263436) (lf 11437512784544503578646)) (node (lf 1761493) (lf 125352782102539) (lf 1761493) (lf 1761493))) (node (node (lf 1302663) (lf 16712130745) (lf 8412697176895033917484) (lf 1302663)) (node (lf 8338730055520019054755) (lf 3514795) (lf 116556689096788) (lf 8338730055520019054755)) (node (lf 4228210715) (lf 1116991671687872523) (lf 6124994653782087483412) (lf 4228210715)) (node (lf 14832803997) (lf 1026919677798285336) (lf 14832803997) (lf 14832803997))) (node (node (lf 954862087049461892) (lf 3178761) (lf 98964502839348) (lf 954862087049461892)) (node (lf 94569476931722) (lf 3441023) (lf 16442523656) (lf 94569476931722)) (node (lf 12752191648) (lf 963886874261880843) (lf 8191120063133374562326) (lf 12752191648)) (node (lf 55531981545509) (lf 125351037239320) (lf 55531981545509) (lf 55531981545509))))) (node (node (node (node (lf 548869) (lf 56631493189671) (lf 774704902915325980) (lf 548869)) (node (lf 819742003734659206) (lf 3244303) (lf 8412697181293080428596) (lf 819742003734659206)) (node (lf 26941055082509) (lf 100064618266648) (lf 134701583302698) (lf 26941055082509)) (node (lf 12027664488512300269574) (lf 1117009263874179083) (lf 82470351978518) (lf 12027664488512300269574))) (node (node (lf 2483101701) (lf 2023635) (lf 9150539909450900865052) (lf 2483101701)) (node (lf 103914654638221) (lf 3522869) (lf 963870384271835190) (lf 103914654638221)) (node (lf 450611) (lf 85771235885084) (lf 720657313635139596) (lf 450611)) (node (lf 186922681647124) (lf 119855828156506) (lf 855777391849898026) (lf 186922681647124))) (node (node (lf 1269899) (lf 8523800663) (lf 954857684640301100) (lf 1269899)) (node (lf 10805821596) (lf 3490133) (lf 1117018059967332428) (lf 10805821596)) (node (lf 9076653869361651925142) (lf 819754097288069172) (lf 693631311650439180) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 136348771008632) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 10134659219) (lf 16376365244) (lf 1026915281496997932) (lf 10134659219)) (node (lf 15369412773) (lf 3408249) (lf 1026938371241181270) (lf 15369412773)) (node (lf 1548461) (lf 963870384875814966) (lf 765699907515662356) (lf 1548461)) (node (lf 69825364451415) (lf 125351037075480) (lf 69825364451415) (lf 69825364451415)))) (node (node (node (lf 1106053) (lf 1663147) (lf 810733699934355484) (lf 1106053)) (node (lf 13745439023113) (lf 3375389) (lf 9150611980239078457396) (lf 13745439023113)) (node (lf 846771849111306380) (lf 119852807421963) (lf 16442245168) (lf 846771849111306380)) (node (lf 6375989323) (lf 981902372551442443) (lf 6272631660065350516762) (lf 6375989323))) (node (node (lf 90169886736517) (lf 1728691) (lf 1116978477548699676) (lf 90169886736517)) (node (lf 8117414157133615939724) (lf 3391803) (lf 1116992771199860790) (lf 8117414157133615939724)) (node (lf 169328347856932) (lf 1116978478823964700) (lf 666609713886167052) (lf 169328347856932)) (node (lf 52232641470487) (lf 136348502524000) (lf 12348604464) (lf 52232641470487))) (node (node (lf 85771370446980) (lf 16712130775) (lf 1026915279751970860) (lf 85771370446980)) (node (lf 12013838499) (lf 3490135) (lf 8043744303011894837332) (lf 12013838499)) (node (lf 12416639157) (lf 954862082686615563) (lf 6272640659568023879692) (lf 12416639157)) (node (lf 999920078253867210) (lf 1116978477548142616) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1220629) (lf 3187075) (lf 819754096684089396) (lf 1220629)) (node (lf 100066766635142) (lf 3539321) (lf 1117018059967332448) (lf 100066766635142)) (node (lf 8523341879) (lf 1026920779927552054) (lf 765693303735009300) (lf 8523341879)) (node (lf 14967029918) (lf 981901273039798296) (lf 14967029918) (lf 14967029918)))) (node (node (node (lf 1597573) (lf 630829) (lf 810733703289798684) (lf 1597573)) (node (lf 1286173) (lf 3309863) (lf 954863182198439990) (lf 1286173)) (node (lf 4228259887) (lf 9060728856) (lf 1103503967247908926) (lf 4228259887)) (node (lf 6107603027) (lf 1117010364661170262) (lf 111061412429894) (lf 6107603027))) (node (node (lf 1237127) (lf 2007253) (lf 7822230229749414133804) (lf 1237127)) (node (lf 10805829787) (lf 3350935) (lf 1116992771602710582) (lf 10805829787)) (node (lf 103916265447603) (lf 819749699509993516) (lf 666609715362562060) (lf 103916265447603)) (node (lf 14430134423) (lf 1117018059967332363) (lf 111063023042630) (lf 14430134423))) (node (node (lf 647199) (lf 206716307161192) (lf 954857685445673004) (lf 647199)) (node (lf 15235080355) (lf 3408225) (lf 1026937269984690260) (lf 15235080355)) (node (lf 1515701) (lf 98965106982964) (lf 101164465848332) (lf 1515701)) (node (lf 999919527894007962) (lf 1026915279751708696) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 46732801187861) (lf 3514795) (lf 1026919677798481972) (lf 46732801187861)) (node (lf 1507492) (lf 3359103) (lf 125352782119012) (lf 1507492)) (node (lf 12752224440) (lf 125353654517836) (lf 828753600967917590) (lf 12752224440)) (node (lf 1876195) (lf 117654187327512) (lf 1876195) (lf 1876195)))) (node (node (node (lf 1335443) (lf 1666396739890462770) (lf 85768752693276) (lf 1335443)) (node (lf 1279038238836817932) (lf 3375413) (lf 1116992771199696950) (lf 1279038238836817932)) (node (lf 167129056133136) (lf 810733698323546123) (lf 666609712007053320) (lf 167129056133136)) (node (lf 14295916691) (lf 119856096346202) (lf 101166076182564) (lf 14295916691))) (node (node (lf 221195) (lf 8121147495) (lf 819749695282135084) (lf 221195)) (node (lf 10671579287) (lf 3293511) (lf 1026940568519524428) (lf 10671579287)) (node (lf 11437512780695877238806) (lf 1026915282369413164) (lf 6272568601973985820684) (lf 11437512780695877238806)) (node (lf 16711868629) (lf 125353654730852) (lf 16711868629) (lf 16711868629))) (node (node (lf 10604331142) (lf 136905708437688) (lf 9150566939844758159404) (lf 10604331142)) (node (lf 1351717) (lf 3391859) (lf 1117009264277127252) (lf 1351717)) (node (lf 172627486720042) (lf 1116991672963498036) (lf 675621312663830548) (lf 172627486720042)) (node (lf 1826911) (lf 1116991671687872536) (lf 1826911) (lf 1826911))) (node (node (lf 954862087519248516) (lf 3227913) (lf 8412670159695316156468) (lf 954862087519248516)) (node (lf 1417261) (lf 3506559) (lf 134699570036748) (lf 1417261)) (node (lf 12617973920) (lf 981901276059746388) (lf 82468070096918) (lf 12617973920)) (node (lf 16376439010) (lf 1117018059967332376) (lf 16376439010) (lf 16376439010))))) (node (node (node (node (lf 286731) (lf 66527500755045) (lf 7822194192156302082076) (lf 286731)) (node (lf 963857191810515078) (lf 3293455) (lf 9150566944242804670516) (lf 963857191810515078)) (node (lf 3020201997) (lf 116557292929048) (lf 134701583482922) (lf 3020201997)) (node (lf 12027736546106338197510) (lf 1117009265149542484) (lf 8191264178321450680342) (lf 12027736546106338197510))) (node (node (lf 4630585349) (lf 2023603) (lf 8412697168098940895260) (lf 4630585349)) (node (lf 121506840682637) (lf 3424567) (lf 981884780768084022) (lf 121506840682637)) (node (lf 12282405043) (lf 1026906486276390940) (lf 6051198665889813790732) (lf 12282405043)) (node (lf 186922681532436) (lf 119856096591962) (lf 101166478835754) (lf 186922681532436))) (node (node (lf 1400971) (lf 8523800631) (lf 963864884029259820) (lf 1400971)) (node (lf 2886000675) (lf 3539285) (lf 125352782102604) (lf 2886000675)) (node (lf 9076626847213796245654) (lf 819754091852234763) (lf 765699906978791436) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 774704900767711256) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 10403111059) (lf 210015244697694) (lf 1116987273641771052) (lf 10403111059)) (node (lf 8412526040113556504708) (lf 3424633) (lf 1026940568519573594) (lf 8412526040113556504708)) (node (lf 1548445) (lf 981884783653765174) (lf 855771900063236116) (lf 1548445)) (node (lf 14967062742) (lf 6845726744) (lf 14967062742) (lf 14967062742)))) (node (node (node (lf 1138821) (lf 15168258218) (lf 810733701276532764) (lf 1138821)) (node (lf 153933305790484) (lf 3391773) (lf 1026919679543509044) (lf 153933305790484)) (node (lf 103365704188044) (lf 9060483096) (lf 134705073340464) (lf 103365704188044)) (node (lf 6375989319) (lf 117656804655190) (lf 738675004505620506) (lf 6375989319))) (node (node (lf 73735) (lf 1108019663920054450) (lf 9150611967044938924060) (lf 73735)) (node (lf 8117414155484147122316) (lf 3440955) (lf 9150611981338590085174) (lf 8117414155484147122316)) (node (lf 169328347856916) (lf 85770967695388) (lf 828743704692031500) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 136347495694347) (lf 12348882992) (lf 12618104422856248672278))) (node (node (lf 94567463469188) (lf 16712130743) (lf 94564845715500) (lf 94567463469188)) (node (lf 15235063971) (lf 3391835) (lf 963886874932985940) (lf 15235063971)) (node (lf 136901614297269) (lf 963869285364187188) (lf 7010528436916257636364) (lf 136901614297269)) (node (lf 999920078253867162) (lf 810742494416699416) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 29139004497941) (lf 3252619) (lf 954862082686812212) (lf 29139004497941)) (node (lf 12416508069) (lf 3187075) (lf 125352782102624) (lf 12416508069)) (node (lf 12819292319) (lf 1116992772206690358) (lf 101165002719252) (lf 12819292319)) (node (lf 23623114846) (lf 1026937269984591896) (lf 23623114846) (lf 23623114846)))) (node (node (node (lf 1204359) (lf 974931) (lf 981870486714155036) (lf 1204359)) (node (lf 15944730714125) (lf 3195179) (lf 981884780365316150) (lf 15944730714125)) (node (lf 3154468903) (lf 9329164312) (lf 16442245188) (lf 3154468903)) (node (lf 6107619411) (lf 117656804900950) (lf 6272640672762163413028) (lf 6107619411))) (node (node (lf 1368199) (lf 2007221) (lf 8043591158634331406380) (lf 1368199)) (node (lf 10805829783) (lf 3547567) (lf 116554675683404) (lf 10805829783)) (node (lf 9002857885867424759956) (lf 94567328743468) (lf 7453151215494289850380) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1117018061242564708) (lf 909831583300108350) (lf 16577650839))) (node (node (lf 81605370723245044590002182) (lf 206716307161192) (lf 8412670155297269645356) (lf 81605370723245044590002182)) (node (lf 12013887651) (lf 3440993) (lf 9150611997831264501844) (lf 12013887651)) (node (lf 16711622837) (lf 1026919677798285323) (lf 909804095509413900) (lf 16711622837)) (node (lf 14832853205) (lf 1116987273641295896) (lf 14832853205) (lf 14832853205))) (node (node (lf 810733704834072708) (lf 3547567) (lf 98962892226612) (lf 810733704834072708)) (node (lf 1400875) (lf 3383707) (lf 1117018060370149476) (lf 1400875)) (node (lf 104466222612640) (lf 136347495530507) (lf 765694403246637078) (lf 104466222612640)) (node (lf 15369789635) (lf 119853210615832) (lf 15369789635) (lf 15369789635)))) (node (node (node (lf 1597587) (lf 2023669) (lf 1116978477548535836) (lf 1597587)) (node (lf 156132597465100) (lf 3391797) (lf 100064014467126) (lf 156132597465100)) (node (lf 1466419) (lf 954848891969896476) (lf 122058139484168) (lf 1466419)) (node (lf 14698602707) (lf 1117012563415990362) (lf 909817289648947236) (lf 14698602707))) (node (node (lf 352267) (lf 8121147479) (lf 8043600165833586163756) (lf 352267)) (node (lf 12819095703) (lf 3342663) (lf 1117012562409111628) (lf 12819095703)) (node (lf 105015777091735) (lf 1116987273641295883) (lf 675616914617319436) (lf 105015777091735)) (node (lf 2040023) (lf 136348502524006) (lf 2040023) (lf 2040023))) (node (node (lf 1140957193) (lf 2007261) (lf 981879285223211052) (lf 1140957193)) (node (lf 55528894341157) (lf 3424627) (lf 8412697199984778100822) (lf 55528894341157)) (node (lf 172627486720026) (lf 98965107228724) (lf 675621314945531924) (lf 172627486720026)) (node (lf 53332690034775) (lf 116553870311448) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1237015) (lf 3293449) (lf 9150539922645040398388) (lf 1237015)) (node (lf 26941055131685) (lf 85770966892568) (lf 134699570216972) (lf 26941055131685)) (node (lf 4765294659) (lf 981901273039798283) (lf 999900282413105174) (lf 4765294659)) (node (lf 134155788370084) (lf 125352782102552) (lf 134155788370084) (lf 134155788370084))))) (node (node (node (node (lf 548875) (lf 1859787) (lf 774704904257503260) (lf 548875)) (node (lf 963870385950048390) (lf 3408153) (lf 1026919677798645812) (lf 963870385950048390)) (node (lf 103365704237220) (lf 117656804573208) (lf 134702925594672) (lf 103365704237220)) (node (lf 119860392116362) (lf 116557293273172) (lf 765699907918315546) (lf 119860392116362))) (node (node (lf 11074117765) (lf 1859795) (lf 1026906483659112476) (lf 11074117765)) (node (lf 6936696433977169445004) (lf 3522871) (lf 8412697182392592056374) (lf 6936696433977169445004)) (node (lf 819754100241744018) (lf 1116978478555529244) (lf 6124985642184786214924) (lf 819754100241744018)) (node (lf 1098999269653364884) (lf 125353386082400) (lf 101166479114282) (lf 1098999269653364884))) (node (node (lf 1663115) (lf 7986798647) (lf 981879282807177260) (lf 1663115)) (node (lf 11208532131) (lf 3359063) (lf 136347495743564) (lf 11208532131)) (node (lf 9076653869361651826838) (lf 98961147199499) (lf 855771899526365196) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 85767007469592) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 12013723795) (lf 210015244697662) (lf 819754093328646196) (lf 12013723795)) (node (lf 10847144907794593103878) (lf 3449251) (lf 9150612001129799385178) (lf 10847144907794593103878)) (node (lf 12684992669) (lf 100064618610742) (lf 6272631656766815633428) (lf 12684992669)) (node (lf 122610177982622) (lf 136347495530520) (lf 122610177982622) (lf 122610177982622)))) (node (node (node (lf 1204357) (lf 827469) (lf 8412526031313100505116) (lf 1204357)) (node (lf 1269787) (lf 3490077) (lf 98964503052340) (lf 1269787)) (node (lf 3288719403) (lf 136348502523928) (lf 134702925643838) (lf 3288719403)) (node (lf 1728595) (lf 117654187327499) (lf 999900282681540634) (lf 1728595))) (node (node (lf 319495) (lf 2040053) (lf 1026906485403975708) (lf 319495)) (node (lf 1302559) (lf 3506491) (lf 1026920779055136822) (lf 1302559)) (node (lf 1387137825643986964) (lf 85771236130844) (lf 7010429357724455305228) (lf 1387137825643986964)) (node (lf 12618104419007622332438) (lf 9060728928) (lf 111055641034800) (lf 12618104419007622332438))) (node (node (lf 94568470126730) (lf 16577650871) (lf 1116987273641558060) (lf 94568470126730)) (node (lf 11476983971) (lf 3440987) (lf 981901273442500692) (lf 11476983971)) (node (lf 1515703) (lf 963869282075574283) (lf 855760899175481356) (lf 1515703)) (node (lf 999920078253801626) (lf 94563100622872) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 46731190542357) (lf 3318163) (lf 981883680853688372) (lf 46731190542357)) (node (lf 1360036) (lf 3219847) (lf 136347898544224) (lf 1360036)) (node (lf 12819284126) (lf 1116992772475125814) (lf 6272631657866327261206) (lf 12819284126)) (node (lf 23623114846) (lf 1117009263874179096) (lf 23623114846) (lf 23623114846)))) (node (node (node (lf 1204363) (lf 974899) (lf 85768350040092) (lf 1204363)) (node (lf 156132597514260) (lf 3211569) (lf 1026920777310109750) (lf 156132597514260)) (node (lf 4228243495) (lf 774704907143184412) (lf 134705073340484) (lf 4228243495)) (node (lf 14698586323) (lf 119855827910746) (lf 7010528450110397169700) (lf 14698586323))) (node (node (lf 1188959098322862084) (lf 2023543) (lf 810742497369554988) (lf 1188959098322862084)) (node (lf 12819112095) (lf 3162439) (lf 1026937269984591948) (lf 12819112095)) (node (lf 34638307581975) (lf 954857688331354156) (lf 8191020978444014092300) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 125353386295396) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1302667) (lf 25233924214) (lf 8043744281021662281772) (lf 1302667)) (node (lf 15235113123) (lf 3490145) (lf 1026937271729553492) (lf 15235113123)) (node (lf 2039993) (lf 1116991672695062580) (lf 720658413683654676) (lf 2039993)) (node (lf 14832853149) (lf 98961147199512) (lf 14832853149) (lf 14832853149))) (node (node (lf 954862087519248530) (lf 3383707) (lf 1116991671688069172) (lf 954862087519248530)) (node (lf 10994466657705893576714) (lf 3408255) (lf 16442982408) (lf 10994466657705893576714)) (node (lf 12752224416) (lf 963886877550231636) (lf 765694404723032086) (lf 12752224416)) (node (lf 6778806341) (lf 1026940568519524376) (lf 6778806341) (lf 6778806341)))) (node (node (node (lf 1597603) (lf 2007251) (lf 85770363306012) (lf 1597603)) (node (lf 88521223397517) (lf 3424565) (lf 8412670160794827784246) (lf 88521223397517)) (node (lf 3691421747) (lf 963856091224653852) (lf 12348882952) (lf 3691421747)) (node (lf 14430134467) (lf 1117012562409111563) (lf 765703199339659302) (lf 14430134467))) (node (node (lf 614411) (lf 8121147447) (lf 8412535047308448284716) (lf 614411)) (node (lf 14966841503) (lf 3375445) (lf 119855223881804) (lf 14966841503)) (node (lf 135802102669463) (lf 1116987274916986924) (lf 720660612170072076) (lf 135802102669463)) (node (lf 2040021) (lf 136348502573176) (lf 2040021) (lf 2040021))) (node (node (lf 3288473613) (lf 2007229) (lf 1026915279752134700) (lf 3288473613)) (node (lf 12148121765) (lf 3252619) (lf 1026938369496318038) (lf 12148121765)) (node (lf 172626681348122) (lf 98964502642699) (lf 6272586620770541846548) (lf 172626681348122)) (node (lf 69825498701915) (lf 119852807847960) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 47832447000599) (lf 3326217) (lf 8043744285419708792884) (lf 47832447000599)) (node (lf 26941055131661) (lf 94567328481304) (lf 134700509560858) (lf 26941055131661)) (node (lf 124258908455107) (lf 116557293027412) (lf 909809593067552790) (lf 124258908455107)) (node (lf 16376438948) (lf 8456552472) (lf 16376438948) (lf 16376438948))))))
set_option maxRecDepth 524288 in
private def p10653 : Prog := (q (q (ReplayFast.packedGroup 6 0x7ac0e9417183b205942af40ab84260922053c0a7015617c411f825705c216ec10883bb0656099a055c047008a0892053c297066902560ab80ab012a161c1998153056e029c0ec8170814f0cc417f8123066e01c405342b782a60cc417f8123047e0adc19b82c580e20a5215bc2330b9205c60a9833105fe048c0b88316852f011c0228296852b0a540964297841e089419d41d1823e01b4096417180da029e14b812c812b020c04a85f102a605940538171056e0104022801903a20b1407582eb020614ec09b854a85d715d409b859e858b010402285a3020615320e8c15302ca029c0b882b7008a006416280eb03a10b1607d8047001a011400c8560856f03ec0238041001a011400c82c502b20c442b082b6812b015c0618094858b03ec023800d008a006416285610a8102560238045064a054c00b800d00ea025402b804106b605640b782ea86b7005c0068075012a0104021853f01fe1622195c36b02d60eea188c10101fa153a17cc2e3053a0aa2162c0410086040407e8542856f152407f8598812b01142b282b7012a158a15bc041008a1512124c047008a084417c41d18b2e15bc09b85948327064c0d140ab86de02ac162832b01220e840e881d5070a17d40918047008601cc096829b054216ec16185d9072606741e181d302d617ca0e8c0ab058a0cac04883a106de011c02182b7039e07441c981db031e065c1c28311049201fc03781ad0b9a068a162c36f024605940208017001a010c0a9831106b60b1405680790abf08cc13142c583b2075c1c283a10547064c038810b8346037609682a30589029e0208017001a010c05340ab8abe0cac0a9835b0bee042c06e833e814f02ac05340dd808e01142a080dd044a0ed22a0c041008a010c2a0858b01fe16322fbc153008e003402280190a8e158611280e48a8f05942a3410b82ca0104022810a8abf17dc0498041002e0034022804302a60c4403a835b00da14842b080ff0abd17de2c3833e8beb054c1ad45f383b6174a2c3c1630a8d159602280430b0d0d961d2816b06c90c9611282110649151e020804502110dce2f8833285f308941b94139847e04e2175c565012a151a138c27105f104e609c827584ae09d417542ad846a0ab22f8c047008a08442f842b7808e010c15b45f1844a0daa041c01700ae020a164c2c905f104160b1817a81af0a74082813081ab035406b822c8bdf090413345ed816e016a17dc2db01dd07be022805a80f707bc16b82fa80ef01ec00780768bd700ec01f81df038e0b3416981ee8bd303840ff45e783be07ba0d0c191058206822eec1d5034d171612781b68b6f07840f742ad82c2098a14fc2ad053e1742179c25705c60a742e842f183e2171412b41c783be071a04dc07301350a2e148828a857704840af402f83260722002c02f0576177417985df000a039a177c18500aa00da176c02500c200da051c0a304c50b9e0ec8262815701e40ec80aa85bf07cc0fd428180660a0216ec17d03050b6605e803300b508960f9820c81a70aa4069815a828f033407240f7821e03da08cc2ef04f903de08c80f6828305041128146850b00bc142426d807e09b2135c03104d500de016803681ef00f407b4185806206120c1c03103050b2617382dc856b0b9c164428d85e20a32158c2b505610a8e15a82a285af0b6416b42c385b20b0a147c2d9051d061e023818680a30104028404d80820132075c03501d503e602280f8819f011406740838066020a044c0330111012e020804a809f010402740878066021a042c033010907fe11881fe83fb08c40fe41a78466069a16dc0350b6d02a601980b50105029e0548261014d0ae60f481eb056f06740e8428384c205ca140c0b500b5039e01780e680ab0adc13c400380aa0a0414182ed05be09e415c8183000600da136c061031209b215ec05505020bb413c803684db00b41364285850a039a10dc2f105b6086a159c2b30579179604883f6838b06540ee81c48bc7077427642ab85e20aaa2f0c23904a90b3617882cc85cb0b9c17242cb85960b6417d42c185e20b022e8c121025904ae2ed812a85eb090c0f0826885530484095429785460ad4175819a852b0a8c15a82eb04ad0a4e01980bd027a020a13dc2df04f50a4617a82a884df04ac2ed825482330a5414b8118818b00bc062426b85220a4c135826f04f20aec2e845df85060152136c05505020a0c135826d04f20ae42e8c5d1006d177616f82b885df0a6408c40c5818a039a14bc2ef052d0a6613782988ba3000c0c245bf85da0a4215bc2ed056d0bce1378292850b0a4c02a826f05090a9e11c85be84eb09d415340d38ba20aa2068c0d101a608b213bc27705e508660ae8219038909ce161812104e60a8409642a5854a0aa22edc2e3053b0bc414e4135846a04d213bc27705c2095a2ecc191034504d6092813484b708bc12d45d7843204b22eac23904ad174e12282688ba30bd414d45cf823e04b216ec2dd04350a261398288854b0bd4170427184e20a9409c45cd857e0b1e17a82c6853f0b9c14f45cb849201fc0d645c982ca098a2e3c1ed0b8b0b9417382d483f708c40fd45c383220682066c0cb019a08b22e0c0b50185033e06780f88b7f09542dec26705c216ee17a82f28b7308f412b419b847e095a0ccc199033600822dbc0cf01d5070e0ee81950385) (q (ReplayFast.packedGroup 6 0x1ac09c814b06ca0e8a035c18f032e052c0d6405980f216e417085bb04a201640f5803300d604940e0831300fe15f40a58197027101ae03c823d04a200d401981b106e207040a2822b023a0c4c17983bb00d60cb40ec81a6824b00d40f0812505e90056045834d026e01ac00a8394826f022c1ca813700f2171c2ea413784a2052c0e081970bb9022e04582fd0721022e0d782fd026e022c03c81cb077d022e09b805903d601e401982fd02820db40ea808b029e15f2045c08b029e14720eac3bf0486174414d85bb04c9072e1ab811f038b01fc0b581ab848609c417a413785fa0c3a092c1370b410056090835a8017002c03c80150249057604881c4824b08dc19f408f823e0eea00ac1cb00f2002c09282370446052c0478121002a0eec14a831f00d601c40eb81a706ed023e04781ab00f2078400581250296072c11b8221044616e4171829d0582048415485d10436036c035815d065a075c0d383870b8607e40fe83b682bb01b400a408f839601e400581250446052c04781e1002a04e62dc82e305820a74113838703aa0e142e8408f824a002c0e5813906c601e411b822304ae0b8c14e82ab002a174403883770296076c01a803303aa0734047812102ba05a41974139872a047c0b58138839701e409281cb0015074e2db835c83970d341ae81b183c2045209bc033026e15f2005c00b035f0bf41ab400b824a002c17e81c0829701e40ee81e103be0e2200ac31303c20c1a005c1bf024a0e4410e82eb029e0db4187807f05fe0c3c02c8033002a002c1938075018601b42ab4141877e07841c841258372093c1258125077a0d5c1c0830f00e20db41df85d102d60a6c2dd85ee824b093c092835d068604ee0b58318824b093c0928361066e0c0a092c23700f2095c171829d024a04ec0a082e30582052c1c3836f0625052e0ef85c6828308dc12b82e3053a0dec18480710ba104ee0b2821d04d5049611285ce80f304ec1c6814106ce093c0928079027606e41c6407986fe0d4c03c83ab066e0c320a0c2eb00f20eac1d4823b02760e3401a81b9061a0dfc07780db02a60d4c038811f03a504960a58124827704ec0a0814f05d50506186807f06cd04ee1d48079035207041d5823d04ae0b8416381410276081410083a7035e06c40fd818f032a076c103839703aa072a0a0c14102460ea413a813b040601e40d481c1061a0eac11e825305d20a24171821b031e06541cb81d5011a0e1603581a684eb00cc2c1414186ce01e41d583af029e00d40198385028104ee019803500f20eac11e813b0ae5098e0ea8262827704ec0a98352827701e41d5813b029e0d9a09dc11f04ea04ea03cc0350066005400583ed07e206fc186837f07e605541a9807900e215621f9c3f1006a00cc1f6857287e305441f8836687db0fb40a8836687db0fb41f8c1bd071a01fc18643ed861a0fb41a9815505d50fb609481bf06a60054005837f00f201c4019855d0ab608041d440dd844e048406e43c980e617421e1c121077701b414a43b183be174a15cc2310b9108a611482210285067e21e8213092905fe0cf817e839f0ae40e7438582d20a9a05dc0bb0109083607c820c863308e41c24115847204520f1c31903c507761d783a303ba0e520f1c4cd03c6133a1c9c39307ea078c1f943a581021712056c017001a01e405642cb84860b2c13243a1841e111a1cdc20f08a10b2e16581ac8727077c0f083f081bb01c406e41a580e2069204ac19101290e162de8256856b0ad40e1433584860cd21b9c19503ba172a0f6c1db03d90dbe038819286d708e411f823b09610d960ca85ca8657178419540ad80860104056435b84720a520e9c1d304ad0b3e06d826e856b0ad4167433183be0cc21a4c1e309bd0cfe2e38256867700a40d343398b8e17820d1c07103450cde038828a834b03740d2433583c20992095c12b03350126024809c80a3009c028404b804e012a199c20503cd0c76039828b82160c72095c11f0255026e04d828b007904360b1810c86230c4412b433183c21372197c14f02810cae0f3848e825f047c09743258ba2176c2f0431d84ae0c5e171829d05820c5a18cc1df03c2132a188c31105c50c5618a819a81c303840fe43178bae068a177c239047e11aa14bc0b5010909de1098296807b00ec01e82ba81cf0bbc07340eb818e03aa10fc21f043a06da08ac27704c9031608a80c4862b0b8c14e85ce86230a7409843058b4a03fc2d5430184720992177c00900020bba17fc16505cd0546126815104b50bf60ab82eb806a03c215fc07b04d1092614e812c844b0894124426b83ae098a092c035006604940a2422780e21762073c26b01cd0366113822b01b10ade15b82bf079201c421042bf80da01cc1f642b787b2103c037847a84930bf4182807306010896112831900e20c72112c06f00da0d220f3c23b04a5042e10a82170215074e2ed812e82df02dc0f740a78b4e154c07f85ac812b0afc16381ac808b029c04a833f008e01141128211076902560de809501560ce204ac1d3012a076c12480470086075c0e7409586e606a404a808300ae05bc0f580450086163c2d8816b02b20c5403f857883a706a41b9809500ae010c0e981e702de09242c785b102d60d94048832e849309241cd81e1074909260ee81e30761074e0d4809504b6015c02380430446) (ReplayFast.packedGroup 6 0x10e0218205041e012400e83e50836023c24c4049804611d2021c043009201bc107841f02c60fa4047849d020e053c019406f809207fc06c40498bc20b842dd8043005608441078049015e05140118033029e01bc0a4816d082901be11c80a507860f82024c1ff04720772021c02b0046072c01185e105c2083c0ea85bb08e202bc0e6402b809200ac0a7801d004607fc0f58042809300ac0a7801d03fe0124011807703ad0126011802b003a0cac171828d041e0f5c236840b03aa01bc024810c8057008c0ff802b0216068c07182b7062a0a2c24f410b8056008c0ff814b056e0c54085849e829707fc021814501ea083c0a585e105c60a7415581608057008c0ff81a305de095c17482d7005607c424341eb806605120eec20f03620f0c20141d7856e15b2021c043021602820eac211041e10c20d1c16305f6041a0a3c023028d05860ea83370346124a015c1b1041e05841088431011e100a005c1a70056002a094c5e105d20b5c09480af03ae109c2f3842483af178417182ab053a174415d806d0bc900ce0828033032d07561e383c907b904a609482b7064907360a4846e8147028c10883a0838b059413541b783ae0ae2085c10b062e094a0d1c0bb097105b624a846f011e0f7a0b0c20f042210ea0a9c213092d04be080856681b3071406c40a3814612ea06fc20f07d102ce10783fa814302cc1078211088501162f184e8804705840a9812f01be02840118044814305840a9817b034605cc0b680a10185068e09780df02c2054c022c04500b505d610984c6825f054c07940a181420ab202dc17b00b605ca018c1050b0e04ba001c0310005023e11f808e82bf0a940af40898112050405a817483330cc40cc419d81820082075c0f301d603c2025c04b020d061e11f811f0589012e0258108825f016c0cb40d988c6084c26240b388aa084c25b400b81b2002a00ec01d00ae05ba00ec12f029e05cc0cb828302f2059406180b3017202d4197822900b203a40e6820d074a06740d3801d030d067612881c08333075427241938472077c19f416f82da00820aac11f059d03160b583b103be0244062412f82c2055203cc0b50111002e005819880b7002c2f640198016006201ac00b03dd00ce005816e8043002c02d40158042002e17e803501e2053c0d1836d006a03bc06d830f03d60d5c01981dd070201c409782a105860b5c0c9839d00f2002c00a819d036d068e0f5807903ba053c0f882d305aa0b041728257042a08fc1a1830303460d820f5c03502a603c20f4c07105e507760dc801483b3097c0bd4117847a045a0ccc199034d06260c4857f031616020c4c18d0312161208cc06102320bb20eac34909d904060808004815702ac261821308c102ae10880aa81c7084410780e282cf059c20e820f0bd210b20e9c20f097906de0f681b6830b01c40c241cf842e09220d5c2d703e10616139819280e701cc0c2806f00da11f2039c3ef079601cc1ed414b883e0c7425c414389ae0c742174117847e08e425140ed80fe03b2088c1df057d03b60b581230355039e0338126818b0bdc15582cd043102be0b1814a8147084c107845880eb12f4109845a803b0074009807480b3088c115814280a705940bb402382c2028a002c533000a014c02c40058a3614ac0ea80050a4e044401140598a56001429381110a3614e4100826d0a6a082c29480c50b7e09e417685308047073c0734005806a14e4002805700b5001628d8539000a0184295400580b2008c29380af0a660804002811703a614ba02cc05903b214da02cc0b90a45008e0578523016602e405b851b0a4214dc297803b0a5a03b4295852500c2044c011805883b3063429940598a66063402c41d580c2146a0e9c0b70a45073e10085388397083c23c41b183620f4c10983e2838b08441cd41b18422083c1e740438086084415b41af833612ba055c20f089d010e02180ab080a01c420040ab80da01bc219404387a20f1403983cc803307a4021805a801b003400c854701c9015e2c380ab04ee038a021c057008e010c0e74101820203fc2b441ad860a15420cbc16302e5063e2c38044830b108c038841082b7083c263415582a605ca0a6c23302ce0b9a069c12101a5052e11982628293077c18040d5804e013205dc16b0246056a00dc01b00e9002606a80f8800f019405d4005800a06140038009050905160b1810680c7018c0434141817a022209cc071049104de0308119006d038e0718431026e113c09c84450282112c0ff80db05f216e20a0c137089e08142264139826e113c071843103720f3c19b8442826f055c071843108a2096c126824b0876111408f83cf038a1122071c0e3089e055422881370876096c1258445037e11241e7844303c201fc0c882ca826f038c227824d026d038e071844c826f053412d40e3840a112c07181fe826b0b24134412582d612a208ec16d02f1029608e80a5084d04761078416814b0294171829d03fe036c071811c814b02942038213082d0476154840c814b058c2f48427014a10ac1998428814b0c8c03c815702e617b40bd40a3829204d2045c16302ed01ae05280a280b300b415e401580f2022c00a85b905d20b5c0e9808b002a002c02c806b00f206c40a7837080d701ac045807903620052035c08b002a0c4c2dc82e1058e08f4128807f0382))) (q (q (ReplayFast.packedGroup 6 0x6fc1fb84d100460374241401b8036005c01182df003e120c012814d003a0a2c268402585be028a00fc01b00330064037401d8046120c00b814d07ee01c4268401b897a006c0834017802e00660118000802f006400b801d0092001c25384250472047c1dd83f6803b006406584e70196074a00cc0190196006e2f480748033005c01580db0bd204ac0cf40178046032c24280490906008c2f48435042611ba00ac46901da006a007c157011215f2002c0230919000e001825d04be007400c80b902ed000e00a801f045e08cc001850d0a2e0184176827d0532001410f81c0800b143401385130226046a001c22f046607040d4821f00fa009c00185090a16141c012817d031a060c159827f006e005c28085c1006a027c281815909fd000e002818d0006143c16e805505d9000e0c680610162044c001400580c200b428a851105da02c4089827b023200140074027827a020c16c4015804e076412f8173017a09741198235018602b400a4027843e08bc11981c0803f08bc11981c1043e13e402b828109ed005e030805d09f5005612f805a8027008c02c4011834a00a2006c1850191000e0068002801f00342ef400b81a60392004c16b024609140c881e102020bd2003c00708ba084c25f4007800e17a42744007841e12fa002c02f031a062c0038009029e06340c580070012082c1038015001e0a4c04380a90366004c116817704c204cc0438015052602a400981b3008e03ec0298127011e013c00880d103fe0014005815701c5004e12f8176801f03ec007806700d20134009822c802b088c12c813f036a018c00a8261019900560d381c0802713f428280ff0a15002610585ab01f616940d680fd01aa166a003c5b3000e005c033806900ca1644004813f036a01e42c940098a3208b410485a905b205642da40078b5e001c00985af0a3203ec0d981b5001216a407f80fd0aaa16740208027002900260da81b30a320022009c2970b25001e00f80fb000e06cc0da80390026146407d80fd0b3a04140a34007803e0a4c2da80070b22056401cc0f90b5100d605a8034805f076c0c4818d0af600bc1058576805f03ec07f80fd0a7a03542b8402987ce02cc0f983e7042603841ea4001829e0002006c029001a00bc074803905be0ee201cc211029e00c41a0402f8052003403782df03360da2014c2e30052008c155802f0556083c01e8346805f00f41aa4029804608c417182ab007a0394166828d007600fc01c835f038e0d440e280990635007605f8018801b00a4006801d073e17ac1e0401d8046010c017805f003a06fc0de805080bf06fc1a5402f805e006c01f81bd02a20d3c06f8344805f00fc01d801d005d010e1a8830b00860e2c0dd837d00e20a7c01e404386160d4401d80dd06fa00f4157828f008605c41904051807600fc01781c306f100a600683ad073206f41c78195007600fc01181c901ce007616882b100790036065800d0766083c1ba400d801a06dc194400d801a008c1ac400d801a0cf41098374801b00340578382801b00ec01c809a8003003408580eb05be00040188051003a015c02c80810041007607880f3018e033c01480a7011615b2000c031003a16b4028802b0aa6021402f80a70b4e043c07b8001026e147a040c081023900360b2817b01820b7c010800d01e5042e0a880ea820f083c273410583ea05fa081c0c100a5022e0458438816f10fc0378440810302dc0404101826a0bdc0fb81a081d300742f040e581ce122407285e9090e01bc0a7803081cf024407240cb82a2032a072c43705be084424340e380e6012415b40df856a0dca06bc58700b1006e00d82df07b1033603c814102ed025604a82268193033426980c90bd2114a066c20f0969032e0ab80ea8193084c25a40978476025a052c0a50bd2056c27840a582ea119204ec14f0209025e12382410965006e10783d6800b001409740118022006a048c1570061023e06580e6808b01140cc84e2810b032407c407b83c201ec19a40458332011202cc2df02de053c07881510382053c0cb814f010a01640748283011e03ca042c14f02f202d4042800f01d203cc0cb80e480a30144079408f86760392002c0050202040c2b5408b881201b41ea4081810202e402c85c480ef13240c084da805300a40724015819a0052037c02300ee081402b8049011e0534010836b0182022c0b4831900de0ffc0f484d8811f038c03bc07704660bfc0244077809201dc0b482a70396037c1078337097101de0b2818f033a05da024c0230092083c03b8049011e08fc0aa802a811f0124107802b01b6126411d812104dd01de015820501b604ac24c4049841e01dc102804880ef083c233823f04aa0ba416b81f108e1010e0368096806701dc243402b804607fc021802b003a00cc246842f095e08fc08f83bb07f901de1fc842703a212a2019c239005600740ff804300460bc4047402b83fe010c0158033085e07fc011848d01b2058c08380af09e603d4274812103ce02440af40338056010c0ff8033098201dc0ff80af0976077c19c4077806607fc021844b0832008c23985e105c606c4146806d01ae0272019c0770bc20b842dd814501ea00ac05781ff0086008c019814f011e05240948482811f0fe42138487011e12a203bc1ff0086178410982e90356117a037c023091d) (ReplayFast.packedGroup 4 0xa2017c001014900b60008076805700040554027800201ca012c0010935007e00084768033000420e4015800212aa007c0010991002600084ee800b000426d400389220006011800105be094400c8003000a054c05b4005800604ec06c40038006053400180050056036c00c85e9004606e408b825705c602bc14e82cd000e011401982a9022a0092002c0030372008c06b4003800617a40134003802a006401380050006001c018814f00120b842dd800f0472064c0928266802b00640028023003e0adc2ea82e30056036c00a402785be0284013800500e206c2013c28b000b00142ea802305d20b5c0f880e4800b006416f8004804b104c0ae8480803f050c2464013803e04842758029002610b4036812d03560a82009c01f005213ac09084f5076a000c00382a309aa06e427080ed002612b200ec09302ce007200fc0230915000e00181c4803b000c135401b800601aa00bc121092100560e78310801f12bc1fe818709ad00262ea81ae800f006c0de82df0046001c00d801f001211fc00a80e68013007c0038009094a01ec2504009803606fc00f801d000e0024108809108ad002608f80090726078c03f807102720a1c0464009848a079400480c907ea01fc04a40098012006c00b816507d601fc007401f82a2006a00ec01b09ba)) (q (ReplayFast.packedGroup 3 0xb7c01540018046000c0cb8001001a053c17d4003801a161c0b782db01de000600680db01ea17a40008031029e004c00380af004e000c002820f003d0016098829b041e0a4405d80248007000c00b802d00220012003c00d01ea036c2f48031029e00240098001000e083c0074009802a00240b5800a802700bc018814f012e00a42c3800d0042036c07a814d003a040c00381690032002a006c02f02c6042400980230096053400e801b0206001c04e8169012e00a400680198222000c0c28004801b003407240138b0e0082007c019001e031401240018002004a00ec0010039005e00080168023000400840298002) (ReplayFast.packedGroup 0 0xcb0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10653 : (runProg 5 (evenMask 217) (s10653,get4 s10653 0) p10653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h46 h54 h64 h76 h84 h93 h96 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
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
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120) u128 128)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u100 Z2068 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have good : Claims4 f s10653 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2623,Z4921,(R u1 Z6 1)⟩,⟨Z538,Z3382,(R Z5389 u127 127),Z538⟩,⟨Z1082,(R Z3986 u76 76),(R (R Z6306 u16 16) u88 88),Z1082⟩,⟨Z1729,Z4582,(R Z7275 u99 99),Z1729⟩⟩,⟨⟨(R u65 Z34 65),(R u121 Z2955 121),Z5015,(R u65 Z34 65)⟩,⟨Z691,Z3569,Z5473,Z691⟩,⟨(R u57 (R u29 Z1242 29) 57),Z4091,Z6885,(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z4644,(R Z7594 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z3029 57),Z5220,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z787 96),Z3708,(R (R Z5732 u102 102) u112 112),(R u96 Z787 96)⟩,⟨Z1388,(R Z4251 u127 127),Z6918,Z1388⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z4731 u127 127),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z3209 126),Z5301,(R u7 Z340 7)⟩,⟨(R u84 Z903 84),Z3858,Z5805,(R u84 Z903 84)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z4330,(R Z7057 u88 88),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2407,(R (R (R Z4852 u76 76) u102 102) u112 112),Z2407,Z2407⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u119 (R u117 Z2758 117) 119),Z4935,(R u1 Z17 1)⟩,⟨(R Z544 u76 76),Z3437,(R Z5401 u112 112),(R Z544 u76 76)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4018 u76 76),(R (R Z6502 u88 88) u98 98),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u7 Z1990 7),Z4590,(R (R Z7296 u16 16) u88 88),(R u7 Z1990 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z2962 121),(R (R Z5037 u112 112) u115 115),(R u65 Z69 65)⟩,⟨Z700,Z3589,(R Z5488 u112 112),Z700⟩,⟨Z1288,Z4115,Z6889,Z1288⟩,⟨Z2189,(R (R Z4654 u112 112) u115 115),(R Z7667 u99 99),Z2189⟩⟩,⟨⟨Z247,(R u57 Z3034 57),(R (R Z5261 u102 102) u112 112),Z247⟩,⟨(R u65 Z843 65),Z3719,(R (R Z5752 u102 102) u127 127),(R u65 Z843 65)⟩,⟨(R u96 Z1421 96),Z4274,Z6950,(R u96 Z1421 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z4745 u76 76),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3234 u61 61) u64 64),Z5319,(R u65 Z428 65)⟩,⟨(R u84 Z945 84),Z3863,(R Z5827 u127 127),(R u84 Z945 84)⟩,⟨Z1553,Z4347,(R Z7084 u88 88),Z1553⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z4858 u76 76) u102 102) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u62 (R u54 Z2790 54) 62),Z4950,(R u65 Z22 65)⟩,⟨(R u29 Z609 29),Z3498,(R Z5417 u127 127),(R u29 Z609 29)⟩,⟨(R u7 Z1135 7),(R Z4044 u76 76),(R Z6574 u99 99),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z4614,(R Z7377 u99 99),(R u57 Z2086 57)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 (R u121 Z2996 121) 126),(R Z5197 u102 102),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z725 7),Z3596,(R (R Z5502 u115 115) u127 127),(R u7 Z725 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4192,(R Z6893 u98 98),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),(R (R Z4672 u112 112) u127 127),(R Z7738 u28 28),(R Z2214 u44 44)⟩⟩,⟨⟨(R Z298 u102 102),Z3071,(R (R Z5267 u102 102) u127 127),(R Z298 u102 102)⟩,⟨(R u65 Z851 65),Z3741,Z5762,(R u65 Z851 65)⟩,⟨(R u96 Z1427 96),Z4283,(R (R Z6994 u28 28) u99 99),(R u96 Z1427 96)⟩,⟨(R Z2346 u125 125),(R Z4774 u76 76),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z456,Z3333,(R (R Z5366 u102 102) u112 112),Z456⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),Z3875,(R Z5855 u115 115),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,⟨(R u96 Z1638 96),(R Z4366 u127 127),(R Z7208 u99 99),(R u96 Z1638 96)⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R Z4868 u76 76),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z2947 57),(R Z5006 u102 102),(R u65 Z29 65)⟩,⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z3550,(R (R Z5459 u102 102) u115 115),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4058,(R Z6630 u99 99),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z4623 u112 112),(R Z7513 u88 88),(R u121 Z2117 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z3019 57),Z5206,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z740 71),Z3645,(R (R Z5716 u102 102) u127 127),(R u71 Z740 71)⟩,⟨(R Z1364 u28 28),Z4220,(R Z6899 u116 116),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z4691 u127 127),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩⟩,⟨⟨(R u71 Z327 71),(R u108 Z3107 108),Z5286,(R u71 Z327 71)⟩,⟨Z859,Z3763,(R (R Z5782 u115 115) u127 127),Z859⟩,⟨(R u29 Z1461 29),Z4307,Z7040,(R u29 Z1461 29)⟩,⟨(R u126 Z2393 126),(R Z4793 u76 76),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z490 u76 76),Z3351,(R (R Z5372 u102 102) u127 127),(R Z490 u76 76)⟩,⟨(R (R Z1070 u87 87) u93 93),Z3883,(R (R Z6022 u68 68) u116 116),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z4555,Z7235,(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2570,(R (R Z4883 u76 76) u112 112),Z2570,Z2570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2629,(R Z4926 u102 102),(R u1 Z7 1)⟩,⟨(R Z540 u76 76),Z3385,Z5391,(R Z540 u76 76)⟩,⟨Z1088,(R Z3990 u76 76),(R Z6450 u88 88),Z1088⟩,⟨(R Z1787 u36 36),Z4583,(R (R Z7276 u99 99) u116 116),(R Z1787 u36 36)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z2956 121),Z5019,(R u1 Z38 1)⟩,⟨Z692,Z3570,(R Z5480 u127 127),Z692⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z4096 u112 112),(R Z6886 u16 16),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4646 u127 127),(R Z7634 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z3030 57),(R Z5258 u102 102),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z806 u72 72) u76 76) u112 112),Z3713,(R Z5741 u102 102),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,⟨Z1390,Z4254,(R Z6921 u88 88),Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z4732 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5302 u127 127),(R u65 Z415 65)⟩,⟨(R u84 Z905 84),Z3859,(R Z5806 u127 127),(R u84 Z905 84)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z4334,(R Z7070 u16 16),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2413,(R (R Z4853 u76 76) u102 102),Z2413,Z2413⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u119 (R u117 Z2761 117) 119),(R Z4941 u102 102),(R u65 Z19 65)⟩,⟨Z548,Z3451,Z5406,Z548⟩,⟨(R Z1127 u118 118),(R Z4019 u76 76),(R (R Z6506 u88 88) u99 99),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),Z4591,Z7308,(R u7 Z1992 7)⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),(R u121 Z2963 121),(R Z5040 u112 112),(R (R Z87 u68 68) u98 98)⟩,⟨Z702,Z3591,(R Z5492 u112 112),Z702⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4116,(R Z6890 u88 88),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z4666 u112 112),(R (R (R Z7690 u28 28) u88 88) u99 99),Z2202⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u121 Z3047 121),(R Z5262 u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u65 Z845 65),Z3722,Z5753,(R u65 Z845 65)⟩,⟨(R u84 Z1422 84),Z4275,Z6959,(R u84 Z1422 84)⟩,⟨(R Z2342 u125 125),(R Z4749 u76 76),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z440,Z3318,(R Z5326 u127 127),Z440⟩,⟨(R (R Z969 u87 87) u115 115),Z3864,(R Z5841 u112 112),(R (R Z969 u87 87) u115 115)⟩,⟨(R u29 Z1566 29),Z4348,(R Z7107 u88 88),(R u29 Z1566 29)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z4860 u76 76),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 (R u54 Z2792 54) 62),(R Z4951 u127 127),(R u65 Z23 65)⟩,⟨Z652,Z3505,(R Z5454 u102 102),Z652⟩,⟨(R u7 Z1137 7),(R (R Z4046 u76 76) u127 127),Z6590,(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z4616,(R (R Z7468 u16 16) u99 99),(R u57 Z2089 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 (R u121 Z2997 121) 126),Z5198,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z733 71),Z3613,(R Z5508 u127 127),(R u71 Z733 71)⟩,⟨Z1315,Z4196,(R Z6894 u99 99),Z1315⟩,⟨(R u108 Z2219 108),Z4687,(R (R Z7748 u28 28) u99 99),(R u108 Z2219 108)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z5270 u112 112),(R u7 Z315 7)⟩,⟨(R u65 Z853 65),Z3759,(R Z5768 u112 112),(R u65 Z853 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z4286 u112 112),(R (R Z6999 u28 28) u116 116),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2347 u125 125),(R Z4778 u76 76),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z459,Z3337,(R Z5367 u102 102),Z459⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),Z3880,(R (R Z5856 u115 115) u127 127),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z4532 u102 102),(R Z7217 u28 28),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z4869 u76 76) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5007 u102 102) u115 115),(R u65 Z31 65)⟩,⟨(R (R Z677 u30 30) u46 46),Z3563,(R Z5462 u102 102),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z4059,(R Z6713 u68 68),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2119 121),(R Z4624 u112 112),(R (R Z7524 u28 28) u99 99),(R u121 Z2119 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z3020 57),(R Z5211 u102 102),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z742 71),Z3649,(R Z5726 u102 102),(R u71 Z742 71)⟩,⟨(R Z1365 u28 28),Z4232,Z6905,(R Z1365 u28 28)⟩,⟨(R u108 Z2271 108),(R Z4692 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R Z3119 u116 116) u128 128),Z5290,(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z864,Z3835,(R Z5788 u127 127),Z864⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z4308,(R Z7046 u99 99),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2401,(R Z4797 u76 76),Z2401,Z2401⟩⟩,⟨⟨(R Z492 u76 76),Z3353,Z5376,(R Z492 u76 76)⟩,⟨Z1076,Z3885,(R Z6058 u88 88),Z1076⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z4558,(R (R Z7241 u88 88) u99 99),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R (R (R Z2607 u98 98) u116 116) u118 118),(R Z4892 u76 76),(R (R (R Z2607 u98 98) u116 116) u118 118),(R (R (R Z2607 u98 98) u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2668,Z4927,(R u1 Z13 1)⟩,⟨(R Z541 u76 76),Z3388,Z5395,(R Z541 u76 76)⟩,⟨(R u54 Z1095 54),(R Z4010 u76 76),(R Z6466 u99 99),(R u54 Z1095 54)⟩,⟨(R Z1788 u36 36),Z4584,Z7280,(R Z1788 u36 36)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z2957 121),Z5030,(R u1 Z39 1)⟩,⟨Z693,Z3575,(R Z5481 u112 112),Z693⟩,⟨(R u121 Z1265 121),Z4100,Z6887,(R u121 Z1265 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z4648 u127 127),(R (R Z7645 u28 28) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 Z3031 57),(R Z5259 u102 102),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z823 1),Z3715,(R (R Z5742 u102 102) u127 127),(R u1 Z823 1)⟩,⟨Z1391,Z4255,(R Z6934 u16 16),Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4734 u76 76),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z5305 u115 115),(R u65 Z424 65)⟩,⟨Z915,Z3860,(R Z5817 u112 112),Z915⟩,⟨(R u126 (R u96 Z1542 96) 126),Z4340,(R Z7073 u16 16),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z4854 u76 76) u102 102) u115 115),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4945 u112 112),(R u65 Z20 65)⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z3452,(R Z5407 u127 127),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z4022 u76 76) u112 112),(R Z6522 u88 88),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u7 Z1995 7),(R Z4594 u112 112),(R Z7309 u88 88),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u121 Z2964 121) u125 125),Z5045,(R u7 (R u1 Z89 1) 7)⟩,⟨Z703,Z3593,Z5497,Z703⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4118 u127 127),(R Z6891 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z4667 u112 112),(R (R (R Z7695 u28 28) u88 88) u116 116),(R Z2212 u44 44)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R u121 Z3048 121),(R (R Z5263 u102 102) u115 115),(R (R Z296 u72 72) u102 102)⟩,⟨(R u65 Z847 65),Z3735,(R Z5754 u112 112),(R u65 Z847 65)⟩,⟨Z1424,Z4278,Z6973,Z1424⟩,⟨(R Z2344 u125 125),(R Z4768 u76 76),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z452,Z3322,(R Z5363 u102 102),Z452⟩,⟨(R u84 Z998 84),Z3866,(R (R Z5842 u112 112) u127 127),(R u84 Z998 84)⟩,⟨(R u96 Z1585 96),Z4362,(R (R Z7135 u28 28) u116 116),(R u96 Z1585 96)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z4862 u76 76),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2940 57),(R Z5004 u102 102),(R u65 Z25 65)⟩,⟨Z657,Z3519,(R Z5456 u102 102),Z657⟩,⟨(R u7 Z1141 7),(R (R Z4048 u76 76) u127 127),(R (R Z6602 u98 98) u99 99),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z4618 u127 127),Z7489,(R u57 Z2095 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 (R u121 Z2998 121) 126),Z5200,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z736 71),Z3620,(R (R Z5710 u102 102) u112 112),(R u71 Z736 71)⟩,⟨Z1337,(R Z4212 u102 102),Z6895,Z1337⟩,⟨(R u108 Z2225 108),Z4688,(R Z7776 u99 99),(R u108 Z2225 108)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5271,(R u7 Z317 7)⟩,⟨(R u65 Z854 65),Z3760,Z5777,(R u65 Z854 65)⟩,⟨(R u84 Z1435 84),Z4291,(R Z7016 u99 99),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),(R Z4782 u76 76),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z487 u76 76),Z3339,(R (R Z5368 u102 102) u115 115),(R Z487 u76 76)⟩,⟨Z1023,Z3881,(R Z5862 u127 127),Z1023⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z4547 u102 102),(R Z7227 u88 88),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z4876 u76 76) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2949 121),(R Z5010 u102 102),(R u65 Z32 65)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z3564,(R (R Z5463 u102 102) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1235,Z4082,(R (R Z6845 u28 28) u68 68),Z1235⟩,⟨(R u121 Z2121 121),Z4642,(R Z7546 u99 99),(R u121 Z2121 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z3021 57),Z5214,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z748 71),Z3651,(R Z5730 u102 102),(R u71 Z748 71)⟩,⟨Z1373,Z4247,(R Z6910 u99 99),Z1373⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z4702 u115 115),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩⟩,⟨⟨(R u7 Z335 7),(R u126 Z3205 126),(R Z5291 u127 127),(R u7 Z335 7)⟩,⟨Z882,Z3837,Z5790,Z882⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z4310 u127 127),(R Z7051 u116 116),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2402,(R (R Z4849 u76 76) u102 102),Z2402,Z2402⟩⟩,⟨⟨Z493,Z3357,Z5380,Z493⟩,⟨Z1077,(R Z3974 u76 76),(R Z6074 u99 99),Z1077⟩,⟨(R u1 Z1663 1),Z4559,(R Z7254 u28 28),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u98 98) u118 118),(R (R Z4893 u76 76) u127 127),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u119 (R u117 Z2757 117) 119),(R Z4930 u112 112),(R u1 Z14 1)⟩,⟨(R Z543 u76 76),Z3433,(R Z5397 u112 112),(R Z543 u76 76)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4014 u76 76),(R Z6498 u88 88),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z4586 u127 127),(R Z7295 u16 16),(R (R Z1919 u102 102) u103 103)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z2961 121),(R Z5036 u112 112),(R u65 Z67 65)⟩,⟨Z699,Z3579,Z5482,Z699⟩,⟨(R Z1282 u93 93),Z4114,Z6888,(R Z1282 u93 93)⟩,⟨(R Z2187 u98 98),(R Z4650 u112 112),(R (R Z7650 u28 28) u116 116),(R Z2187 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z3033 57),(R Z5260 u102 102),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z840 65),Z3716,(R (R Z5745 u102 102) u115 115),(R u65 Z840 65)⟩,⟨Z1392,(R Z4271 u102 102),(R Z6937 u16 16),Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z4740 u76 76) u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z5316 u102 102),(R u65 Z427 65)⟩,⟨(R Z940 u20 20),Z3861,Z5826,(R Z940 u20 20)⟩,⟨(R u126 Z1546 126),(R Z4342 u112 112),Z7083,(R u126 Z1546 126)⟩,⟨(R (R Z2449 u103 103) u112 112),(R (R Z4857 u76 76) u102 102),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u62 (R u54 Z2789 54) 62),Z4946,(R u65 Z21 65)⟩,⟨Z599,Z3456,(R (R Z5411 u115 115) u127 127),Z599⟩,⟨(R u7 Z1132 7),(R Z4042 u76 76),(R Z6570 u98 98),(R u7 Z1132 7)⟩,⟨Z2083,(R Z4595 u112 112),(R Z7359 u28 28),Z2083⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 (R u121 Z2992 121) 126),(R Z5046 u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨Z705,Z3595,(R Z5498 u127 127),Z705⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4120 u127 127),Z6892,(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2213 u44 44),(R (R Z4670 u112 112) u127 127),(R (R Z7712 u88 88) u99 99),(R Z2213 u44 44)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R u121 Z3060 121),(R Z5266 u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u65 Z849 65),Z3737,(R Z5761 u112 112),(R u65 Z849 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z4279,(R Z6983 u88 88),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2345 u125 125),(R (R Z4773 u76 76) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z453,Z3326,(R Z5365 u102 102),Z453⟩,⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),Z3868,(R (R Z5852 u112 112) u127 127),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z4364,Z7203,(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z4866 u76 76),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z2941 57),(R (R Z5005 u102 102) u112 112),(R u65 Z28 65)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z3546,(R Z5458 u102 102),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1146 7),Z4056,(R Z6618 u98 98),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z4622 u112 112),Z7503,(R u121 Z2115 121)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3018,(R Z5201 u112 112),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z739 71),Z3642,(R Z5711 u102 102),(R u71 Z739 71)⟩,⟨Z1358,Z4216,Z6898,Z1358⟩,⟨(R Z2241 u99 99),(R Z4690 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5277,(R u71 Z324 71)⟩,⟨(R u65 Z856 65),Z3762,(R Z5778 u127 127),(R u65 Z856 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z4306,(R Z7038 u16 16),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2384 126),(R (R Z4788 u76 76) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z489 u76 76),Z3341,(R Z5371 u102 102),(R Z489 u76 76)⟩,⟨(R Z1046 u53 53),Z3882,(R (R Z5970 u16 16) u68 68),(R Z1046 u53 53)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z4554,(R Z7231 u99 99),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u54 Z2566 54),(R Z4877 u76 76),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2952 121),(R (R Z5011 u102 102) u127 127),(R u65 Z33 65)⟩,⟨Z680,Z3566,Z5467,Z680⟩,⟨(R u57 Z1239 57),Z4086,(R (R (R Z6846 u28 28) u68 68) u116 116),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z4643,(R Z7567 u88 88),(R u121 Z2123 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u57 Z3022 57),Z5216,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z751 71),Z3707,(R (R Z5731 u102 102) u127 127),(R u71 Z751 71)⟩,⟨Z1377,Z4248,(R Z6917 u16 16),Z1377⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z4730 u127 127),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩⟩,⟨⟨(R u7 Z337 7),(R u126 Z3206 126),(R Z5292 u112 112),(R u7 Z337 7)⟩,⟨(R u84 Z901 84),Z3854,(R Z5796 u112 112),(R u84 Z901 84)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z4311 u127 127),Z7056,(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2404,(R (R Z4851 u76 76) u102 102),Z2404,Z2404⟩⟩,⟨⟨Z503,Z3359,Z5382,Z503⟩,⟨Z1079,(R Z3984 u76 76),(R Z6250 u88 88),Z1079⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z4562 u112 112),(R Z7272 u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R (R (R Z2612 u98 98) u116 116) u118 118),(R (R (R Z4897 u76 76) u115 115) u127 127),(R (R (R Z2612 u98 98) u116 116) u118 118),(R (R (R Z2612 u98 98) u116 116) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10653 ok10653)
