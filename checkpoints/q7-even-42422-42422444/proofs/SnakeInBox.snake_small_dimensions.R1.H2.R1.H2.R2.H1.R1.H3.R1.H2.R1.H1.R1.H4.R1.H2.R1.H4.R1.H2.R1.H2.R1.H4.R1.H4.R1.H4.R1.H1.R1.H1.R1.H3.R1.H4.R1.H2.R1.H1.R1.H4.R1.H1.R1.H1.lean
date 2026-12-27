import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080021511) (lf 7305631310497920057364) (lf 90117)) (node (lf 11068262641749675245580) (lf 14631223350) (lf 8781541999571487998020) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 119859653197888) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 134706147213350) (lf 17114783975) (lf 17114783975))) (node (node (lf 1206988890263601156) (lf 1035927978913873974) (lf 7305631311597431685142) (lf 1206988890263601156)) (node (lf 12953510069) (lf 131956831289446) (lf 12953510069) (lf 12953510069)) (node (lf 1108004270019068054) (lf 131956025983082) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 134704133816400) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 126452897759334) (lf 891800691847495712) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 7379517383576880857140) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542244) (lf 1130488178260787212) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424567) (lf 3221520392) (lf 3424567) (lf 3424567))) (node (node (lf 12819112095) (lf 900803495471939608) (lf 972885277557686310) (lf 12819112095)) (node (lf 7896134315035445444742) (lf 1144034164334379062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438291535) (lf 137999044345882) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 7305577262904345001996) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1204359) (lf 1785991) (lf 81367081992212) (lf 1204359)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 9150666030031676768320) (lf 16174948559) (lf 16174948559)) (node (lf 2056379) (lf 134703328297008) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 900825483422728199) (lf 82469680627734) (lf 1695883)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509721) (lf 1144039658134257764) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326223) (lf 882782497342062600) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 105563317338136) (lf 7969876233336327274528) (lf 1253401)) (node (lf 106115691421857) (lf 8486367063997741006900) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007367) (lf 137998105296908) (lf 15504007367) (lf 15504007367)) (node (lf 3473729) (lf 882798990016725000) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454609) (lf 1080987066072694808) (lf 909820588183650346) (lf 123708011454609)) (node (lf 12101460473106039095364) (lf 9372026953419035902006) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856716849) (lf 1130496975696117792) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375481) (lf 720652908743622668) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 16107233392) (lf 1071938082557001748) (lf 4630618117)) (node (lf 12550840499) (lf 126457259802696) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 9150611991234194735176) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 1130512370872401982) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422740499) (lf 1035937874518523976) (lf 882787996645490710) (lf 3422740499)) (node (lf 9224218816401005428890) (lf 7896107278036934131756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1576312102153994270) (lf 134700240912392) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244321) (lf 972858889278226440) (lf 3244321) (lf 3244321))) (node (node (lf 10805780631) (lf 1008900884731887640) (lf 130849265991716) (lf 10805780631)) (node (lf 13624729795) (lf 9372026952319524274228) (lf 13624729795) (lf 13624729795)) (node (lf 16712081637) (lf 1103489670777962516) (lf 16712081637) (lf 16712081637)) (node (lf 3178833) (lf 972881979022753800) (lf 3178833) (lf 3178833))) (node (node (lf 124256760709283) (lf 9372062965723380514840) (lf 909834881834975280) (lf 124256760709283)) (node (lf 12175328513094792527882) (lf 1035947773545726010) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023669) (lf 16844718116) (lf 2023669) (lf 2023669)) (node (lf 3539327) (lf 7969849200743446724620) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1188963496369373188) (lf 94567060553772) (lf 7969903248337021779988) (lf 1188963496369373188)) (node (lf 12148170901) (lf 1785962) (lf 12148170901) (lf 12148170901)) (node (lf 1761367) (lf 1080981565830152278) (lf 1761367) (lf 1761367)) (node (lf 9482770504547611443392) (lf 1103492972668338246) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1677893637) (lf 125358956118023) (lf 909811792090546202) (lf 1677893637)) (node (lf 69823216705591) (lf 1026915280154820652) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 138001863180296) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 882790193923571720) (lf 3309867) (lf 3309867))) (node (node (lf 981886983952621706) (lf 9371765728147973521432) (lf 936859778536783908) (lf 981886983952621706)) (node (lf 1630279) (lf 8486403093894271664182) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 1130496975025029142) (lf 16175177957) (lf 16175177957)) (node (lf 3342687) (lf 111056983244808) (lf 3342687) (lf 3342687))) (node (node (lf 10994520700901422022666) (lf 102266661453876) (lf 7453376422963449479230) (lf 10994520700901422022666)) (node (lf 129756332376260) (lf 9372062984415078187066) (lf 129756332376260) (lf 129756332376260)) (node (lf 2040053) (lf 138000118136870) (lf 2040053) (lf 2040053)) (node (lf 774702708119928856) (lf 7231799298206673846292) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 155659) (lf 12214255623) (lf 8781370836397368541204) (lf 155659)) (node (lf 103915460059277) (lf 12214681654) (lf 7674755370644922777670) (lf 103915460059277)) (node (lf 16040714443) (lf 1144037463540351040) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 1130507971483648042) (lf 16577781943) (lf 16577781943))) (node (node (lf 774698310208405636) (lf 1144014369366392843) (lf 720658410059857942) (lf 774698310208405636)) (node (lf 16711688375) (lf 16643981418) (lf 16711688375) (lf 16711688375)) (node (lf 5973401673) (lf 1144046261378203760) (lf 5973401673) (lf 5973401673)) (node (lf 3260681) (lf 1103512765085892696) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834835) (lf 131948912394251) (lf 87964151758880) (lf 100615582834835)) (node (lf 7084410014100092207262) (lf 8486322028001467220020) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906676933) (lf 137998104821772) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 114354578292744) (lf 3391803) (lf 3391803))) (node (node (lf 855771900802187414) (lf 8412679151501408124952) (lf 936857579513495590) (lf 855771900802187414)) (node (lf 8486466157489704943750) (lf 8486529194683838267446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735783) (lf 1130507970409906202) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342703) (lf 666609716973174796) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 1835143) (lf 936830091722539028) (lf 1597579)) (node (lf 1369155863667154988) (lf 14631305280) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14027399313) (lf 963880278534307912) (lf 14027399313) (lf 14027399313)) (node (lf 2105589) (lf 138002265882672) (lf 2105589) (lf 2105589))) (node (node (lf 1433759) (lf 105560230330379) (lf 7969759134248457289750) (lf 1433759)) (node (lf 1414164371814563866) (lf 7084387488397454164012) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454570696) (lf 1080990361923174502) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227927) (lf 972854491231649800) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 15033630744) (lf 7969885240535582031904) (lf 18143619768329)) (node (lf 1153027620231151776) (lf 7896107282434980642868) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407143526599) (lf 1130488178797658132) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 972870983906312200) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453079184) (lf 1026904285038542872) (lf 7453367404769078444074) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 8412580091001303466042) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723467824) (lf 1103489671583268896) (lf 202317723467824) (lf 202317723467824)) (node (lf 3473785) (lf 7969714092754625363980) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 7305793440084505690132) (lf 10000375941)) (node (lf 12282388643) (lf 139651399532616) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 9371981927318366765128) (lf 14698569923) (lf 14698569923)) (node (lf 1153061709118554302) (lf 1103500668712976446) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10134659219) (lf 1117002667811340360) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 12685107373) (lf 9371846803936382615596) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382309134366) (lf 137999446966280) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227941) (lf 720658405899026440) (lf 3227941) (lf 3227941))) (node (node (lf 14563877013) (lf 9150359763266782461976) (lf 118753161773092) (lf 14563877013)) (node (lf 1613893) (lf 837769593363054646) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 1130514567077117972) (lf 1876169) (lf 1876169)) (node (lf 3342673) (lf 909834881834975240) (lf 3342673) (lf 3342673))) (node (node (lf 10773132750418740527108) (lf 105564659515436) (lf 972886377069330480) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 1144034164602814522) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 138001863180324) (lf 2007219) (lf 2007219)) (node (lf 105562176487435) (lf 7674737324360576057356) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1138699) (lf 864790088797028363) (lf 936830092662407188) (lf 1138699)) (node (lf 30239992635415) (lf 15302656100) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 125359359737956) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 1103500669249847366) (lf 3219847) (lf 3219847))) (node (node (lf 810731505810817156) (lf 136354072559623) (lf 7453340374375221149722) (lf 810731505810817156)) (node (lf 11732696719620923932702) (lf 1035922479409578028) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 6913024067) (lf 138002265882632) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 972862187813158920) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 9371783742546483036184) (lf 118753564753956) (lf 2214846491)) (node (lf 56630151028807) (lf 981902378725457974) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 1103489670912180246) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 1071971067906097160) (lf 3424613) (lf 3424613))) (node (node (lf 102816082665643) (lf 14631206964) (lf 7674755366246876266558) (lf 102816082665643)) (node (lf 129756332327052) (lf 900825485704495168) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523817079) (lf 138001460477990) (lf 8523817079) (lf 8523817079)) (node (lf 119856969080856) (lf 7969669061156398088212) (lf 119856969080856) (lf 119856969080856))))) (node (node (node (node (lf 548883) (lf 12885426183) (lf 882786895388770324) (lf 548883)) (node (lf 129753983303820) (lf 105565599039546) (lf 936857580453101638) (lf 129753983303820)) (node (lf 62127843434569) (lf 9150611986836148224064) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 1130514568553513002) (lf 25233924214) (lf 25233924214))) (node (node (lf 1216014782356865030) (lf 900822184887795723) (lf 909809593067274262) (lf 1216014782356865030)) (node (lf 1482905) (lf 139654620758136) (lf 1482905) (lf 1482905)) (node (lf 48934106505241) (lf 1144040764222718054) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 666609712007053320) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 1117024658043895920) (lf 936836688792305696) (lf 100615985488019)) (node (lf 9371810785588483047582) (lf 7084387492795500675124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 56631493189671) (lf 134699570036748) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 104457765699592) (lf 3211583) (lf 3211583))) (node (node (lf 158331889238040) (lf 9371909843336049639448) (lf 936859778536783910) (lf 158331889238040)) (node (lf 40136939708425) (lf 9371972910223507357750) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 1130517866014703642) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457393) (lf 6272568601973985820684) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 7231889370199221420052) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 12885770304) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 123159933681736) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 138003205521456) (lf 2007229) (lf 2007229))) (node (node (lf 10805715085) (lf 1116998268757737479) (lf 972859988790083606) (lf 10805715085)) (node (lf 103916399583387) (lf 9150422824656682041388) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454455960) (lf 1117024657037197418) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3490073) (lf 720657306387382280) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 131951596797976) (lf 909815091967901728) (lf 48929945329673)) (node (lf 5033746499) (lf 123159933517876) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 134700106825748) (lf 15504023753) (lf 15504023753)) (node (lf 3342663) (lf 111055640854536) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 1035911484293300248) (lf 7674755355251759988778) (lf 2617548835)) (node (lf 14027399367) (lf 9371810782835944980538) (lf 14027399367) (lf 14027399367)) (node (lf 17248952529) (lf 1130517866417356832) (lf 17248952529) (lf 17248952529)) (node (lf 3219847) (lf 891789696731234316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 17046757502) (lf 882786897133862932) (lf 1105927)) (node (lf 6863008549520194945170) (lf 126458199326806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973368853) (lf 9150666034429723279432) (lf 5973368853) (lf 5973368853)) (node (lf 17249067233) (lf 1103490773510832196) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403111059) (lf 119861129830486) (lf 7969903249436533407766) (lf 10403111059)) (node (lf 1564735) (lf 1035947772606201900) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 16844636168) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 882787994900283400) (lf 3227943) (lf 3227943))) (node (node (lf 10404224882845061103626) (lf 810731502924365848) (lf 891820483057057828) (lf 10404224882845061103626)) (node (lf 6778560517) (lf 981890284097372214) (lf 6778560517) (lf 6778560517)) (node (lf 1117024664420122824) (lf 1130534358286712852) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539285) (lf 1071964470836232200) (lf 3539285) (lf 3539285))) (node (node (lf 10773348927599370608644) (lf 15033794604) (lf 111056983244848) (lf 10773348927599370608644)) (node (lf 14027415693) (lf 9371972912422530613306) (lf 14027415693) (lf 14027415693)) (node (lf 2023603) (lf 138002265882660) (lf 2023603) (lf 2023603)) (node (lf 125353386082315) (lf 7969903243938975268876) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 614411) (lf 1144013269854748683) (lf 7010456384819777716246) (lf 614411)) (node (lf 11437512784544503578662) (lf 16644833400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748167) (lf 136354476015736) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1103496271471706186) (lf 3293443) (lf 3293443))) (node (node (lf 98966046916740) (lf 136354475335800) (lf 7453376403172240179226) (lf 98966046916740)) (node (lf 106115691405471) (lf 1080958476085968940) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 138003205521416) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 855771894291628040) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 8412580072309605793816) (lf 111055640854566) (lf 2080595991)) (node (lf 56630687948871) (lf 8855401025763917086774) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826572574827) (lf 1130514567211335702) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359079) (lf 5682263784414951669772) (lf 3359079) (lf 3359079))) (node (node (lf 837765199746654346) (lf 12080463924) (lf 936853182406590526) (lf 837765199746654346)) (node (lf 6376005711) (lf 8412679173491640680512) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 138001997414438) (lf 8523800679) (lf 8523800679)) (node (lf 83571944275992) (lf 693635709696950292) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 1138821) (lf 13422362631) (lf 972858889278357524) (lf 1138821)) (node (lf 12819226795) (lf 125356808634426) (lf 972888576495386698) (lf 12819226795)) (node (lf 1513271052884099144) (lf 9150620994035402981440) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2105593) (lf 138000118562858) (lf 2105593) (lf 2105593))) (node (node (lf 1433745) (lf 102263641948218) (lf 891795194289373206) (lf 1433745)) (node (lf 16711688345) (lf 6863008545114027376684) (lf 16711688345) (lf 16711688345)) (node (lf 8120901657) (lf 8855473108646722584676) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 76968229961736) (lf 3211535) (lf 3211535))) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 972865486348222496) (lf 7895918115861830975622)) (node (lf 175926223028272) (lf 7379562419573154644020) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 1103490769752735756) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 118753161691144) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 1117012564556840984) (lf 972891874627551270) (lf 123708011454623)) (node (lf 48933703852101) (lf 9371981917422762115126) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144046262788145326) (lf 134700912115744) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391859) (lf 7453160222693544607756) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 868359) (lf 891794094777827348) (lf 2483101701)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 1144034165542338632) (lf 712787) (lf 712787)) (node (lf 69826438225983) (lf 138004682096688) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 963880280480464968) (lf 7305793441184017317910) (lf 1204243)) (node (lf 102816351084699) (lf 864785693569187884) (lf 102816351084699) (lf 102816351084699)) (node (lf 137453651968154) (lf 134699569741832) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277083) (lf 882786895388639240) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454856) (lf 7084324427007554584600) (lf 8781623044573571514400) (lf 10330573015638421454856)) (node (lf 13356277955) (lf 1144037462735044660) (lf 13356277955) (lf 13356277955)) (node (lf 1974503) (lf 134700106907668) (lf 1974503) (lf 1974503)) (node (lf 3244363) (lf 882809985133166600) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 1116976278525526040) (lf 972870984309342250) (lf 6644097059)) (node (lf 14564335817) (lf 900822187169611834) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 16441983012) (lf 811091) (lf 811091)) (node (lf 3408255) (lf 7453250294686092181516) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 963864887317676076) (lf 7969885233938512265236) (lf 581639)) (node (lf 169328347856916) (lf 139652339056726) (lf 169328347856916) (lf 169328347856916)) (node (lf 729109) (lf 123159664476246) (lf 729109) (lf 729109)) (node (lf 17249018049) (lf 134703328510020) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 1080981567373705302) (lf 720660605325017114) (lf 14161240211)) (node (lf 35738356211743) (lf 1144034163663290412) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589553824) (lf 16844718088) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162411) (lf 972859988789870600) (lf 3162411) (lf 3162411))) (node (node (lf 120409073901723) (lf 1008906382290108440) (lf 909835981346619428) (lf 120409073901723)) (node (lf 15369576645) (lf 864791191127326774) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098538) (lf 134700241027094) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162463) (lf 108857959956488) (lf 3162463) (lf 3162463))) (node (node (lf 1324114369164140550) (lf 131952938975276) (lf 7453367415764194721854) (lf 1324114369164140550)) (node (lf 15906513093) (lf 9371981919621785370682) (lf 15906513093) (lf 15906513093)) (node (lf 1859795) (lf 16442441764) (lf 1859795) (lf 1859795)) (node (lf 136348502523915) (lf 675621310382129172) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1663115) (lf 963870384875814966) (lf 720658406167543830) (lf 1663115)) (node (lf 12282388631) (lf 131956697071716) (lf 12282388631) (lf 12282388631)) (node (lf 135804250415255) (lf 1144039664308437092) (lf 135804250415255) (lf 135804250415255)) (node (lf 3449251) (lf 138002266046538) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 1080989263955099748) (lf 909811793433018394) (lf 30238650343447)) (node (lf 140200686117023) (lf 9372026947921477763116) (lf 140200686117023) (lf 140200686117023)) (node (lf 1035953273856082082) (lf 138004682096648) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 936836688792256520) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 9150449835259330035736) (lf 1071961172301299750) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1026940574022533174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574799) (lf 134700241502230) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359083) (lf 6272559594774731063308) (lf 3359083) (lf 3359083))) (node (node (lf 26941055131685) (lf 102266795671606) (lf 7453376426261984362564) (lf 26941055131685)) (node (lf 7449731147) (lf 9150548936441364922432) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 134704670638118) (lf 7986798647) (lf 7986798647)) (node (lf 1143997876691730443) (lf 720657306790133780) (lf 1143997876691730443) (lf 1143997876691730443)))))) (node (node (node (node (node (lf 155653) (lf 12080701492) (lf 7453205263087864905748) (lf 155653)) (node (lf 1351106279510458404) (lf 15033876534) (lf 7969930296323065118788) (lf 1351106279510458404)) (node (lf 14027448519) (lf 1080983770222166080) (lf 14027448519) (lf 14027448519)) (node (lf 17114783959) (lf 138004682096678) (lf 17114783959) (lf 17114783959))) (node (node (lf 147337511018506) (lf 1080963975187660854) (lf 7453205264187376533526) (lf 147337511018506)) (node (lf 1499317) (lf 136354877866086) (lf 1499317) (lf 1499317)) (node (lf 1108004270018969750) (lf 136354072559722) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178761) (lf 138002668699728) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 126450951569419) (lf 909815090625413152) (lf 84023517438318590189256710)) (node (lf 140200551866527) (lf 7896026217641687826484) (lf 140200551866527) (lf 140200551866527)) (node (lf 1603336999258325028) (lf 1103469879031496716) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473719) (lf 104457765683208) (lf 3473719) (lf 3473719))) (node (node (lf 10671579287) (lf 9150485864056349065240) (lf 107758448312358) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 1026943872557416502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143666995278) (lf 137999044362266) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3260783) (lf 7453151215494289850380) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1335431) (lf 1785867) (lf 882786895388786708) (lf 1335431)) (node (lf 167130062790700) (lf 139650460008506) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085573321) (lf 9372026958916594040896) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 138001863180336) (lf 2105595) (lf 2105595))) (node (node (lf 1302663) (lf 900825483422728203) (lf 765694403246637078) (lf 1302663)) (node (lf 32439015923739) (lf 819749697295401004) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930377) (lf 9150666049822886068324) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 891789696731021320) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 109961363914776) (lf 882793494203629600) (lf 18143619768341)) (node (lf 12953575585) (lf 864790091615698996) (lf 12953575585) (lf 12953575585)) (node (lf 16577847527) (lf 1103512759985618956) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 891806189405683720) (lf 3522881) (lf 3522881))) (node (node (lf 864779649745617040) (lf 1117015863091724312) (lf 7453340383171314171946) (lf 864779649745617040)) (node (lf 12101460469257547055112) (lf 9372062982216054931510) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317723713616) (lf 134700912214048) (lf 202317723713616) (lf 202317723713616)) (node (lf 3408249) (lf 7305631306099873546252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 16107044875) (lf 7305766418486741418004) (lf 2483200005)) (node (lf 12148170915) (lf 13422641224) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 9371972920119112007752) (lf 14698602707) (lf 14698602707)) (node (lf 1153061709118619886) (lf 1130514569895690302) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5570224147) (lf 109960223342664) (lf 8781532967083465801750) (lf 5570224147)) (node (lf 9224227823600260169882) (lf 981894681472860204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145188270110) (lf 137998775795720) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3277089) (lf 81370168852488) (lf 3277089) (lf 3277089))) (node (node (lf 119307817394327) (lf 8486276976612030644248) (lf 891806189405683748) (lf 119307817394327)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 16175112393) (lf 1103490770289606676) (lf 16175112393) (lf 16175112393)) (node (lf 3211601) (lf 104459913379848) (lf 3211601) (lf 3211601))) (node (node (lf 55528894275619) (lf 98967589650476) (lf 972885277557686320) (lf 55528894275619)) (node (lf 1486246156383641610) (lf 119859250544698) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2056437) (lf 134702925594660) (lf 2056437) (lf 2056437)) (node (lf 83571943604235) (lf 7305793435686459179020) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 9740205143286557491204) (lf 94567328989228) (lf 909808494898135060) (lf 9740205143286557491204)) (node (lf 12685058197) (lf 16107913328) (lf 12685058197) (lf 12685058197)) (node (lf 52232775721031) (lf 1144031961552863318) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 1130514570432561222) (lf 3162371) (lf 3162371))) (node (node (lf 3556974613) (lf 125358956118027) (lf 7453250302382673575962) (lf 3556974613)) (node (lf 69823216705567) (lf 8855464070661142249516) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806339) (lf 134703462531080) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 891797393312530440) (lf 3375405) (lf 3375405))) (node (node (lf 981886983751221386) (lf 7084387477402337886232) (lf 972888576092618788) (lf 981886983751221386)) (node (lf 43435608825923) (lf 8855337975369133785142) (lf 43435608825923) (lf 43435608825923)) (node (lf 1974509) (lf 134700241125398) (lf 1974509) (lf 1974509)) (node (lf 3514795) (lf 1071967769371164680) (lf 3514795) (lf 3514795))) (node (node (lf 10994736873683535806474) (lf 105565196386356) (lf 7674737351848366751806) (lf 10994736873683535806474)) (node (lf 114362766885004) (lf 7896107289032050409536) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007269) (lf 16442064934) (lf 2007269) (lf 2007269)) (node (lf 864774700399067160) (lf 7305586274501646270484) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 286731) (lf 12214919222) (lf 81366410887188) (lf 286731)) (node (lf 130303739125901) (lf 131953610063926) (lf 7969903275824812474438) (lf 130303739125901)) (node (lf 16040714439) (lf 8486529200181396406336) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 1130511270018580522) (lf 16577650871) (lf 16577650871))) (node (node (lf 253963) (lf 864793387331960843) (lf 765694402843934742) (lf 253963)) (node (lf 1499289) (lf 17046683754) (lf 1499289) (lf 1499289)) (node (lf 8120901719) (lf 1144050659424714872) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 1130534362850115672) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879251) (lf 139647037456490) (lf 882793492458553376) (lf 118207768879251)) (node (lf 9371810785588751548590) (lf 819754095341912116) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099008066820260036) (lf 134699569954828) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 118753161674760) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 963853890255241240) (lf 972886377069330470) (lf 1318945)) (node (lf 1646665) (lf 1026920777712959542) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 1130511268944838682) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375473) (lf 8781316788803793485836) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 1835019) (lf 972858889278373908) (lf 1335443)) (node (lf 167133284139057) (lf 15033958464) (lf 167133284139057) (lf 167133284139057)) (node (lf 16175079633) (lf 8855401035659521736776) (lf 16175079633) (lf 16175079633)) (node (lf 2105581) (lf 134704133701680) (lf 2105581) (lf 2105581))) (node (node (lf 1695903) (lf 105562445267008) (lf 891795194289455126) (lf 1695903)) (node (lf 1414162721943142426) (lf 7379535393577343860780) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008925627905540248) (lf 1117019159479009382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277079) (lf 76972122275848) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 125354526933016) (lf 891800693458386976) (lf 48930482233367)) (node (lf 1597507) (lf 9371846808334429126708) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 1103469879568367636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 104457765781512) (lf 3227975) (lf 3227975))) (node (node (lf 8265006124671624741008) (lf 8855464059666025971736) (lf 7969876238833885413418) (lf 8265006124671624741008)) (node (lf 119310502125765) (lf 864793390150582330) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 1103490771094913056) (lf 16175194349) (lf 16175194349)) (node (lf 3506553) (lf 720652912501719052) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 7453367392674450538516) (lf 13221601413)) (node (lf 12282388627) (lf 14631485526) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1080973869248757832) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443678910) (lf 138001460740158) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403094675) (lf 1144024264971190279) (lf 891795195900248086) (lf 10403094675)) (node (lf 12953559213) (lf 9150548925446248644652) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441489) (lf 16441966600) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 82465788182536) (lf 3309861) (lf 3309861))) (node (node (lf 14563942553) (lf 9371720692151699734552) (lf 909831583300042788) (lf 14563942553)) (node (lf 4899512387) (lf 9150422830154240180278) (lf 4899512387) (lf 4899512387)) (node (lf 2040049) (lf 1103496267847827476) (lf 2040049) (lf 2040049)) (node (lf 3391829) (lf 936856480001851400) (lf 3391829) (lf 3391829))) (node (node (lf 10773348927599370608674) (lf 109962706092076) (lf 108857959956528) (lf 10773348927599370608674)) (node (lf 981897982089117834) (lf 1117015865373425722) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 134703462531108) (lf 2056439) (lf 2056439)) (node (lf 109960223064075) (lf 7969885229540465754124) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 972858889681436692) (lf 106507)) (node (lf 34638307581975) (lf 15436873830) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 126458871365734) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 134703462727750) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 139652607492103) (lf 7969849208440028119066) (lf 83572884127876)) (node (lf 11732696719070832541726) (lf 8855473077860397006892) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7181459523) (lf 134704133701640) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 87963346403336) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 7379562404179991855128) (lf 1071975465952673828) (lf 2214846487)) (node (lf 56630687899719) (lf 1008923976489680950) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 1130511268676403222) (lf 1941677) (lf 1941677)) (node (lf 3457381) (lf 118753564753928) (lf 3457381) (lf 3457381))) (node (node (lf 102815948431523) (lf 15033860148) (lf 7969903271426765963326) (lf 102815948431523)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 134703328296998) (lf 8121147495) (lf 8121147495)) (node (lf 123155503964184) (lf 675621314274443284) (lf 123155503964184) (lf 123155503964184))))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 891794094777729044) (lf 548899)) (node (lf 1062952877763674252) (lf 109963645616186) (lf 972886377472131142) (lf 1062952877763674252)) (node (lf 184723389923400) (lf 9371972915721065496640) (lf 184723389923400) (lf 184723389923400)) (node (lf 206716307161176) (lf 1130517867088445482) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 119859250782266) (lf 936831191234150422) (lf 1187979)) (node (lf 2039989) (lf 981883686356418604) (lf 2039989) (lf 2039989)) (node (lf 66526426882073) (lf 136354475212906) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 675616911396012040) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 1144046255204073483) (lf 972865486348140576) (lf 118209782145171)) (node (lf 9371806279240076607646) (lf 1008908583192444980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 65428391780391) (lf 137998104920076) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 107756703236104) (lf 3244351) (lf 3244351))) (node (node (lf 158333969637406) (lf 1026940572009267224) (lf 972888576092618790) (lf 158333969637406)) (node (lf 48933703852103) (lf 1035927976967716918) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144046262788341966) (lf 1130522264061280282) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3482023) (lf 675616913140924428) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 15435874311) (lf 7453250299084138692628) (lf 1089541)) (node (lf 3557187619) (lf 131954281152576) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 1035947774485250120) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941693) (lf 16442441776) (lf 1941693) (lf 1941693))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 7453340372176197894166) (lf 14026940557)) (node (lf 105015911276715) (lf 9371783753541599313964) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1144046255204073578) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 81366276538376) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 136349643374616) (lf 7969930276531855818784) (lf 48930482233353)) (node (lf 5570617411) (lf 1035947773143072820) (lf 5570617411) (lf 5570617411)) (node (lf 1892581) (lf 137998641709076) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 114354578391048) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 8855473066865280729112) (lf 7969903260431649685546) (lf 2885984291)) (node (lf 14564270279) (lf 7896107285733515526202) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731837136) (lf 134700912590880) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3416479) (lf 909804095509151756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 17046683659) (lf 8781532965983954173972) (lf 73735)) (node (lf 1482805) (lf 14362165334) (lf 1482805) (lf 1482805)) (node (lf 680005) (lf 9372026963314640552008) (lf 680005) (lf 680005)) (node (lf 17249067201) (lf 1103496271069052996) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013723795) (lf 123159664713814) (lf 7969930271034297679894) (lf 12013723795)) (node (lf 35738356244535) (lf 119858311020588) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589619408) (lf 134701583253512) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260711) (lf 891795194289242120) (lf 3260711) (lf 3260711))) (node (node (lf 1270031589404983306) (lf 6863008534118911098904) (lf 909834881834975268) (lf 1270031589404983306)) (node (lf 11953940559313576148996) (lf 1008911881861595190) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359063) (lf 909835981346619400) (lf 3359063) (lf 3359063))) (node (node (lf 56628540137507) (lf 125355869110316) (lf 118753564753968) (lf 56628540137507)) (node (lf 15906463941) (lf 1035930175990972474) (lf 15906463941) (lf 15906463941)) (node (lf 2056419) (lf 134704133701668) (lf 2056419) (lf 2056419)) (node (lf 126452897726475) (lf 909804096851623948) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1155211) (lf 837769590141796363) (lf 7453178242589612261398) (lf 1155211)) (node (lf 11437512784544503578646) (lf 17047486590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1035953273251348580) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163))) (node (node (lf 98966248267908) (lf 136354475212811) (lf 7969885237237047148570) (lf 98966248267908)) (node (lf 140200686117051) (lf 1116987273641803820) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 16442441736) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 882793492458504200) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 8486367048604578218008) (lf 118753161773094) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 1103496267982045206) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408231) (lf 5903624713299868942348) (lf 3408231) (lf 3408231))) (node (node (lf 837764100167843978) (lf 131953475846196) (lf 8781587032269226901566) (lf 837764100167843978)) (node (lf 7449747535) (lf 8486466149786613104704) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 138002265882662) (lf 8523800663) (lf 8523800663)) (node (lf 1080947482513244184) (lf 7453178241490100633620) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 81370168983572) (lf 1204357)) (node (lf 16040452267) (lf 126456320278586) (lf 8781623067663315697738) (lf 16040452267)) (node (lf 184725470322760) (lf 1080969471202246720) (lf 184725470322760) (lf 184725470322760)) (node (lf 2040025) (lf 1130534359763107882) (lf 2040025) (lf 2040025))) (node (node (lf 1695889) (lf 102263910383674) (lf 909809593067290646) (lf 1695889)) (node (lf 2039961) (lf 7084369473998944649260) (lf 2039961) (lf 2039961)) (node (lf 66526426767385) (lf 9150621013826612281444) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 76968364179464) (lf 3244303) (lf 3244303))) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7453340377673756033056) (lf 7896026202252887867526)) (node (lf 175926223028256) (lf 7896071253637961613364) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 1130512367516958732) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 6308544520) (lf 3375425) (lf 3375425))) (node (node (lf 106113677861009) (lf 1144034162321113112) (lf 114355518177318) (lf 106113677861009)) (node (lf 44535120437257) (lf 1116992771199942710) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762097385646) (lf 137999446999072) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424627) (lf 7674521151578461880332) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 1106026) (lf 909808493555744788) (lf 4630585349)) (node (lf 3691405331) (lf 14631370824) (lf 3691405331) (lf 3691405331)) (node (lf 680003) (lf 1080987069293920328) (lf 680003) (lf 680003)) (node (lf 1720444884563640414) (lf 1103489673596534846) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 119860189790215) (lf 7453367393773962166294) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 8855301941074556616748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 137998104625160) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 891794094777597960) (lf 3293467) (lf 3293467))) (node (node (lf 88520954929301) (lf 7379472332187444281368) (lf 108856349081636) (lf 88520954929301)) (node (lf 13624713411) (lf 8855473082258443518004) (lf 13624713411) (lf 13624713411)) (node (lf 16711999689) (lf 137998641790996) (lf 16711999689) (lf 16711999689)) (node (lf 3260747) (lf 891817184522125320) (lf 3260747) (lf 3260747))) (node (node (lf 3422904355) (lf 1143997876692402200) (lf 909831583300042800) (lf 3422904355)) (node (lf 972891882211819716) (lf 9150485882748046737466) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811059) (lf 16844636196) (lf 811059) (lf 811059)) (node (lf 3441023) (lf 891789696731316236) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 119858311290924) (lf 891794096388620308) (lf 1237127)) (node (lf 1387137825643986964) (lf 1835226) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973254165) (lf 1117015867252473942) (lf 5973254165) (lf 5973254165)) (node (lf 17248952545) (lf 138001863393348) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 1117010364392734806) (lf 7453205266386399789082) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1026943871886327852) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214162190496) (lf 134702925594632) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195179) (lf 82469680496648) (lf 3195179) (lf 3195179))) (node (node (lf 120409073868947) (lf 8412535036313332006936) (lf 936857579513495588) (lf 120409073868947)) (node (lf 13490495621) (lf 8855301946572114755638) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545428901930) (lf 137998775910422) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3211615) (lf 1071965570347876360) (lf 3211615) (lf 3211615))) (node (node (lf 10847144912192639614982) (lf 136350985551916) (lf 7674728344649111994430) (lf 10847144912192639614982)) (node (lf 14027366541) (lf 1116994970223198266) (lf 14027366541) (lf 14027366541)) (node (lf 1859763) (lf 16845094948) (lf 1859763) (lf 1859763)) (node (lf 139647037456395) (lf 675621310516346900) (lf 139647037456395) (lf 139647037456395)))) (node (node (node (lf 1155085) (lf 119858982346806) (lf 720658406972850198) (lf 1155085)) (node (lf 12819292311) (lf 136354743648356) (lf 12819292311) (lf 12819292311)) (node (lf 118211661586583) (lf 126458467795046) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 1103512764146368586) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 1080989262411497483) (lf 972862188216320026) (lf 47830836387863)) (node (lf 105015911309487) (lf 9372062976718496792620) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 972865486348091400) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 9371810764144247308312) (lf 891820483057057830) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 119858982109238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 137998776385558) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 666609713886167052) (lf 3391851) (lf 3391851))) (node (node (lf 26941055131661) (lf 105565330604086) (lf 7674737355146901635140) (lf 26941055131661)) (node (lf 6375989319) (lf 9371909865326282195008) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 138003205521446) (lf 7986667575) (lf 7986667575)) (node (lf 11543830572) (lf 6272613642368306118676) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 286725) (lf 12080021515) (lf 7969714097152671875092) (lf 286725)) (node (lf 1351106279510458380) (lf 125356540198966) (lf 936856480941473860) (lf 1351106279510458380)) (node (lf 16040730831) (lf 1117012567241195584) (lf 16040730831) (lf 16040730831)) (node (lf 17114783927) (lf 134701583302698) (lf 17114783927) (lf 17114783927))) (node (node (lf 11611021453) (lf 1080963975456096310) (lf 7674566193072293806102) (lf 11611021453)) (node (lf 1581239) (lf 139653412798566) (lf 1581239) (lf 1581239)) (node (lf 1108003719927611542) (lf 139652607492202) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 1130534362313244752) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279848181766) (lf 1080990363466727526) (lf 936836688792289312) (lf 84023517546408279848181766)) (node (lf 140200551833775) (lf 981884786404933684) (lf 140200551833775) (lf 140200551833775)) (node (lf 195719848296484) (lf 1130491476795719692) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522871) (lf 107756703219720) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 9371846792941266337816) (lf 1071964470836232230) (lf 12819095707)) (node (lf 8486466154191170060422) (lf 1117015865104990262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584177088541573198) (lf 1130496975293464602) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 1785995) (lf 891794094777745428) (lf 1597575)) (node (lf 1369155863667154988) (lf 109964048269376) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101206729) (lf 9372062987713613070400) (lf 15101206729) (lf 15101206729)) (node (lf 2056429) (lf 134703462531120) (lf 2056429) (lf 2056429))) (node (node (lf 1433735) (lf 963875882433953856) (lf 7453250300183650320406) (lf 1433735)) (node (lf 1414164371814629418) (lf 9150404810258172526636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622395033) (lf 9372026978707803340900) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162391) (lf 909804095508938760) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 117657945423896) (lf 7453376406470775062560) (lf 13745439023113)) (node (lf 12953559201) (lf 8855301945472603127860) (lf 12953559201) (lf 12953559201)) (node (lf 16040911047) (lf 1130534357749841932) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 909820588183601160) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821472912) (lf 1144037460855996440) (lf 8781505956480817807402) (lf 1008894837821472912)) (node (lf 12101460473106039095304) (lf 7379562422871689527354) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 202317723713584) (lf 137999447097376) (lf 202317723713584) (lf 202317723713584)) (node (lf 3424633) (lf 7453205258689818394636) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 16107266160) (lf 7453340371076686266388) (lf 4630683653)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1035937872572366920) (lf 14430134467) (lf 14430134467)) (node (lf 9445881521099734106302) (lf 1103496270666399806) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3422773267) (lf 1080973870792310856) (lf 7453376400973216923670) (lf 3422773267)) (node (lf 12953559227) (lf 900814490588217388) (lf 12953559227) (lf 12953559227)) (node (lf 1576329145188204574) (lf 137999044263944) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178789) (lf 1071938082556772360) (lf 3178789) (lf 3178789))) (node (node (lf 14563877015) (lf 774702705905336344) (lf 909820588183601188) (lf 14563877015)) (node (lf 15235342531) (lf 981886985562439734) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 1130512368053829652) (lf 1974501) (lf 1974501)) (node (lf 3244369) (lf 1071961172301299720) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 100067101294636) (lf 909835981346619440) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 1080983769819512890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 138001460477988) (lf 2007267) (lf 2007267)) (node (lf 1105931) (lf 7969876222341210996748) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1188989884648439812) (lf 1116987274648551468) (lf 8781559987581718446100) (lf 1188989884648439812)) (node (lf 1098981675319574676) (lf 16644784248) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232775720983) (lf 9150666042126304673878) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 1103496271203270726) (lf 3187075) (lf 3187075))) (node (node (lf 3556941829) (lf 126458467762187) (lf 909811792090628122) (lf 3556941829)) (node (lf 69823216672799) (lf 9150611975841031946284) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778806307) (lf 138001997414408) (lf 6778806307) (lf 6778806307)) (node (lf 3391789) (lf 909811792090447880) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 7896044216647034552344) (lf 111056983244836) (lf 8043618172539877081226)) (node (lf 56629748359235) (lf 9150485880549023481910) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177901) (lf 137998776008726) (lf 16175177901) (lf 16175177901)) (node (lf 3375461) (lf 972891874627551240) (lf 3375461) (lf 3375461))) (node (node (lf 10994736881380184383498) (lf 109963242962996) (lf 7969885257028256448574) (lf 10994736881380184383498)) (node (lf 129756332376204) (lf 981894682815037504) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007221) (lf 16844718118) (lf 2007221) (lf 2007221)) (node (lf 900803497418096664) (lf 7453160227091591118868) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 548875) (lf 12214255627) (lf 765693303332306964) (lf 548875)) (node (lf 103365704237196) (lf 136351656640566) (lf 909835982688829510) (lf 103365704237196)) (node (lf 1071971074416656582) (lf 1026926275271098432) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2039929) (lf 1103490771766001706) (lf 2039929) (lf 2039929))) (node (node (lf 253959) (lf 900822184887795719) (lf 82466593603606) (lf 253959)) (node (lf 2039991) (lf 136355548954736) (lf 2039991) (lf 2039991)) (node (lf 5973401625) (lf 1080989269927788644) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 134706147213406) (lf 3326217) (lf 3326217))) (node (node (lf 100615985504407) (lf 139646433312779) (lf 891800691847512096) (lf 100615985504407)) (node (lf 9371810785588751548574) (lf 8855256909476329340980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892455) (lf 137998104838156) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 130849265975304) (lf 3473723) (lf 3473723))) (node (node (lf 35736342749209) (lf 8855401009271242670104) (lf 108857959956518) (lf 35736342749209)) (node (lf 44535120453701) (lf 8855464076158700388406) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 1130512368456482842) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408241) (lf 5903633720499123699724) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 1835147) (lf 1071938082556919828) (lf 1597587)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 9150548940839411433544) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 138002668585008) (lf 2105533) (lf 2105533))) (node (node (lf 1695919) (lf 1080969472745799744) (lf 909809593067372566) (lf 1695919)) (node (lf 105016045559979) (lf 981886984891351084) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454570648) (lf 9150666050922397696102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293463) (lf 675621309442588680) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 126454038577176) (lf 7674755349754201849888) (lf 48929945346057)) (node (lf 4765294659) (lf 8412679166894570913844) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1130491477332590612) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260743) (lf 107756703318024) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453030032) (lf 9150611964845915668504) (lf 7453376411968333201450) (lf 1008911880453030032)) (node (lf 13490512069) (lf 8855301948771138011194) (lf 13490512069) (lf 13490512069)) (node (lf 16175194321) (lf 1130512368859136032) (lf 16175194321) (lf 16175194321)) (node (lf 3539321) (lf 909804095509135372) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 7674728321559367811092) (lf 13221666949)) (node (lf 12550824099) (lf 15034138710) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 1117002666804592712) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249067257) (lf 1103512763341062206) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013707411) (lf 1144024265575612488) (lf 8781541974282720559126) (lf 12013707411)) (node (lf 12685058221) (lf 123159933452332) (lf 12685058221) (lf 12685058221)) (node (lf 123709622460577) (lf 16844619784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 82465922400264) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711134356) (lf 7896017195049270280216) (lf 972881979022753828) (lf 972865490711134356)) (node (lf 6778560579) (lf 7379562420672666271798) (lf 6778560579) (lf 6778560579)) (node (lf 1974473) (lf 1130517865612050452) (lf 1974473) (lf 1974473)) (node (lf 3473749) (lf 972885277557686280) (lf 3473749) (lf 3473749))) (node (node (lf 10773348923200854310916) (lf 117659287601196) (lf 936859778536783920) (lf 10773348923200854310916)) (node (lf 14027415749) (lf 1144037463137697850) (lf 14027415749) (lf 14027415749)) (node (lf 2023651) (lf 138001997414436) (lf 2023651) (lf 2023651)) (node (lf 117656804573195) (lf 891789698342109196) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 221195) (lf 1026919677798285323) (lf 8781623037976501747732) (lf 221195)) (node (lf 65424633159703) (lf 1835114) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 15034171498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 138001997611078) (lf 3252619) (lf 3252619))) (node (node (lf 98966248267922) (lf 139652607598718) (lf 855768597904474138) (lf 98966248267922)) (node (lf 106115691405495) (lf 9150620983040286703660) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181459491) (lf 138002668584968) (lf 7181459491) (lf 7181459491)) (node (lf 3244337) (lf 87963480621064) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 7896071238244798824472) (lf 909820588183601190) (lf 4228128799)) (node (lf 56630151012419) (lf 8412679167994082541622) (lf 56630151012419) (lf 56630151012419)) (node (lf 1957999) (lf 1103490770423824406) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 1071975465952673800) (lf 3506533) (lf 3506533))) (node (node (lf 6862972516324592599178) (lf 125356405981236) (lf 909831584642318398) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9371846814931498893376) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 138001863180326) (lf 8121147479) (lf 8121147479)) (node (lf 1026904286984699928) (lf 8781325800401094754324) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 909808493555646484) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 14631256122) (lf 8781623065464292442182) (lf 1062952877763674252)) (node (lf 1513271052884099144) (lf 1035933474525855808) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 25233924184) (lf 1103500667370799146) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187975) (lf 119859250815034) (lf 972859988789985302) (lf 1187975)) (node (lf 1581209) (lf 8486313016404165951532) (lf 1581209) (lf 1581209)) (node (lf 8120901705) (lf 1117024664016584816) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 693631310173929480) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 1144050653250650119) (lf 7453250305681208459296) (lf 118209782210711)) (node (lf 1581121) (lf 837768493851426868) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1103489670241091596) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 108856349081608) (lf 3277119) (lf 3277119))) (node (node (lf 1297071879269629976) (lf 1035947771264024600) (lf 111056983244838) (lf 1297071879269629976)) (node (lf 44535120453641) (lf 8855473083357955145782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788341934) (lf 137999044821018) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539313) (lf 7231799293808627335180) (lf 3539313) (lf 3539313)))) (node (node (node (lf 872488965) (lf 15436144742) (lf 7969759133148945661972) (lf 872488965)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906933904) (lf 119860190068808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153058959936815292) (lf 16845094960) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14027071633) (lf 1116998268757737483) (lf 7969849206241004863510) (lf 14027071633)) (node (lf 105015911276699) (lf 7379562415175108132908) (lf 105015911276699) (lf 105015911276699)) (node (lf 137453652033738) (lf 1144050653250650218) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195163) (lf 81366410756104) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 139648178307096) (lf 936836689732173856) (lf 10330573015638421454868)) (node (lf 6644359235) (lf 1117012566435889204) (lf 6644359235) (lf 6644359235)) (node (lf 16712081639) (lf 1103475377126588436) (lf 16712081639) (lf 16712081639)) (node (lf 3490121) (lf 118753161773064) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 9371981900930087698456) (lf 909820589526040618) (lf 2886000675)) (node (lf 14027399365) (lf 981894682412384314) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 137999447474208) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 972854491231862796) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 17046790270) (lf 7453376399873705295892) (lf 188423)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (node (lf 679957) (lf 9372062992111659581512) (lf 679957) (lf 679957)) (node (lf 17249018097) (lf 1130517868833275972) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 972859989193064470) (lf 14161207443)) (node (lf 35738356244511) (lf 1080983768879988780) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709555343520) (lf 138000118136840) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309863) (lf 909809593067159560) (lf 3309863) (lf 3309863))) (node (node (lf 1270046982769172490) (lf 7084369463003828371480) (lf 972885277557686308) (lf 1270046982769172490)) (node (lf 13490495683) (lf 8412580088802280210486) (lf 13490495683) (lf 13490495683)) (node (lf 58830516477995) (lf 1103469879702585366) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424599) (lf 936857579513495560) (lf 3424599) (lf 3424599))) (node (node (lf 1324087979878400006) (lf 126455380754476) (lf 1071975465952673840) (lf 1324087979878400006)) (node (lf 13624713357) (lf 8855473085556978401338) (lf 13624713357) (lf 13624713357)) (node (lf 2056403) (lf 138002668584996) (lf 2056403) (lf 2056403)) (node (lf 9060565003) (lf 972854491634925580) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 1269899) (lf 864791188308672523) (lf 7969687076654419230742) (lf 1269899)) (node (lf 11437512780695877238806) (lf 126459138850916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415303) (lf 125358956167268) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 1103500669518282826) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1035953267681312868) (lf 7674755346455666966554) (lf 1237015)) (node (lf 140200686117047) (lf 1144008871808679980) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 16845094920) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 891800691847462920) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 864774698452910104) (lf 909831583300042790) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 9371909859828724056118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 1130517865746268182) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424615) (lf 666609713080860684) (lf 3424615) (lf 3424615))) (node (node (lf 837765199679471754) (lf 136351522422836) (lf 972881979425620030) (lf 837765199679471754)) (node (lf 5302214727) (lf 963875880487796800) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 134704133701670) (lf 8523800631) (lf 8523800631)) (node (lf 1116976279532273688) (lf 7969687075554907602964) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1335429) (lf 13422911560) (lf 1071938082556903444) (lf 1335429)) (node (lf 16040583343) (lf 12483117114) (lf 972891875030270032) (lf 16040583343)) (node (lf 14027448521) (lf 1116998268758081600) (lf 14027448521) (lf 14027448521)) (node (lf 2089211) (lf 134702925594672) (lf 2089211) (lf 2089211))) (node (node (lf 1302667) (lf 1080966172666970123) (lf 936831191234166806) (lf 1302667)) (node (lf 1116998272919437464) (lf 7379517379178834346028) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709622509769) (lf 1080989262411546724) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260687) (lf 765688905285599240) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7305793446681575456800) (lf 7896026205551489900678)) (node (lf 175926222913568) (lf 1008911881727377460) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 1103496267310956556) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 130849265991688) (lf 3408193) (lf 3408193))) (node (node (lf 123705863905425) (lf 1026943870544150552) (lf 118753564753958) (lf 123705863905425)) (node (lf 48933166948361) (lf 1144014369366818870) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 134700912132128) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473779) (lf 7969669056758351577100) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409392645) (lf 868363) (lf 936830091722620948) (lf 1409392645)) (node (lf 3959840803) (lf 15034024008) (lf 3959840803) (lf 3959840803)) (node (lf 679955) (lf 1117015866312949832) (lf 679955) (lf 679955)) (node (lf 1720444884563640382) (lf 1130511271360757822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 123158725189704) (lf 7674728322658879438870) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 9150449846254446313516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 134700106678280) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 909808493555515400) (lf 3178785) (lf 3178785))) (node (node (lf 10268893333) (lf 7895981166252251250712) (lf 111055640772644) (lf 10268893333)) (node (lf 14161584323) (lf 1144013269855191092) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 1103486372243030036) (lf 2040039) (lf 2040039)) (node (lf 3293515) (lf 909831583300042760) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 9150666008041444212760) (lf 972881979022753840) (lf 12013887651)) (node (lf 1663051) (lf 9371846811632964010042) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 138000118136868) (lf 679987) (lf 679987)) (node (lf 3473791) (lf 909804095509233676) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1630343) (lf 1026915282100977708) (lf 8781541973183208931348) (lf 1630343)) (node (lf 169328347742228) (lf 15302606948) (lf 169328347742228) (lf 169328347742228)) (node (lf 565269) (lf 1035945569153761366) (lf 565269) (lf 565269)) (node (lf 17248952513) (lf 1103512763743715396) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 1144031962157006934) (lf 7969714100451206758426) (lf 1220629)) (node (lf 69823350956063) (lf 1117015864433901612) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 138001460477960) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 1071939182068416520) (lf 3244331) (lf 3244331))) (node (node (lf 837756402512576650) (lf 8855256894083166552088) (lf 972886377069330468) (lf 837756402512576650)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 1630361895557480490) (lf 134700241043478) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3277151) (lf 936859778536783880) (lf 3277151) (lf 3277151))) (node (node (lf 1400875) (lf 139649520484396) (lf 7969876249829001691198) (lf 1400875)) (node (lf 15906513037) (lf 1144016568390074426) (lf 15906513037) (lf 15906513037)) (node (lf 1728691) (lf 134706147213348) (lf 1728691) (lf 1728691)) (node (lf 10201653272) (lf 6272568606372032331796) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1206988890263601156) (lf 119858982379574) (lf 7010483406417541988374) (lf 1206988890263601156)) (node (lf 16577388695) (lf 139653278580836) (lf 16577388695) (lf 16577388695)) (node (lf 1108004270019068102) (lf 1080990369036763238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 1144039658738401380) (lf 8781623041275036631066) (lf 47832447000599)) (node (lf 105015911309471) (lf 6863008549512073887796) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 1130484879725854732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 87967238717448) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 7896107267041817853976) (lf 909834881834975270) (lf 10805829787)) (node (lf 127008023060679) (lf 1080983769551077430) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833871) (lf 1130534358420930582) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 7010429357724455305228) (lf 3441003) (lf 3441003))) (node (node (lf 24741897609229) (lf 109963377180726) (lf 7969885260326791331908) (lf 24741897609229)) (node (lf 7449731143) (lf 123159933616192) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 16442441766) (lf 17114800375) (lf 17114800375)) (node (lf 11543085067) (lf 720657307461222420) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 548869) (lf 12080734260) (lf 720657310548230164) (lf 548869)) (node (lf 1351104630041640972) (lf 126456051843126) (lf 972885277960503364) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1144034165005467712) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 138000118186026) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988677) (lf 1116992772206690358) (lf 7969714098252183502870) (lf 11610988677)) (node (lf 12953510041) (lf 16107044970) (lf 12953510041) (lf 12953510041)) (node (lf 1777753) (lf 1117024663613931632) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 134704670687320) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 972865486348124192) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 1008906384169156660) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789637) (lf 134699569938444) (lf 15369789637) (lf 15369789637)) (node (lf 3359035) (lf 111055640756232) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 1008923974476415000) (lf 909835981346619430) (lf 12819095703)) (node (lf 8486466157489772093574) (lf 1144037462869262390) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503584177088541540430) (lf 137999044444186) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3309935) (lf 7969660049559096819724) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 1835015) (lf 909808493555662868) (lf 1204363)) (node (lf 167133284016172) (lf 117660629778496) (lf 167133284016172) (lf 167133284016172)) (node (lf 16174948553) (lf 1008923977697640520) (lf 16174948553) (lf 16174948553)) (node (lf 2056381) (lf 138001997414448) (lf 2056381) (lf 2056381))) (node (node (lf 1695879) (lf 123158187737099) (lf 7674611229068567592982) (lf 1695879)) (node (lf 1414164371814629402) (lf 9371765739143089799212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930329) (lf 9372063007504822370404) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211543) (lf 936825693675814920) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 14630977560) (lf 7674737335355692335136) (lf 48929945346069)) (node (lf 17248559265) (lf 9371810779537410097204) (lf 17248559265) (lf 17248559265)) (node (lf 16577781959) (lf 1103464382010146836) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 936842186350477320) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079192) (lf 8486529178191163850776) (lf 7305793452179133595690) (lf 1008911880453079192)) (node (lf 12101460473106039078920) (lf 981890284365807674) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1657386792661942320) (lf 1130507970812559392) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3449251) (lf 7674566187574735667212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 7969849205141493235732) (lf 4630814725)) (node (lf 12550856883) (lf 136352864600136) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 8855473093253559795784) (lf 14430134419) (lf 14430134419)) (node (lf 1153061709118619838) (lf 1130517868430622782) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 5570256915) (lf 1080973871060746312) (lf 7674737329858134196246) (lf 5570256915)) (node (lf 12685107381) (lf 8855337969871575646252) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357382309134366) (lf 134700912082952) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195173) (lf 693636807732150280) (lf 3195173) (lf 3195173))) (node (node (lf 10805780629) (lf 8855211858086892765208) (lf 111055640854564) (lf 10805780629)) (node (lf 15235375299) (lf 8412553067204515938358) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 1103492969312894996) (lf 2040037) (lf 2040037)) (node (lf 3293521) (lf 891820483057057800) (lf 3293521) (lf 3293521))) (node (node (lf 55528894275589) (lf 102266124582956) (lf 936857579513495600) (lf 55528894275589)) (node (lf 14698537163) (lf 1117012566838542394) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 134703328296996) (lf 2007251) (lf 2007251)) (node (lf 100064618266635) (lf 7453376395475658784780) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1188989885655097350) (lf 819754091852234763) (lf 7969930269934786052116) (lf 1188989885655097350)) (node (lf 1499191) (lf 17047437438) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9372062999808240975958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1130517868967493702) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 14630600711) (lf 972862187813339162) (lf 10182836929063844724740)) (node (lf 11732417495893935570974) (lf 9371972904725949218860) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7181492323) (lf 134703730999304) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 936833390257324040) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 837753100688637976) (lf 972891874627551268) (lf 1302559)) (node (lf 47834058006599) (lf 9371846809433940754486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1130507970141470742) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 114355518177288) (lf 3391845) (lf 3391845))) (node (node (lf 10994736881380117200906) (lf 117659824472116) (lf 891817186132803646) (lf 10994736881380117200906)) (node (lf 129755929673868) (lf 8486403099391829803072) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 134702925594662) (lf 2023543) (lf 2023543)) (node (lf 963853892201398296) (lf 7674521155976508391444) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286739) (lf 12482723851) (lf 81367081975828) (lf 286739)) (node (lf 129754989961386) (lf 139650191573046) (lf 7969930297422576746566) (lf 129754989961386)) (node (lf 1712209) (lf 8855464081656258527296) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 1130512369530224682) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647199) (lf 900822189115768890) (lf 891795194289356822) (lf 647199)) (node (lf 1581237) (lf 139654083887216) (lf 1581237) (lf 1581237)) (node (lf 66526426882121) (lf 1117018066946818148) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 138004682096734) (lf 3178765) (lf 3178765))) (node (node (lf 118209782161559) (lf 139647305891946) (lf 909815090625429536) (lf 118209782161559)) (node (lf 9371810785588751483038) (lf 9371765743541136310324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029808365607) (lf 1130496974353940492) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522875) (lf 3221536776) (lf 3522875) (lf 3522875))) (node (node (lf 1297071879269629976) (lf 9150548914451132366872) (lf 1071965570347876390) (lf 1297071879269629976)) (node (lf 48933166964805) (lf 9150611981338590085174) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452495) (lf 1130514567479771162) (lf 140203773452495) (lf 140203773452495)) (node (lf 3441009) (lf 675616912335618060) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 15301927012) (lf 765693303735009300) (lf 1597603)) (node (lf 3691421747) (lf 126456722931776) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 9371909869724328706120) (lf 16174948497) (lf 16174948497)) (node (lf 2007277) (lf 134704670638128) (lf 2007277) (lf 2007277))) (node (node (lf 7600842271574581133446) (lf 1080969473014235200) (lf 936831191234248726) (lf 7600842271574581133446)) (node (lf 105016045559963) (lf 837764095804915756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117012018962432152) (lf 9372063008604333998182) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326231) (lf 693635708220506120) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 10201415704) (lf 7969903254934091546656) (lf 18143619751945)) (node (lf 5033730115) (lf 8855401024664405458996) (lf 5033730115) (lf 5033730115)) (node (lf 16175128805) (lf 134700106809364) (lf 16175128805) (lf 16175128805)) (node (lf 3293511) (lf 108856349163528) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 9371972893730832941080) (lf 7969885246033140170794) (lf 1335331)) (node (lf 119311039013063) (lf 9150449853951027707962) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177937) (lf 1130514567882424352) (lf 16175177937) (lf 16175177937)) (node (lf 3187075) (lf 972854491231846412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 107762072780933) (lf 17046683655) (lf 7969876226739257507860) (lf 107762072780933)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 5973368901) (lf 1144024264971468872) (lf 5973368901) (lf 5973368901)) (node (lf 17249067249) (lf 1130534361105285182) (lf 17249067249) (lf 17249067249))) (node (node (lf 14161191059) (lf 1144024264971190283) (lf 7674755344256643710998) (lf 14161191059)) (node (lf 864795044787683500) (lf 1026940573351444524) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 141302345441441) (lf 16441982984) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211559) (lf 82466593488904) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1071961172301299748) (lf 1269787)) (node (lf 6778593349) (lf 7896071254737473241142) (lf 6778593349) (lf 6778593349)) (node (lf 2040009) (lf 134700107284500) (lf 2040009) (lf 2040009)) (node (lf 3490133) (lf 107758448312328) (lf 3490133) (lf 3490133))) (node (node (lf 10773348927598900822020) (lf 14631141420) (lf 972888576092618800) (lf 10773348927598900822020)) (node (lf 15906513099) (lf 1026922976736215098) (lf 15906513099) (lf 15906513099)) (node (lf 2023635) (lf 134703730999332) (lf 2023635) (lf 2023635)) (node (lf 15033491467) (lf 7674755338759085572108) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 352267) (lf 1035926879402246196) (lf 5903651740395191353366) (lf 352267)) (node (lf 11437260579116744491030) (lf 16107962480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 131956429504624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 1130534361642156102) (lf 3260675) (lf 3260675))) (node (node (lf 810731505810817156) (lf 136354475212807) (lf 7305793443383040573466) (lf 810731505810817156)) (node (lf 106115691405487) (lf 9371981911925203976236) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 134704670638088) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 87964151709704) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 1008911879848329240) (lf 108856349163558) (lf 6375612447)) (node (lf 56630687883331) (lf 8486466144289054965814) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 1130512368188047382) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539301) (lf 5534689831825006821388) (lf 3539301) (lf 3539301))) (node (node (lf 783720904639398026) (lf 126455917625396) (lf 7969930293024530235454) (lf 783720904639398026)) (node (lf 5436465223) (lf 981902379396546624) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 134703462531110) (lf 8121147447) (lf 8121147447)) (node (lf 1035911486239457304) (lf 693635709025861652) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1106053) (lf 12886040640) (lf 936830091722522644) (lf 1106053)) (node (lf 129754989961356) (lf 15033909306) (lf 936859779476357194) (lf 129754989961356)) (node (lf 184725470322766) (lf 8855473088855513284672) (lf 184725470322766) (lf 184725470322766)) (node (lf 2040055) (lf 1130522265135022122) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 1026922976333217803) (lf 82469680611350) (lf 1302673)) (node (lf 2040001) (lf 810742498040643628) (lf 2040001) (lf 2040001)) (node (lf 5973286937) (lf 1144050659827368056) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 720652908340805640) (lf 3162383) (lf 3162383))) (node (node (lf 6715326495144419672198) (lf 1144050653250650123) (lf 909815090625511456) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 9371783757939645825076) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 1130511268005314572) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309887) (lf 111055640772616) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954585) (lf 119856968843288) (lf 1071967769371164710) (lf 123705863954585)) (node (lf 48933166964745) (lf 9150620988537844842550) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 1130534358689366042) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3359091) (lf 7305586270103599759372) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 882786895388868628) (lf 1409359877)) (node (lf 3959873587) (lf 139650862661696) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1117012567778066504) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 134706147213360) (lf 2089087) (lf 2089087))) (node (node (lf 114359947894924) (lf 1144019866924613643) (lf 855766398881218582) (lf 114359947894924)) (node (lf 105015911211163) (lf 8412580083304722071596) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453652033690) (lf 9372063014101892137072) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244315) (lf 81367081844744) (lf 3244315) (lf 3244315))) (node (node (lf 10330573011789929414664) (lf 6715389545532692463640) (lf 972865486751203360) (lf 10330573011789929414664)) (node (lf 5570650179) (lf 1117015864970772532) (lf 5570650179) (lf 5570650179)) (node (lf 16175128777) (lf 1130496974890811412) (lf 16175128777) (lf 16175128777)) (node (lf 3195211) (lf 6308626440) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1080947480969691160) (lf 8781559999676346351658) (lf 3422871587)) (node (lf 14564270277) (lf 8486403096093294919738) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 1130534359092019232) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 76972122488844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 7674737328758622568468) (lf 319495)) (node (lf 169328347856932) (lf 136353804124246) (lf 169328347856932) (lf 169328347856932)) (node (lf 729157) (lf 123159933796438) (lf 729157) (lf 729157)) (node (lf 17249018081) (lf 1103500669115629636) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 8781623039076013375510) (lf 12013756563)) (node (lf 69823350956091) (lf 1117012565899018284) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589619360) (lf 16442064904) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326247) (lf 936831191234035720) (lf 3326247) (lf 3326247))) (node (node (lf 10404224882845061103626) (lf 7896026202248525037592) (lf 1071964470836232228) (lf 10404224882845061103626)) (node (lf 15369543875) (lf 8486367065097252634678) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098570) (lf 1130491477466808342) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3490135) (lf 972886377069330440) (lf 3490135) (lf 3490135))) (node (node (lf 1324114368157466630) (lf 11543593004) (lf 7305793463174249873470) (lf 1324114368157466630)) (node (lf 15906463885) (lf 9150620990736868098106) (lf 15906463885) (lf 15906463885)) (node (lf 2056371) (lf 134704670638116) (lf 2056371) (lf 2056371)) (node (lf 131950455947275) (lf 5903633724897170210836) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 1400971) (lf 900819990092513334) (lf 693636812295585814) (lf 1400971)) (node (lf 11437512784544503480342) (lf 15301689444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 1117018066544164964) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 30238247673875) (lf 125351439925259) (lf 7969903251635556663322) (lf 30238247673875)) (node (lf 140200686117039) (lf 9150666019036560490540) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 134706147213320) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 909815090625380360) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 8855301930079440338968) (lf 972881979022753830) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 123159933534262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897103) (lf 1103500666028621846) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457383) (lf 666609713215078412) (lf 3457383) (lf 3457383))) (node (node (lf 1417261) (lf 139650057355316) (lf 8781623061066245931070) (lf 1417261)) (node (lf 6375989323) (lf 8855401031261475225664) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 138002668584998) (lf 7986798679) (lf 7986798679)) (node (lf 1143997877296545816) (lf 720657306655916052) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 765693303332323348) (lf 1597573)) (node (lf 130854635823274) (lf 131953878499386) (lf 8781623070961850581072) (lf 130854635823274)) (node (lf 15101206735) (lf 1144019866924957760) (lf 15101206735) (lf 15101206735)) (node (lf 2056411) (lf 138001460478000) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 1144016568389681159) (lf 972859988790001686) (lf 1433739)) (node (lf 1531963) (lf 7896026213243641315372) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293455) (lf 76969035268104) (lf 3293455) (lf 3293455))) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7674728328156437577760) (lf 7896026205551422750854)) (node (lf 12953575613) (lf 8412580087702768582708) (lf 12953575613) (lf 12953575613)) (node (lf 16040911075) (lf 1103500665357533196) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 93461709930504) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454617) (lf 123155503726616) (lf 1071975465952673830) (lf 123708011454617)) (node (lf 48933703852041) (lf 9150666024534118629430) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 137999447015456) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 972858889278455828) (lf 2483134469)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (node (lf 5839151171) (lf 1144037464077221960) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563509310) (lf 1103490773108179006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 7969876227838769135638) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 9371810775139363586092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418591) (lf 137998641561608) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 936830091722391560) (lf 3211553) (lf 3211553))) (node (node (lf 119307280507029) (lf 981879286967664664) (lf 118753161691172) (lf 119307280507029)) (node (lf 15235326147) (lf 9150666023434607001652) (lf 15235326147) (lf 15235326147)) (node (lf 1892553) (lf 1130507970007253012) (lf 1892553) (lf 1892553)) (node (lf 3342667) (lf 936853181466918920) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 9372026936926361485336) (lf 891820483057057840) (lf 15235113123)) (node (lf 1486230763019452426) (lf 1026940574290968634) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1666396739890462770) (lf 16442064932) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3506559) (lf 7453340366678639755276) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40133852209157) (lf 1026915279751708683) (lf 7674755343157132083220) (lf 40133852209157)) (node (lf 12685058227) (lf 15436824678) (lf 12685058227) (lf 12685058227)) (node (lf 1531272257321074708) (lf 9371981935014948159574) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248821441) (lf 1130534361507938372) (lf 17248821441) (lf 17248821441))) (node (node (lf 3556941843) (lf 15034171531) (lf 909811792090529818) (lf 3556941843)) (node (lf 34638576148511) (lf 8486529189186280128556) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 134703328296968) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 720660604922314760) (lf 3260715) (lf 3260715))) (node (node (lf 981871590588432522) (lf 9150404799263056248856) (lf 1071965570347876388) (lf 981871590588432522)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164155175485482) (lf 137998775926806) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3318163) (lf 972888576092618760) (lf 3318163) (lf 3318163))) (node (node (lf 58827831877675) (lf 100067638165556) (lf 8781532989073698357310) (lf 58827831877675)) (node (lf 15906414733) (lf 9150666026733141884986) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056518695862450) (lf 138004682096676) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 774702707851493400) (lf 675621311187435540) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 147335430619140) (lf 1026920777309929483) (lf 7231844335302459260950) (lf 147335430619140)) (node (lf 1107989974220161174) (lf 15435907174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 972895731106496662) (lf 1144040763820064870) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 1103500669920936016) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 1144039658134208523) (lf 87963480653856) (lf 47832447049751)) (node (lf 140200551866551) (lf 7084369478396991160372) (lf 140200551866551) (lf 140200551866551)) (node (lf 195719848542276) (lf 1103464381473275916) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408183) (lf 93461307228168) (lf 3408183) (lf 3408183))) (node (node (lf 10805829783) (lf 1008916277894905880) (lf 936856480001851430) (lf 10805829783)) (node (lf 127008023044291) (lf 1117012566570106934) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324303) (lf 1130491477735243802) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 7231790286609372577804) (lf 3457387) (lf 3457387))) (node (node (lf 26941055082509) (lf 117659958689846) (lf 891820484667686980) (lf 26941055082509)) (node (lf 7449862223) (lf 1026940574693621824) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 16845094950) (lf 16712130775) (lf 16712130775)) (node (lf 11543863340) (lf 7231844334202947633172) (lf 11543863340) (lf 11543863340)))))))
set_option maxRecDepth 524288 in
private def p38601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6630f8bd903be31ea654c6211a2632a2956c6270c4a385c0ee820f25594cc62b88c7ea55b172c2e9852d0c3e2b42682ce17263e172c2e9852d030e4a846ef8af10c3e4b6495693311a0a07ec5684d0580de34346808d05262a05a4958533187fe0ff47364e17a63e061c9508ddf265e37847078cd507fa4cc468780350e520e541cb8e131c2e4d0c05a9340a687343c6c292f9267e36829a0c187028613340d2533f82d24cf6048807f26771a5c3d7868ea6634cbc66a8e0f26620e541c88e1307b6382a99cc9d513de071453a53378ae22a125ecc6210c3a2f642b88bd28e5300d4339806503ae1a0c00986650e520dd297dc3f907fa398a33bc0910cee1a82339c6cd0daa199433986830e5e4bea998d32f263e172c2e9852d1bbe2bc46f08e0f19aa0ff499883d11c220cc41ba87290e5e199433986830daa019400281d6a66b19b4999c69b01214cc631286230b664ca2997c1870c421874996c219265709ec18953298c3e384c2d08c7ca5f74bec03253278f3e1caa992c6d50ebe1cba991c62119522f540ef8226a63f015c02c8df0a63b075c98cc1af03e94c560da81d6a627048497bc3230345344e0ef8bd495f30cc4235837a95e3377c98c8af102ce061c0c281811b0e01b49894af195f201cc6f28ddf263a4c7c7039321014a02b497b8af11a254bde0da931900ae187c30e92f703ae143428a8e2724c24c5471480910aa61a643348737190a0f142ba832b190215341c152f7a542361c98c805725ee1b42990c6210c3a4ae297bc66d0d364bdc048531f8c42187410c92b9a5720c3a98ec62100da01bc6c38e072456086498dc02b03e9344e98c805701221a6c33686d12556344c98952ab80ae18840ea92a5035e381c10c81f49a27188430e826725552be66ef93191bca015c96c8d13257601ac703931d26362be4048531d836a01ac02b861f0d321a6c334866d0db61b440eb85151c4e4984714855303c607f46e0531b80d6059c04853198c3e0fe41fe93179c5249847134af995f24c569508d8725ef05d471a52a180ea4a8257cc16715e34aa497b4aeb8c3a2bac578857b15f14c4e6d28dc119b24ba46b25311a4c239b2987cd8d24c2363a986c06100060402114c22901214c2e03e822326131a44983c7b10dd54c1620080aea5fb4bf404853038f3e1aa2611c61d1846306c2bd8c16a6031aa497fc79f0d354bf634e924d020108a634f82290de319cc37852fb800e0dd297cc06d00de3612979d2f325ea07e497bcd8702e2359297acd8502e23582979cd5b02e23602978c07325254bbe39b83c0a5db1ebc35252eb80aa4b3a974c05525cf00e4094929980c24a5e04892990d054a563c286b89b93372466683911b99377e6ef8e030362015c94a81f70c4e1894310861d252e059c71c820f04320c4c18792dd84ce0c5497052979c72377c70181b125ba01cc94a81f70c4e1894310820f043207d401592cb1b2e01b494b92e580ae188430e8091253e1a6c18a866d06161b4413381d4a57f4afc36652e382e20402970c22324b6075296fc7af0d994b7696c9294a5b71ec435a52d98c4e189410b52d78f5e1ca296ac0910d6a4b4e3d886988e771ae43c2873aa56f4adc34f52d18c4218740c08323061d4b3e04886970cca4b3635e8190a59706149155295a52a4aec70d8e3903f2377a964c0c9022d4b1e35592c58f0a1b4a961c10100c24b0635292bf8f5e1a0a351c7b10d4548b691687a1257b1edc3cb52bb8c424abe03b92aea5730a1418952b783aa4ad633986d4a5671ee43bdc7b30ef54ac636a80910ce61a7a950c6210c3e4a82957c21903e14ab6310861d04f64aae191830aa553188430f92a780ea0582046c08d254b06d40ea52a38c42187c0b052a181a2059294fc223253b024494dc6e925331ebc34b5297a5223a3a94ac61f139d4a4e0248088a523187c1fd83f70f2339bc9308e7c8cf719ec3c8528f8bd21a0431e528d881e0f82915c6210c3e1c1603a8164861b17a4915430b861a02a4185467f8cfe1c1293ad2750e0d19f633e87aaa51749ec340c6810f694a262f5860ea50f17a431f526da4da1c1a942c2312507184c940c25924ff1e8c37ac7b30de919e63d286790e3e0c62340c6810f42184a93ec5e90c251c6e340871aa4f717d431f52798e361bf63db86fca4ef1ed493ac7b70de549ce1178258a4e303f4139479b8f3616fa937c61d0bfa1912358c67d0d6149b63db87a08ea71edc3a946f78f4e1bda935c02b005a13e2934c1bf043607ba933c7b50f6e1e2a932c5f505b609c2931c2f30579498603c840706820f2a92fc0c901d14976113925b8d9a49663d786e88583188416482c0a4af188416052558c3a194c929c2cb0c69494604d80ab0349493e02e83830c0e0e02926c7850d55492e02e840724930e0c29085270bbd11fe303847f00ba101c1c1524780ba101c1c052458c36052c2584ae38ac615ac571444d819e1132921c5cd0bb212023acc7af0eb106b604a80a30351069e0d68097034d490630e862117b948fe2098729247b1ebc3a044838906173c23f523b89a218d291cc40300ba0ea419c8382a46f086c0f852358c221404919c7a30ecf1ecc3b352318baa171c917c56b0c6948b627085bea457184431e87a124531edc3da52278bda124c30952258bde184a911c2210b51488611b82d30549) (ReplayFast.packedGroup 6 0x240c2878d5f1ae249846b78d5b0a2a144e0fc92fe8a1f2bc411289451726240c0ee806f0b96188430e830b04ce189c312861f0ba601546cd92610a5a144c1078dbb03f2143c57445138c3e377c57889450c4218745c9830b04ce089448180551b3649840ee806f036a4a9436786690db6078c0fc8c350302373495483fd25e6144a6cdc06f1be606d495286cf0cd21b6c9a581e29207377c310861d1b36240c7088df300ee08640f881f5061e07dc0d78167030a4a72481c0550c42187418582671bbe187c2e985cb00f2498429692d9015a08641e58de11c1e00b41fe85152596240c0ec92f525614b6630f926100f2188430e85d50b960c3c05583cb090a00bc0fa93531bc1366e310861f0c3a35c46b08079043207d4187802f01560f2a5c9c945044a188430f861d1b362e4c6b88d6100f24d525c9cd9b128a08945788ddf0c42187c30e85d30b964b6403c92610a5a2e4c6f09355843207d401783cb050a02ac1894b938c3e498403c805526a20a141919355015a08641e58e0f1b4200b419583fd0a2a05ac9658b93136203f41bd872b25f24cd29aac61f24c201e4310861d0baa172c18980ab0796121401781f526a7383c70c851508d6317296cc6211c2237cc03b821903e207d496881f7005606bc6d792cb02d64a766c7806d25ca0ffc73c4d9b864630d268dc61f24c2346a61ac06f128a08946ef861f186a37cc6af8d9f24c22f641fe8df0986b2bc40378945044a377c30f8c3503f2356c6e88d9b24c205ac6e683fd0a2525166ef92d90aa64a744a283f900e22bc4289816702e230d40fc92a91b01308e30e8c15184615d460f53518c42187414a828b0615144e0da80570c421874972809103f21a5c34d86650cda1ba43689315254a144c133826906160c5414b828f045615d459e8cb504ae4d3e93f8610a5b34a746ef83f900e24b6495d934f1b4233540b592e91b794d3e310861d03024b44191809906160a2c0d1532d830a4aa296cc6270c4a083c96c807303ee4a744a28ddf07f201c45788621043207d4968802b035e4b2c972816b02e235fa94ec9451bbe0fe4038822515e2188494e8d6100ee08640f881f525a207dc01581af1aae4b2c6a9816925c94a7603886270c4a18740ee8553036a356c10781f925fe078c57a857515e71b6c983822695a707e46844a97806e01824a2cddf15e208945698de10aa6357c31386250c42187494e8d9f06460c2c145828d050633441078dbb03f22bd45798aaf128a2a5c2f4812504624a069408610a53b377c1128d5f07f201c45ecc16b19a24ba46dd4ad39abe0fe4038862100ee08640fa802b259636ec6c1817125a2367c9748cd0844b188430e8187265a0892473cdf30a2a398a112cad3030e4a846ef8af10c4a188c97c8bd9044a239c6f9850f0ade15ec94e85b307a20f346868ded03f60104113930901011a463d88690a53b187c30e8c889a434a74113450f95e2377c6908af1269a089c37486650a1d4d360fc8dba9a4318742d085751bee0f4496c8d0d03f62bd2473cddf030e4a84569822517b24be4578861f11ce4984690934b83f23742473cddf0a2a06d402b8af10c421874731934b15b2239a68dce6707a2346a56ccddf0c3e18742b7857b269a0f4496c8ad8a69b1894311861f0c3a16cc644534b9bbe145457881f91b994d2613392a4a68f187c6c18d8f0a2a49846c6422597b2061c95092f915e2377c2a982251b0630d463ac1f91b0130d60da80570c421874473c1e30db21b6c33286690dd21b3c952826706160c5411142259bbe2f640c38ad3044a4a8497c85531bfe0fe428686250c46187c30e8175190a15d464085b30a8a153463a8c3511ce37c491c834f1bd9239e30f88e706620f1439b866926871a64048450f8db2078c0d98dba844b377c5ec8553030e4a8497c8ad315e20b442879343044a07e430f861d190a15d4640854b0a8a320c63a8501250e4d169148764844b06d402b85530c4e1894310861d03c61b6436d86650cd21ba436792a504ce0c2c18a82250aea083c57a52bd8b7e4af43b2534395a6377c287851317b2154c1fc818725424be4578861f0c3a05d464285751902152c2a28c8318ea06d497281f924692f660c392a125f22b4c6ef8af10c42187c30e8de11b0a015c28a8e0f24c2384470c83f902ea024434b86990d361994334866d0dd21cdc3688bd903aa099c185831504564cbe2ba856f19092f6630f85151c1e498470883f926812b4e0c392a11bbe187c5ec926115a64cbc6f08e191b0a38441ff8e1902ea01c402b809100e2015c34c869b0cd219b439b86d103ae4d0600983bea5ff01bc02b81b5262a4bbe0f186cf1a271ec436d4ad39bbe2bc45ec81871a2634842a981dd0c4e189430f820f15a5348603781870c3e49849508d8f1be639e40ba81b507fe4b92689c06f0c3e498495081f903f6344c2d08d211b1e37cc73c817500ae4c541ff92b09c2f4bfc3684d218c3e154c47383f90aa634840378e170cda1b4498a8dba9c2f1a6c04881751b0134860378d211bfe3a0c02b931507b61b3c72d8669065e4bba689cd130aa6385a956c0572629385e30f8e170a7231ea70bc61f1901344e0fc861f24c23742682c073195302cc0444bd99bbe2bc431286230ba6172c2968e171a0a4ab40fc8bd9195216cc1e88d130aa63742689c61f18f5)) (q (ReplayFast.packedGroup 6 0x1e7c36881d9252616046cb4d5b9b7a39546ad817f1afd39566c18d890bae172c3108d5304fe09ac44d8b489ab7361c6de8d890c3e0c5c600496795ea0b84551489b8c3a226c16982e1183d226e30e8b9d05ae2d6238dc3190e361c1a1e0c2db169108f611e92410bae172c31083c112ce4a8444d8e1f1ab639545d54d5b8c4e188c9ac489b8c42226c313861f0c46356c9ae8baa9ab74a8492085d70b9618846ad8e5585b609fc5a44d5b83ee2e6c680ce09196707e46e249679b0e08f4310889b03ee259c04c8d8103f207fc6c28d0103e600740444c75885616ca4cbc22b0b3e164a4b3c621047a226c0fb81f118ea36124a8c59f0b290f0631092f3265a4d449688e5512ce35fc6a98129198908f611e92f30c3e4c849a892d11caa06146bf8d53198a04a44cb423d8782387c4a883c11b124a846b381f71736382411e87070f6e1bcc0fc934b1a7e02ec6ad8b0b8462095a4a8c3c112a2099c58581f7173638246e281f91c3d2e6e03a862117352c2e30e862125e606141894951846e099c1e0823d0e0e1edc37981f70c3a18846c492bb25e60c2c1898d85030e06046a98d7f26a20a3c6c38cc503f204a412b8950878307dc30e862126b60f0413382e105a6243c4858c1f161636140f981f1005602a46c1826b052a045c6a94b0b8c3a243c0fb862125422c2c5cdc1f303e200ac054922a961735841358de0878308f438387b70f420f0416b8b0a87834d6c16881f70c3a18844879353254236141e08b23835e07ca585c61d16160a141468c1f047e3072585c61d173a2d6414b8b9b047f17a4308423d847e0b449ad82ab047a08dc11883c125424d4c16b8b0b16460a0c5ac43c183ee187c30e86230c4a18846c2807703e607c401780ad04360f2c6c08d831b0e365c6c781ff00ae075403883f91a021b543af869f0e7a0f041978d8b07b636442d985a101220b8c659535ba6b64d7a9b0c0e31a514d7e6c081f91b0d4d6e16886270c3a188c9ad82e105a64d6460f535ba5420b449a982d726b54d76194816182fa05829add2a10c4e188c9ab8b5926b34d5419453578bae172c13f53538bae172c30e827f173908fe15382a9047e08dc1188d5b9ab633749968cc49ab7356c6c493531b4e4d560be92a8a6a74a846b3812926a54a860c192a0a6a74c8c02980610d061ebc36692a51bd14d2e03a932b8c3e188497a532380ea187c31080371a7e4bd606581629ab7014c037861d0c424bcc9968b0b061e059c0c381811aa636546bf812902021a9435587af0f0a1a0c34e809107f60fdc1f88d5b1b1d2c2e142828f16154bce10e81b8a5cb08dc17082a6a5b302c497852cb8c3a087420292878b5a16623dac7b70f6a4a1a95ccd850aa6363a94ec5250b394a4e30e8d9a9cef1014057450f87f60fdc2874e558c3a18840c3932a9b9b025c04e92929b9318743108dc89b7b36f40dc4dc986260a1c1874dbd843a18749908db18156366e2ce85390b31343e02d818704f6045a569c7af0db125164a28ad31a1d356e30f92611a3635bc01a8d378252018268bc61f1c2249847074d0980ee086431081f103ea07dc0d792e499db346c01a807e986b015c95281d90a2a383a5ecc09115e3385c9524ad98f3e1b4254bcd611a6e33540928100928b07fc0fd8dbc92271b04394c79f0d0d19b602b8a968cd3154c6f9450f9be649846f8422580aa024498081068373377c310861f0c3a08944a281b91be6357c03c926100aa37c41fe850f1bc201bc334830b04ce1ca46cf92d1015a0f2c01692cb1b0605c405f80910d3619b4354810708d637fa394c06f07fa2f62334c1b9128a37cc6ef82250a1e3784037861f24c237c41fe8d5f06462f646cf46658f6e1c1a287c0790c42187c30e821903ea00bc1e580ab257106e69a880570a1e25141128ddf15e2187c0dc92611ae2374467481b1007219a43948913044e088c2b7831503ae1b34332868300c204a40968daf1cee0604575491380ae188430e86e90dda199433686cd0d0e0754030826702520c2c1918dae8e53015c31286230c3a16cc73983f30b42089c37486ed0cca19b434b86cd0d0e075c0ea80610af603e448980908cd307dc0fc92bb1c2106e602b8945044a377c57886250c46174c2e5852d0cd22b646e88dcd199a0ff428a87290b6637542d08395188e19cc2a4854f03ae076464c8cad037209b491a4729999a373402b83d1079a34246e4872895b3377c11289450cd24d4402b81b115b233a447392fb1cc600e40eb86cd0ce619941ca83970d0639cc73b8061025236bc0c0832315d702d4574c4cd03552b666ef8af1044a251433485cb0ba614b49a8850f0c4a188c57485150ade15ec6728aeb0b66103c68d81ff15b12bae31386250c3a26fc0948dad25a208641078e0f03f22baa574c1b10b96174c296935100ae075c36686650d062ba4672803900c204a46d6818125a20c8c04c81a297270cec1f44ae99bbe0ff436686650dd21a3c5788ae917260f441e68cbb19c201ac0ff804101012e4e6ef8af10c4a188c2d98ced0b42089c99181f725763352574c6cd0cca1a3c34180790c3e00e43398061072a0e440948ae91b623954968833b015a0f2a574c3d1079a345c481c06b03fe0202334c0571ae2356c6618d6f03620ff428a81d70ce60e541c88d75079a35aa287c945044a377c578861f1726) (q (ReplayFast.packedGroup 6 0xfec1bd5359815602a405185cb0c3a1754286859d1c9e145472083b1070e120498cc4cd24894b16036816700a61efa6d7c7b30f331e642df4dad913202fc036816700a6187c0ea86d50ebe1a7c356810708d6390493093591c851aae11486a50152187431092d10616099c02980bf0d5636bc1fb806d02ce4ac498c46ab82ce02ac054809d0c3e188493083cb1b5a00bc23581f5020e368435592c525494da672592d11b694d6e11480f50bae172c168826b04fe4d6a4b3c9670da908a635280f50152175c2e58d9f25a209fc6f4822926bf187c30e862126b60b4c16d8bc8845337fc28780a910c6360c036816701560274029861d0c424d7c70185990b3e4da46f081f103ee08a46f2536b8c3e18743108b51180e0b845d35369815202ac30e935f1c0616642cf8dff0a1e37944318d8300da059c029934d04514d7e3528d9f1bfe02a49688de910c6360c30f861d0c4218e49af8de126cb0a845e4535f9bfe02a428788631b0601b40b3809d00a618840f881f7253e3792352d35f0d4a4d9405580a90c3a06e42ce85991bfe062c07a85cb0c46175496585250a6e37dc26c8df1090a11ac1ca8c26a6cb04a4029936526d61b04361879f0f0a1a1c368869d0dde01846e08035000a0004019805326d14dae094816703294da60b380ab012e02a404e861d044608ac04881d703ee167c2bb80890b3234929b3c14901d14d96094816712264bd602992f4a6c70a8417353618e521bb2352c61d0c420c54352826706164d7a44cc0a9013a18840d781b511314d7e0c580f510c60622995c1291757014c03346a58252218c0b380531756360c92086a50f5e1a0c6dd92f5807201826abc129258534ce286859c975704a40b392c290c702a404e861f0c42218c5d58dfe9a5b014c94c4bab97564cac6f04bab90c634b42878bab02fa367c094816700a601bc94c4d2d806e4d2c699450f8c3e143a5d8c31704552eae43192a11abd21d61c8837490c74a840c28bab1ace05f46ab8bb10bae172c13f814f02c2014c31386230652359418b887510c52eae5d8817d2542059c04e861f0c424b0c5d5812925ea34b298cc0a9013a188495281d5261b4c646d052c380a64c343af86d503aa003c00292c2a61b014c34586ad26194d761ff92909c2f385c0ec535b8c3e18743108b8105ae2d1269fcdaf24c236b238ac7850e292ec669f814f02c205f40c292a100a6189c30e86230c42355c6b3832926ae0c5c431888b05c222da431d2a102fa355c0c28d67062e35ec9918167015218743108091253e1a5c0fb87af17361ba46b0822b03be167c4318bb0a647187c1fb83fb1ae249846b74d3f82fa0614029826b2646369c09480610d061ebc34b86a51a7d4cae0fa802b02c534fe0c2817d1b4e04a4725816700a6187c9958d3f0176040c2358e4124c2390c038935987ee0242995c09d26554d5e70f826b1ac94d4e98186b6a5a7005404892d30ccd4d463af86e0a677365c1508e1aa65b032468747318e321cc2990c75f0d754bce99d8090a47b024491e8412a5df024420c923da47a1a5a951ce070542387a92cc90f06392eae0928baa9227244c0c75241817e040272ac06f03c1371616b83189b7b1ee4384c7b30e11356e3c286de975704bc6ab4b3d83c62abe03e86e112cf1d7c34a490f8f4a1c7a33bc6770e9124364f888a981c624ba44dc75f0ce1218e950861d015616646bd86391af919f633e874e8f4b1e9c3d247bf8d3e02423abcd892542359a3a5c7570ec61efa383c7b30e950f060918258847b08c412c41618c3e188411e8dbd10c61c1c95083c11ace01540b08da702d622a405480ab1c96226c70481f5005e0f2c6e28e4300e20fdc9748cdc9137187444d8e4f0b3a143497f8de891370ffc44d48a990c64a8a44dc06f01221a643d886db03c606d46f4416190c6187c3108160913307d470443c1a542189c31183c126ae4d6445443c18bae172c13f83150c420f02383cdbd0c4236243838899062a0f0644d83c12481226611e8dbd1b121c1c48686270c4a226410748ab8db2496411148999b7a362438388a9052a0a3c44c80a9014a187410d8d831b2e22ac59e89bb173a09ac6a9811701924d82454c621121d1c1e44c8dbd1b1208f41338d83050a0a0c14588a903ba086c6cb861d12ce1c1c4558c1e92cf365c45592408e0f187416b8b3d137608c415587070f6e1bcc485c0e304b122a602b8d8525f206d497792a4913336f46c486270c46360c454889906520a14485490f91362eaa486c61d0c42259c5574899847a218c4548285052a2262431c6270c4a01dc039821310c5242e30f817f1aa609ac5bd48998c3e22645bd48ab8c72365244cc8991b7a362411e86270c3a189431082e104d62bd448588aa913336f46c4823d0c4e18943108aaf11322d2413588ab9aa6045c01581f5041d22a66de8d89047a189c31286211ab622a46bf88ab24822abc5d582db16920a2c10b80b1034522ae4548d7f1ab636f472a805b1b06361c6c4823d1136099c02b861d11560b5c16a890f25e61b54366875f0f5e1a7c37482270b3e4c844868090a64318741f580af0b3202d46cb83f31b214bce02b862125e522ae02b86211156088c376879f0da24bce95281d526323612454cdbd1b06015c6c38d89047a1874310816d062e2eac4548c1f04464a7c17086ed07d6) (ReplayFast.packedGroup 6 0x3744739529d8c3a086c94e531d80a618846f88e0f00ee086c98e4db79c2237446db5369817e09ac11253658a2a36929adc1e7001e05429acc1fb26ad393e6ef8e4e9a7f014c7378d3f1cbd4d5e01a8080a66b15bc542532380a64a92988c7290db9496e115925b25494bee1f6805306624bea987c05325f70e541ba52c5a54a1b3433992b98f5e143437492b10b294a46310807703ea008c31386250c4201dc94881f0a56f11840908118a563167c115529ba56e0242948c0af0166085a943c62100ee086c0fa802f0c3e10241e54db780a636dc7394dd1880a187410d92869b6f0e546e88091007236da72dce8f08d635f26f6cd7d1c9e02fc15081568d431a8404847918c3e1e426edc0911b6f1a5c3d7868300c936d60298129020536860b092b91b2d367e2a983c49a7f00ec1c8806491330a84008815690c711ac112450fa5f639bc1fa8e7c84531a5c048418999da02420aac86302ce02ac05480530c3a08a40c3817f02aa16642cf81891b06367c6f48dff0a1e01b404886970f5e1ba45d88de4831302a40aa822902fe02740298621031222646da8e35062e36dc0d781b503ea386244cc0ab015218740aa859d0a1a218c0b3809d00a6187c3108899180e34340fa802f035e0f2c6d280711b1d343697c8d85036a3692603c61f07ee0fec9874899815602a430e81550b3a1434114817f02ce014c30f806d1132301c6d283f707f634fa603c0a9013a18840d781b526b1226603681890156187405481550b32167c0b38053180e2264048831719db4a6c1154c07815602a430e859d013a18841fb83fb116e0c5c6db81af036a07d468b48b78a4a389a44cc8631b0e01b40b380530cee02ac30e80a902aa16642cf859d0a4a16b47138e2d0eaf0e5420c4189815602a430e81550b3a143411481870312059c02987571132392c0368da510eb187c1fb83fb1c8649847204155845205fc0c3886302ce02a404e80530c4e188c31088751c06365c7278e8f252201b4048869b0f3e1b440aa8e1b03ea06bc0ea826726be0ca49b5415590c6365c036816700a64a4404886990f621ad4150815490eb08a40c388630c3e22dc6ff8e4b1b2a301c70c82a110ea0fe41fe8c23a62239e243acc071c3206d44318d9500da059c055809d00a6187c04886990d361ec43cf86db0e56079c2a98e7924c20f2c736832b0676145443a8e5a980f218c6ca806d02ce02ac05480a3013a014c30f862103ea00bc0d783cb1bb639e401c83f91b4a024428685150d2e39b43d78d0c916f08a40bf81870c4e187c30e8623065233b445b8c231b3e37a46f28639180d308e61186230c4e061c0bf83290152027430f861d0c4206bc0d8889903ea370431c8d6b9b42301e18b8c0698470ffc0b3805300da024434e87850eba1a6c3cf86d10d2e1ebc37486230c4e061c0bf83291b4a075428a8267184614341ff8167015602a4051809d0c4239047048e1f03ea07c401781f70712089c23085750991308e31c935f0c3e187460348b78c46189c114818702fe0ca41ff886302ce02a404e861d0c42360c6c48d7f1b0e361431c831703ea22dc0d78c2299db188c3138229030e05fc19483ff10c6059c0378ced1b0636246bf8d87036a0c5c6114d0d8d064b12676c3ff02ce014c03680910d361e7c36886990f621cdc35a86970f5e1a3c11481870156027430f8d6b07964ac419d840f07a234349918cec9a1b01b46f68d0d007601fa991c053261b145498a52b1845205fc31184d90c3e061c1ff816700a601b404886990f621ad439b8d6b24c21a5c3d787410c3a1884958863905422f32958ce471c8236b61ca84129ad701b41ff81671abe390c2a98d6a9abf187c30e86210c724d92355c553178508a60c4886302ce02a404e80530c42354c6af8d7b00da08a499186ab1ac207d40178dad1afa369405580a30b96175428685151ade0e241c183b3090136b60c488631aa635ec05580a91abe4c8c114806d02ce014c30e8dac8d5706246bd93231abe08a44318d5300da059c05580a900a618743558d7d1b5b16746d3c50d1b4b4ac40eb46ab8312357c6bd932310c6354c036816700a61aac6b8855301221a643d886b50e6e35ae1e2801102a51aae4318d5300da059c055809d00a6187c93083cb1ade0cac19d85151ad60e441ba86a5a66a1caa114c0a9013a18840d781b503ea35820c4c5d70b9603d411486ab0d4a0b4413f82d101ea218c0c4826b0c3e4dac0cc8b769a03369c0ec46a590c636946c486a5045203d405493690d5634046d64c2380a6024434b869b0f5e1e7c37486d10456075c2cf856f0a1a308a680c8631b1201b444c816701520274029862126ae36dc72783ff253e07dc0f88d009b6f02ac054861d0b3a1664286859f03ae369e92d822a9b4b02a435286ab04524b4405580a9013a014c30e86211b4a369c6db859d0b3214342cf822b0dda1e7c36881d7262a4c329acc1f51b41369e2b681b88d571a9443180a926b61aac6c492d11afd1aae05486a526b64da418a82290d5622640368167015602a405180530c3e18746d38e4707e2024434b86990d361ebc3d8879f0d061cdc36881d70a1a167472785151c82498472183bf0656001c962c383071601926d3cda7113203d4029935903ae1b543af872f26da390c1fb92c4a6db02ac04e861f24c20f2c720832b08d6)))) (q (q (ReplayFast.packedGroup 6 0x1dc2868d211b4a07dc5914799818a01b402980910d2e1ebc3748555081e188c31285b30c3e187431087990b4232245e288b785ae08aa3ccc0c500da014c04886970f5e1a0c20a840f0c4618942d985550f32017445b87911c0634cc032838b073e0e6c7458e5f06720e046b3c46108ee4da46be4d3380da014c04886990f621cdc00383be95e3187c7278e411c12168493092aa916f4e0c30f8415018a103c31186250b6615543cc9261015a028403680530c4222dc7278e430b423204690855303ee07c470448b7818a103c31186250b6602b4050862115e207d40f881af03ee32cc70188b71bfd32ce036805301221a6c3cf86d1253e0754133935e95e301b402980910d321ec439b86b5081e188c31280c50b66105435588b70f22226470d48b78c3e18742d0863919111e662e985cb1cde14b495c4555818a387c71c8e3502e601b402980910d3a1e143ae80c78c721312062c415018a031c45b81550c3a188410e831304ce01b4029840b1be239b40ba8d0901222bc470740c79c4e102c45b40c5a70610542aa879900da014c30e80c51c8237a494e8e09036a369c2c9859f19663482062c4150ada01b4029861f0c3a188404886990f621ad469982a117862f240ab800f018e03146b38bc109ce17c428c8daf0ee5359e2928da71be134ce0368053082a1554048869b0f3e1b443cc88e71c1e4b1402e852507160e6c1c183391c15239e30e821b253a1674286931c8f3301b4029861d0c420284056840b270637c472080910d2e1a6c3d7879f0dd21b443cc850d0b2a167c690822b03ee4d7c0f88267254a383a3cccdf100a64c5498e45558ada01b4029861f0c3a188470f8e2702e64984205929d1c52381c9518de5036a2f0c5e48da7012215545e086990be21ec428c86b50ee6055c3d980c7018a1e6220ac40f0c3e174c2e5861d0c4618941b08d330b6610546ef852d257237046f285150e574cc463d4415881e188c3128d330b6610541b0806d00a6174c2e5852d0e5602440b98e4f2572387a395c3610b96174c296840f0c4618942d983950d2e1a6c3d7879f0d061cac36888e71ace4ae472d805b1cf14ae62d08dc09cf311840aa80531c06396c0328067000a04840ea82670239359e1b085cb0ba614b430f861d1c3e379471c8e350c72145463f4d33882a0e5430f861d0ada34cc168821d0b32167429b853518720c3461b4d33a70610541ca806d02aa014c30e8d3301221a5c34c869b0f5e1ec43cf86830d6a1cac3688e79054237a49be92a500ca019c2868267000e04842ce8373014a118407e811d1acd4ade036805301221a6c3cf872b0d321ec435a86970f5e1a0c0ee81550c3e1884951889302ae02e40088003017e0dcc03192b71ac934ce95c8415072a01b4029861d01224b14943821b1a664c3a962c06d00a6024434d879f0da21a643d886b50d2e1ebc37486830c3a3784704937d00ca143400180050b26055c0ea859f05a608aa95cce07250e086c9c752ab9c86154c6404e7980da014c9c34d5f866239e220ac39506c2103c2e985cb0c46189495c85b30a5a10540b98e4f1b8216846af8e1e9b83187c30e8c89190215ec63e4d5f80a6379495585150ce5105695c81b9257210540ee83951abe37046ff4d5f83ba37046f48d5f1c053706036805301221a643d886b50d2e1ebc341814f26fa019428a80031c9e4cec0ab44158c4a189c05680a10c42103c95c92c503e2085c1b0806d00a6024434b87af0d061d046e0840d072a0d841ea84150b4234fa962c3610b96174c29686230c4a16cc9948e1a9b8337946e08e3903624d9295cc0ad072a0554029861d0c424ae40ba93831bfe38d41878313062a099c99192c51c314c8e05680a10c4207d40f892e1835e07dc97052b9a572055430e80ad0c424e441898267081201b402980910d361e7c3689393264637ca9c9c06d271b014c048869b0f3e1cac34b87af0e820e5430e92fb0a1a4e3295cd39100da4ae24a8c50d12a14ae605680a10c420e540aa861d061e0c5495c81f103ee014c048869b0f3e1b4494f92ab82aa187405686210626099c05092ab1bc94ae6029861d1c0e3784048937d25721a5a9c8c409015a4e3e1ca806d00a618740488697261e1ebc2868741271b16542cf8414a6f3399c9bc938d271e357c355538f9c8e100c720538d9cce3a142018e6ea6f3384c2018e0e9ccf10142058e669d0710147414e7981224de434c46ab8c3e18847368e191d1e498415086ab1cf14e2e039807907c94e2619883bea70f055c0018064a70b0134075538382e605d4725530f8d361e7c39586990f621ad497d930f26ee390a9bfc3ef26fd385e70b80909bf718e49bd8c7f08c60dac6fd83b91871226644c83bea7031ec439b48e780a60e54473537f8c3e0fc41f68c22a6fb014c04886970f5e1a0c03280051b494dee31c84c891cf0d841b9837906560cc49ba88e71cf94de63d88737077d4dde0b9806d00220cc40ab82a11b6d34060489301020522de0aa80530c3a188410e830f062616642ce831504ce167c2868525116e34046f8536f81221a5c34d87af0f3e1a0c395936f06e54dd630f937380f20f2a9b8c74108254ca67038de10a2a4ca26d3c0531b4d4da60b9806d26d14dbe0038064a6cb014c9b2536d84d64b0a739ce731cc6383c1f68dd11ccd39ce1fa83ef1c22) (ReplayFast.packedGroup 6 0x1e446d2472b8eae1cac0aa92a911d91e666b787991a8923b60628d8f1b0603146c6929d1b0a06d40b080711b0e014c30f861d0c421e446ca8c071b4e265c2c9859f1a42077c5e44757916e1d5a3ccc26b024a4b0a3abc72b018a363c0628d832526086c6c281b507ea01c4029861d0f2202446d286970a1a1ebc2c987410b3e16b43ab8d908e5703140aa80530c3e188405083eb08161e4447692a102ca032c3958e631ade35140388037024a4a62395c621015a028430f815511da059401581f5019602e495080c50f2210141f580530f3201bc04886970f5e1a0c5d3872b1be635c454b8d48974f37dc6ba8d4d152f0494336472b87d603143c880ad0e5523b60628791080a102c1f580ad1b1e36443958d8c91cf03146d0479987d602b405080530f3237846b0807104d602449808a96916f05549544893824a018243ad2d70d051e6606281550c3e18846c78e11263605923c8c17702f635ec9508d948e5701c49c6421f8282068a062c21f018a06e2355c05324b50316062821f0c3a0fac10e8d9a8d3f0c5c5d3421f818a087c43a8e4a843f087c15086210c3e2852334c1a309ad10569af936a843f031410f935d1d1e0ff41fc861f1845087e06280c7043e345c1fb8e18843f0fec70c40c787d64a1c94e8e72818b031c06281b88313014c99140c58c3a031c10e80c502aa188420a821f1bee10142cc859f061e0c5403680531bfe05d40c4421f882a087c0aa861d018e188410e831304ce0c3c18a80c500da014c95286d50d9a1d7c3d7869f0dd2024411581750b3e3a0c2cc421f818e087420a80c52596055430e86210626099c187831500a6384c03b92bb03ea4b846fb40c7818a4e0c20a806d00a6187c47380910d2e1a6434d87af0f621e7c34186e90d6a1b6c39b86d10e56031c10f8e471c8237a472792611c864c546cf850d065e48e471e421f818a4e0c036861f0c420a845e18157001e07840fd8d1b043e19a4701421fa70601b41508157000602e4310861f112618745e4815500a64a9498a806104ce22dc09081171bd9031e39580c5270601b402980910d321ec439b861f018e391c7208de924c2390c10f92391c7a0cbc1df421f81221a643d887370a1a4d046d240c7a70601b402988e701221a743c2875d043e380c0638dfe843f1cac062938300da014c47380910d2e1ebc37484150c3e18743108bc1043e01dc3cc8af1014a02b428686ab0f2222dc642856f191234842a681f7070600bc0f948b78c3e18842bd8575116e2f0a3c8c69d0f0a1d740638e6c8d5701b402980910d2e1ebc34187911cde34cc91c80651cbe0e2c1ce83871ace3a2a10fc72b11ce105406281550c4e187c30e8623043e386c707937900ba1aac31c88ed015e02d41948d6a9783187c30e86230c4a384c2d98e8515e214349978dc095e301dc04886970f5e1ba43108e171b4a099c0d7935f03e622560fb82228f3301dc20a86210f311cae062938300da014c47380910d361e7c36886990f621b6c35a86970f5e1a0c20a836115e21cac44a82a11bd24c3472748958b96174c296806d0c3e18743108bc3179222540ab8bc1001e02f42bd81e11aa234fc0fb81fb009a32a4692472b8b96239c2e983610a5a4e0c20a806d00a6187c30e86210e5637a47048e4f00ee145463d8da518fe06bc2b88b2383e607dc690472b818a239c57885cb0ba60d84296938300da014c048869d0f0a1d7430f861d0e56380c6fd8dfe8e57239c2e585d306c214b49c1806d00a6024434d879f0da21a5c3d786e9082a188459180770e56167c690822b03ee4d7c0f98267035e0752395c5cb0ba60d84296861f0c3a30d428a872b1b8130d60628af106c201b402980910d321ec439b86970f5e1a0c69f83cd271239f2591c3610c3e18743108e1b186a14545e082e118fd1e660fa879903e12bc62e585d306c214b430f861d0c4618946fb85b31d0a14543958c7c91cf03149c1806d0c3a2c8c73388e715e232cc6f481b51b4e34ea659c06d00a6024434c87b10db61ad40628e67082a187c30e862105422f240ab800f03c207e46dd899780a6024434d879f0da21a5c3d786e90c3a4a946d382db132d2bc6062938300da014c47380910d361e7c36886970f5e1ba45918e67082a18746fb8e47036a4a946d382670b264d7c95848e795e203149c18b231cce01b402980910d361e7c36888e71a2e37842d6806d00a6024434c87b10e6e0314733861d0b264d046d34b23964632cc20a806d00a6024434c87b10d6a1b6c6b28de90542055c007934d03c1359634d879f0da21014029861d262a143469dc5ad0b2532ce20a80c51bee391c0da8173196607e46ea4b23882a01b40298af1080a3744704817301224b1434c83910f62382c35a8737079a4ddc1df8db695e3105406286211bee384c7238077043607d40f881730f3306bc0fb8cb2882b10540dc8415018a4b2c716441580da014c70f8173082a024434e87850eba387c71c8173018e38d220ac0c51c5a101470f817300da014c04886990f621ad439b87991c4e105494e88991c0d1e6670f8173018a38b40368dd11c0e4a8c95b8157072e0e4405c80bd017e38c47118d3b1aca04fc9c240c5a6fe03122aac2a104d62d1220ac61f262d031606281b9270603142aa840f0c4618942d9841500da014c31087991c9e37a457885a12572)) (q (ReplayFast.packedGroup 6 0x45c00d802d0172034c06482c3152e3fcc611817b21f1308e7728037036a01bc02d8c2318fb078c63dc1f921bd30d61ee923a984706d402b806f0dba1b6c3cf87b10cd61a1c3688699002a019498a809106ca0e2c28683eb070643c2603c0b100e602240d1856b162b0b2c1074a97816201cc1508089034a068c2b5865f059618d42f28d4711522c52449c06721c205040bf80b100b6045c449817f152d224e0588893112b006c150806f00e6079c36d87b101121bac44a4bc9859a2f0e2b5820e9783078c36d87b10dd62bc25d3c1fb16452dee05c889a964701bc15081e70dc21d7c34a889b000601f2578c31704452ba60fd81e30db61ec43758223152f0c540d1489b80de05cc150889a8d6b01bc36186bf0f0a1ec436f86b526b522de98386da8f23197c165922e8d7315ac1f040678f221ae48ba91bb21d2468c79e90b302e206d40368057152e446c094873f25fe078c28686dd0db61e7c3d886870d321bac03080670122089c01d8369116d2abe0aa83f10d2e1ebc35e8741032a088420b4a9782e206d4036805701622a5c090812d024a47ac82292f103ee47b40f186db0f621a643758155044647a418a84cd034d2a5e0da806d0e7e078c36e879f0d0e4bd48a5473f83f2452a35cc7910e7e45b478b90e1213601bc1508173017e1ae40a848ed80de079c449c1b322791ae602982a100de1adc35c879f0f0a1a1c36f81e703ca00140fb88931a6e443a449c05325b2224c81346a9817e05cc150806f02ae014c03786b70d721e7c3c286a90dbe49040f28129024a07dc88792d9204d1cfe3c880570e7e09ac83990ad1daa42940368173054206d40f386dd0dc21e7c3af86870d921aec47649978b5a2546266843491db01b40ab80b9000602f40308fe5024201240748253212207e40e448e7854207ec0f286e10ebe1a549ab47918f22239a1b6c32b06da118428683eb11d747141c4c05d0711239e8ba91bb21d2468c79e8fbf00da06d401a88e583f62cf245bc41123b2478491c91e88f231e4439f489b82ae1e640f347918f22438413590728f2301b40b9879122e245b484d8fb3054202fc0fd889982ae07943cccd5b0d711e46036826b215a3b548528f99054206d401a81fb155e079a38bc75f0e2d1d5e02b817326c61c4c95246d5a6421b52389c6d10f3e1c4a39fc4b916f51cde38c873e8d571ebc35940c5818a1aac395c08d19d11b3600a889b0da91aae0468cdd26aa01c4950808d19b2330c664805502ee0c5c9a58cbf024633d41fb80910d2e1ebc35e81948d3f02ec09181008d37135c21a44c582fe02ba20ac33906bd0f2e03b9236818b03140468cc4818b03140f041f1843616720f0c08d19b9058604885a119d903160468ce9018a02340b08cf507f205cc31c806d0c3e187447581d781221a743c2875d098905860468cf8818f015c0eb40c5818e031410d861d1b61031e3128627018a01dc10d862103e207d410b81610162008c0ee817300da031c057840b263e1554310821b00ee07c40fb808d0c3a334457889511a4105860628077043618840f881f703ba031c0b9806d0aaa02346688cc900ae0c5c94f40c5818a02ac30e80a91b35031604680c519d105561f88090818b0f2c062855502e601b40468cd102c233d402b81b507ee05540a087b10d9e1c440f093490829078602d82a102e601b4046831526c6099c08b80b902ae1ae43c286df03c115560468cd88a1f1a7404843cb8c46189c194808d0c3e188466a8cd919920a8434f41e183c207e46664189894a136a040d2f3010105964fc82db142105862eb85cb04fe023430f862119a2330c2aa8cdc82ab1cdc35a808d11323372062ccd5011b22dc046807902c203140aa861f0c3a18846c18d8702ca361410c830f062607d418a8267005e06241e54165818a361c6c1808d02c206e40b081550c3a188410e8409061e0c4c2cc831504ce167c355408d916e0584062815500a618743108d831b0e023403b92bb043207d40fb830f062606bc96e408d818a363c0b2816102aa187431088e71b0a08741878313062a099c355808d0b3e1b542cc85950ebe1014205850d0e5e364497d8d8c82cb05940b0850f0371059645b80c51b0e363c6c1816507ee36520b2c0c51b1e01c40b0815500a6187431080911a121a6c4738d850f3e08743689349062505860628161116e36220b0c0c50f22187c0b0926100f203140aa86210d9a36346f892a102ca032c3cc46cd82c222dc28783bd018a014c6cb8d83268e0ff468686cd26ea0cec6c5839126fa19cc00581d68d9b03146cb83fd077a4d1c6c1861f24c2172c2e9852d11ca1d5a287c61f24c203140aa80530c3a10249439375005a0cec9158d8b1b1a360c97c8d8500760e4403286830f5e1a5c3668091262a0fbc2868d3b1b210586395850f116e03146cb88e71b0e363c6c68d8300e20fe43c88077018a0584029862101221a5c34d869d0f5e1e7c3c286830dd21b443ae88ed1aa609ac70b81d50ade06bc59148ed80ee03140aa86211b2a18e4476802b019207cc0fa8d2903ee026433682270446048409781310b420c546bf8d9315d23642476c0c511da4bd46c048ed818a05546ca805d0242046423084c68a1f1cac45b83610a1e03146cb8d8f1b061e4428a8071018a014c6d281b11b011d5e03b80c500a6188405681f5035e) (q (ReplayFast.packedGroup 6 0x301a019c0610066301a3dbd1a302e601b413390a5017e4b0c09081252066012460391b501562254016824b04fe18243058389235a0fec431473f83ca03140338267036a1edc5e086cf1a261cfc0f148ed88ee0e023dbc267036a2f043678d1303ce078c1508c7a8e2b46ec87291a1054206d4388c1e70dba1b7e56c81d48d534c941ba41e5a1c245d48b6917105421aa47d981fb03ca4d4434a87851e2d1aa6870917502e645b41509171018a019c1338f170d52443c18b82e718461c42354d0e10d52426c0a090e10d52426c0bf8173054202c40d188ed062a1b7c38a82e68f6705d497547b180d64c2a040c06b01011ebe02b8da48f4f015c70b479f80ba4922339c0590ce51e760b592e888ff11fc240479b8682492a3cbc3ff26f51e4e1fb8af88d3f05ac34f478982d636d23c3c16b1aad1e1603593568eeb1884931406580a60192030c05300c1018e029806283ab015c0ea41e380de078a0a9c06d02a5055e036815686ef01641bb437580b20dd203ec06b00f90dce02c837286f701641bd437980b20de20edc05703b5076602b81d8820f0154083410380aa040a082c0550209040602a8100877f01c41df43c380e20f0a03fc06b00fd020e035808283cf01bc0f343c580e20f120f2c06f03c91da63d3879a8ec71e9c3ba47558f4e1d52380c7a70e011c963d387688dcb1ecc372466b8f3e19aa364c79f0d9108a63d782288cc71ebc33147238e4a1c8a387c7250e1d1bee39286fa8e9f1d8c3a747358ec61cd23bfc7930efd1dde3c987768e671e4c399476b8f261daa33ac7b70ce91de63db87788ee31edc3b847198e321e223b0c7190ec11d2638c87488ebf1d7c3c346cb8ebe1b2a3aec7850eb91b0e3c286c28ccf1ec433347278f621c9a363c7b10d8d16fe3ce85be8ceb1e5c2df40158cea0052338c671002919be33780148cd719ac00a46678cce0052331c66300291b8602986e098fb014c0b4812f006e1b825e0c05725492ec605f805525c52e9e03b926895c7159c57142658bca09920fac07703e907b603b81ec83df01dc0f741f380ee07ca325c61d0c95192630e86488c8b187432242bd8c420af2321c61d0c85191e30e8646896f187c25b44b98c3e12e225ac61f09690e0e02e8382822f016c08b411d80b6047208fc05b023d022603980888237016c08d411980b60462285c5e30a150b0e31082c2857f188415f42bb8c420aea0afc07502bd057603a815c82c701d40b144bb8c3e12ea1c2c05d07090e1e02e8386870301741c04b7b827a4cb259ec341248d2c8e0468cf09227023467248ab811a338244dc08d19911b6e0468cc28d77023465f4699811a32ea343c3dd0c69054632886348123087473b406780ce05448ba91bb0d76446c8748169234601b479e88e5208a04f404841559156078a048c0c900b6046c8f6873f036a015c0f192ff0dba1b6c286879f0f621a1c34c809102aa0fec8f491e1247211dc8ec889b23d523960b4812f0cda1b46343879f0d82064235dd1a3036a43a403691bb027641146428fbf03f600f459e42e98ace18d20a8c06702a20ba4872917123423ef40da8b2303fa451a34ec05b02fe1aea174c2e90d3a43847cf90e321b601ac0fd81b517811a76036869d0da23c947dc9115006a0c5c985889383fe4512370c91300c11b4602b817300da016c15081b50da22dec0f3811b0dba1b6c370879f0f621d7c34386990d2a224c048806d11ca4d647d28fd302660fec7e888e788ee3f1a472c05725ea018444cc0351f59224e5d38ea48d3b01b48b68f1711ce3eca174c2e921c605048b68f25027640cc0bf805b023a1a74359c1b122891a7602b817300da00dc05e869d026246cc23b91ad236a1a5e1fd80911b4a1a5c34c87af0f621a0c333806506ca005234ec17300da02f435942e9827601bc1748ff321c23b947cf8037036a2392174c13b02fe016c0b982a105d21a7435dc141022d1a760da8b7a85d301bc7d9902703f602f444c413b82fe016c09d92c882a3019c17490e522e246840368173054206d40f386e10ebe1aec0a8903b027a054481d80c900b62ec20a8c06d017a0542174c06705d2438c8b68f2500da05cc02b8c85222a0c5c6449033027a032402d811b0d3a04cc8d98c7d0072451234ed1b5062e065436086c30f3e1e14343869d00c2055401d8892991304bc489866c990b05040bf805b022e006c6034c7d88ee46b48da83fb01221a5c3d7868300ca0e541c88893a3620f6c8d446b38cda1a0c3d786b302a51b9e10386d98df21ad63c986e685d3019c44982e90d6a1b4477290db0db204f47f946d1836a01bc15086d103ce1b6c3d886bf027a05cc0909003152f0c5c0ca46b59e2e4384887817305420c5c35a813d204d0ba602d8a9705d23b9486d86d91fe603245d8c1170192225602480e91b9a098c5e146d9836a01bc097866d0d061ebc36c8c7c85d31b4444a82e8913700ec1ce8064912b032402480ea8da306d405e889a85d301bc0da82a103ce1b6c3d887110dd61a6436e879f0da205cc02b805b20060c5c048931517620ba41f5850d0b3e15dc31b90650b3602640548895022d2a5e037805b1e2e4384887817305420c5c35a90270192046c8ca8a9718471ec436d88ec952f014c34c86bf01220fec8c3819508ee04cc8c946b5825e1ad40c7489380ce224c0a0817f00b6) (ReplayFast.packedGroup 6 0x41543418731072a019400383728f6300cc0cd8d1721b51cfe44a90e08d370fc48e8425587e246d20aac19b112a05540598f5d02d21a6a0aac033112a066c12a816902aa04840a48f5f16f63b5405f8049197606d40f186dd260633720aac033112a066c12a8b7b1daa01240b481b500ae01bc0aa812b1ebe2ba434d8f5d16f63b5405f8f0707d606d402b806f03f24bfc0f1850d0dba3d841fd8f5324720ebc7a48383008e0cac335469b836a015c03788990f7e4d4439f4155806622540cd825500ae06d40b487b1198a22647ae83eb0092062c037808903ee15ac0aa8af3041e0c542cf862d04c60a742a7861b0d353316024806f15d31efc9a88d2491cf417c1f8906291330fc47b047b184ce09ec6628ed48e7f33840f146978e7e0c2212acebd017a0954783421186720e220cdc895036a084434b819b1a6e3e920cdc6970422225401981810f62026405a88990242066c6998683028e2ba244cc8e7113134de0fd81e326a21a543c248e791ce06041918b7b1a661a3c69b8181036a015c0378fcf1f3205c46a2829f0612099c5e092b51a7e1efa6a2c06f03ce344c9a18d3f87e23f4a473c181064634cc3418d3f1f063f3c01b8125026201947cc8fd1072a09ec473811c9a7f1a3c69bc1fb0f0922666688181064634cc341889900c134ce0da92df15a6346e0ea81e704ce0a7c1844ae98cda018401a8f828f631a5c108889500661ec40a38ae8999b07ec01a8ccc95d306040da8ae91a3606040da805700de0c8c5bd81ab1f3205c40968fd1099a3f3c7e983f10f7e143c95a93510eba07540f3826701fa0a7c694c4c70c6e0c2a68dc1b503022ba4661ccd11f591ec634b8211112a1ec409081b500ae01bc0a0814b198607ec7c18f991fa202f401b866d02e21a0c11492ed25be198c1f58103255a0cac23084670a1a0e247e34cc3836a4bfc0f1850d0dba1ca468d4ae980de2ba23d8cd1700651a5e1088895036a01bc01987b11a521a5c8018d33016644b45bd908302e234dc0da805700de078c6898cc3268534ce3d8803300de22540da82111a521a5c801812116f6420c0968d33225d34ee1dc84b09a6701240da8d3304ce2f043678d131a4934de0fc91029a6701240da806f011207dc2b58155041e0c54166861b05391a5e0908057017a00dc0928131210644bc13d8187023a11dc892913102ea1a5a694c7b1042233448814cf982ae1e640f34cc387e244c23d8c211112a00cc67c8cc30f6110ee21d80e69a4b32ec0f14d1b8cda2eac68d9061073e0e5c82f923920a9330e66880b1036a015c03781470282330c80a909103ee02f4336803702e2022434186630452007c02592ed25be0fac8a98103255a0cb4230850d0712456268dc66d00c200ec8254cd183f2334268bc18125ed34362f285e1053934260da805700de330c0fc9015017a19b401b86830d0a4b7c56986630d46075495681e709d2039c2fc82a308772c2c21d86750de5330e0da8cd103c6405436e87290cd908461088ea503f6330c78342119dee08440198cf9816206049894cf586160c24301873f843a190a108c8950e7e084477b4cf1830e33b60648116842306d402b806f1d4a07ec97f81e30a1a1b749a8930315b21a540ea8267042204ec76a8171017e040c3df846106e20fac7a9838906560ce433880411e9108467528ebd007a01f2106c2110c66083239fc89500661cfc77b81b500de060405892d903ee055418a8ce9828e068a39fc73f1ded2bce57981e284ab06d40fc92ff04aa078a39fc8950e7e00ca672c339075a0d7a39fcebd0e7e33860fc8f068e7f0c8c05e81b503c61b74981873f0282052c76a8f5f02e2337608184651ec109560da86dd15b207542fc86c926a2015c0378254998b2f049638bb084ab010c33881c9039a13a412a834d09fe10ec95e4c89853e0c5418448959912443c0198f17112a3ecc0fd803500fa1a4c3948cc500c2409c0948b7b213533660028cd58e520182659c0370dc12256662902716f6426c44a81f922792256094805302d201bc44a80050076078c8be86dd1a261ca437593431756089c2088cb2912b05a409480bf112933460d98039199b078c9888060998b05a409780bd006e225644a8060991332247d98cc5227933269608060998b07ec661c03f036632fe0f193510d2a01f219fc72306350cf619f833d0bbd32ee0fb808899670f6c8c84c899e2e00cc0c08c89204e32a60a38862991302f401b87b1024205040a580612136464c341817125da040c23291948f630c8c39fc0b10302068a388c65103cb180c32140678d921b72019c0c500ce079401990e5234246ec0da82a104ce1c42359c03f03fe1ec2019c0c500ce079439f80331f721acc7924c85a52e19b2359c6b3228a00d463dc6cf0d22240a359c2670d6530d63428c238d2201fa603c47715f30ecc1c3471588c20e1a019c1e5018a019c13380330e291ede0948bb08067079406280670e7e438c8d18f2500da05cc0199115062e31f481982670092468c02b91b50f6e1ace35981d48f6f4ad496f87bf0dd20fc457891b103ee3412019c7b702821edc0bf91a302e601b41338863206602f4359803291db19b444ac6830d56054a1b1cc35086900ce0bf8863206600dc02b81d50d9e4ad434587bf07d600cc09880650cce46cc1c5832b06c623b48d648638092))))) (q (q (q (ReplayFast.packedGroup 6 0x485c1f7920c99c314a429585de99bb02a40d14cd18c0a190a662c27904fa0d0e1a283430bbd330e3988372997f4afc0634ca988060e0a642c465020530d62c5864295e706c497a8aafa57e0752472c3ad0705226623b88ec912b016c0c380ae9127180c38ac6510c8d1afe97692cc8d2b06d4037805726661efc56c93511a35131602d84c48877137c281436d806a018219ec61b09610bc617880ae8547158c31a40678366078c03381cc84ab0cb41b94091830e016c048419b832201fc34886be82ab0cf41af4083a4360ffc90c403380660554041917121ca46847de806d04aa445c0b48f310e2a00d40cd903b16f60db4856419b8e2a066a12ad1a121ca01b47de83231e6200d412a903b16f6051c8568171017e226409691cf030206d402b81a70346133404c809b239a474469983f10d064ccc3d780650cd614341c5836506560e0c8e24255864606040da806d00ae02f40cd8121026204948e790ad04f60474230847723a247140ba83fb19f2143c14f875d1a51087e31b84c6833702f401a81b500da015c03086830d0a4b7c56986630d462f0495681e303ce17e427481fd054610ea041c1550066087c0cd808321c63e7c0da81fb03c61b7439482551fe62dec8398ee5006a04a40304255807a0952041c0830d2a3ee439f812f025240cc5bd90a48e7f00d461a80608d3708c41524695836a34dc4728f8316f63e640948cc281073c940da8ea503f6078c9a88695010509560fd8cbe8337087c0aa819b21c63e7c0da81fb03c64d4434a87851dc9066e10f805702aa00cc036819b1f7244540c08f25006a1cfc0908255214a09ec5bd811d206604c48d98477236a46b40ba83fb04521a3c34d425582420c8c0c0806d02e20494096903323662bac7dc803523620954114868300ca0e2c1cd8395235246b4026833906be159c1f2473f9e4a00d403086850d221a6e449807c843f438444a916c82ab00cc0aa917121ca4684798821f222e1c5434d873f239923b6201838091d7095c37a871d06311cfe38a81690e7e018434186ab113242b45bd903b11cf02f40a9489980da0db605f836c8e7f00ec44c436d836a015c030868325da4b7c114866302060db49564715825e04a481d8b7b21591a6e0b48715215a2dec81d803702d201b434d4715817e01b438a8039228d1c560da805700c21a0c97692df0452198c08192ad07d60fbc195846111d5087e87291a1043e1cfc856903b024a00dc03681710e2a02fc1918181036a015c47380630d064bb496f8d330cc6040c95680ad065611841b788eb8a1a23aa473c3230302239a1b1c7b106c5239e05881a302960f6c8e7839d238122661ed91c086c702c41b147b18b6216bc31a4715a39a1a6e02b80610d061a6c1144155806605548b690e31e4a01b438a903316f642940b880bf0e7e44548a2812900ae06c497a80390f3a1a0c342866707d64bb496f832b0206031c230836f0a1a0e248d6473f830232a238ad0e3017a1c5488a8169025e23b238ac715236202cc871806d00ae01cc0c0821f214a05c4092866d0d0608a439f91b707fe46d239fc3eb043a02bc02e91ad07f646d238ad0e300da015c38a911502d204bc336868304aa08a238ad0e300da015c12a821f214a05c40928c84843f0c8c0588181043d055644c80b30e7e00cc3d881551dca34947f9804916f641cc094816b0e29055644c80b30f621cfc019815511ce2dec5578133025243441dc861b15e607e48484af3836a078c97f8af30dba14342cf86c90aa213ec848803903992abe5bd804902d202cc38accbb036a015c03781e325fe1b74689850d0e524c0c9a1806117560fac001803b07160da41ed90bb23f21c543c448e782d202cc0da806f00e63424090812f026604a48308fe500b609ec0c3811d08ee418c82a83fb0f5e145404890648f6333743d84899913202c439f8033198a239c7728d3f012e02640da82d1025e19b4341868925be2b4c69986c303aa4ab40f383150bf208dc153870b0e0209cc0b5819291cf22640588cc5012e026439f803302aa05a4670812119a2239c0a48d4d155e1a0c3448d330d860c540ca4aaf97560e7c8b148e78242351c0b481b500ae3514473812102d2015c0378aaf20c5351e04b809918fa19b418a8d330d0533860b481b500ae351c5bd8ce11a8e2dec6688d491a9a05a402b806f155e45926a6ccd122c1351e0b4809700ae01bc6a28d09025e04cc09490611fca09ec08e847708c241541f7839526dd33160cd90da91332264090873f036a015c0198cdd1a8e3b9487a8d251fe601245bd907302d633126a3c89919ba048439f803302aa351c0248d089a8f04846a38b7b197635260b481b500ae01bc0f192ff11ce1b74689850d219e1ca49819343017e2eac3c483eb06d20e2c23083872411351e0908d089a8b239482f4cdd8242066c66e8ee4913300cc3d888991dca349469fcff316f641cc0948cdc9a4b04bc66eccd121bd22663d8873f0066055444c801b0092343c684812f02523f9244cc169036a015c44c8b7b19ba338609490cf212201bc0fc803903c62bcc36e8d130e524d0c208806499bb06d402b8cd102d24584662ccbb11cd2ba630d84ae91cf01bc0f18af30dba344c394934308222eaa44cc16900ae01bc684812f026604a482f90611fca09ec0c3811d11ce118423b82290d42) (ReplayFast.packedGroup 6 0xa2602d8edb05320a243f3887902563d0c1918efca563008400b80eaa557076c9638106a347029c04a91a2a553028c04a81a4a00f049409490069e87016c76d826b1e854a9616d927b25470c64950c7230f814a7637a8258a53704a40978fe6a5270b1c31a5209a4121f72945d13d047949c6123827ea4d31fbc3f2836b0fcd469605380952349498e344872d072a0dcc00380628ce719cc063525b8bb217740e0524b85920af2924c1b1018d491e2058382986b193c61a4f278c0a191239ec3c50b061d7c39e4ee780de01b479382b71dcd49060b880bf020d48de02a81790f7d48be0588088a45711141a385de9b6305dc0834c179b6a1852441c883143e305c44985ef05fe282a5d6cbad0611220e60b889305a219442f585ed0bde16dc2da8a6301e6053c153870d0e121dfc38e8883245636c418d522b982e179c8a3844301e61c4469f84091126061410e922f090a0174915522f982e1c442048893043a10b444a522b885a02ba5cac4431729305e2f68a54972b16dc2da84b7096a053c1de82a72206155a456c14f077a12e2442c7790de5220e4418b7121da2fda441c8930e22087445690ed05f22e5444288830b1e2eb605788af834210b426c48ad91261c4410e856d115a305c4578b5b0b1e0c1c17f80af18362eb42ab8559077a077c55d842d010a15ac1f2521793da038c495520d8cb610ac26d520981c6200a8fcc7a30ece13fa8f6c621058a18d28f4c5891c13180432147518c16177a3a6c65f24a5140e1a7874d08be16e42de850322ca09623a6c74d0ea21dac37d8e08a3b30d3c8e8c4e109fd43b630282f521d9473622184b51c2212128e0c1811d09383e2708e0f0aad46ee2b784e70aad46de16d831aa36b1c943c751b189c21404701ce030edd32fe65f8064a3530b4432251a58b5a10d28d1c5af08694686914863ca32b451c41251918ada19228bec5610c6945d63d186f5047945c624c80e32505452e2b1914aa2db14048b2c76b0df145863d18610a22b0b2c03980772229454e170830ca29701e4039842b07c9451e03c8075097145162fd9270a27b1bec3a851318a3e177a10ac2cd0429446e165911780e601dc10951158aca084a887c1df05561564881c77f0e1943e62708500a1eb0274013811f037e2092874c5ef21d143b63298646a1cb439413950e984e6184c872c67f0f59438e21a83e4837f01e403a8443097506f60de81bf0bbd438603787bea1bf015c0d8866291cb0ce447250db87f20cc428a837aa19f02fc68050bb81e64dca859c07107ee08a2856c17b266542960d881c8a137061415b815ca12317c431e5083830202ba839c3d30c6941c62058386a08b02fc0b8805526864ccc112866715b20dbc0ed47b58f6a1e8281dd2330c213c9602d8f24a067138428150159d0a02bc03a92569fe7364c2ac4fd38b4a3f3e33d87a89f7f36d49124fbd8ace15426b0cd6106e53ee681a855320d93eb67c3812d1edd3e9609281312161005639b80149e4b01742414e638816190a13bc0b501623e12137c26f0b6e09da1a2c3450c8614a41c141a784ce0c8c2e88f251cc6093c34e81a69cc706041848e63013206aa0d3c5d10bba0c8c12081a706460a7424f84809f3f154c1e24f9982e202fc0ab4e438b4200fc7214f258ba217740a5814109013a3e01a807e9d1733240814e8580ee08640574e83879a3e0a73ec0bb017e3dc273cc6670d0939ce38e831a9cdf0184736c6850d221e12680c0551a01399e05d817102ae4d4c0814e6386120c2c10e8e5f8ca2190a72dc6090bbd393e0428212916f088c45b8e549c97159c2854e47836607e40f14e4383fe01f498482269c8316841154e3d8306034408f4e11880e384271cc185056e08641844e358ab238c61688e2d83ba0aea714c6f70e3d389e0ef85712349388e170928a9c3f137c2804e1b8ee21d9270cc6590c6903ce22184b681db03cc00d80ec9c2f15c431e4e1384320c4232ac5e10caa0a8a708c3410705383e27f87250ef9382e32a86349c13096c703c5bb0a05380e37d82569bff0d3c27f4dfb8482495a154c2d70551369e035806f1b4d37de30584849be7196c31a4df1845e0b6c13946e38ef21b8a6f6c70b0dee08f26f4c5710ab537961ac83e89bc308641874ddf8bc60ba26eac65d0c69374627984f1006137362e784b49b8301c4037855a9b770b2431a4db78b1a02ba6dac90f063536c60c584d89b4f08841024da5843a165a6d0c2af0c69367e168831a9b3708c41554d9580e201bc6c54d938f4a1df26c8c7a50c25362e270855c9b1310242cb4d8780ae1cbc99392b51b034ccc00580c69aff01c41fc82289afb01cc05880ae9af718cc1f04d7586720eac1c04b9397264dca6b8cd7502e235c26bacd7520e205e48764d7582ee05cc0bd90769ae305d40b990b69adf0dd443a80649ad700f402a807d0d3e4bb43474d67862e1efc38b82e69acb01040404d6190ea018a6adcd5723920e748df4d5787220e5c8e14d53830603440ae4d518ad60f9a6a6c4a509a9352606b824102b91b8618b816d0dc1351e145811e9a8b05dc1358100999b06d46664d3f888612d269bc0cb1a6705f40ae40d982ba4a9c06c84b49a531a0c03246cd8d9a031a692c06d00ae05cc94d4d1b899e18d2662c477075e046c66288ec9a1300e40324cf999f20fc41fd920899f3)) (q (ReplayFast.packedGroup 6 0x7bc82d8ea0928b103c05380a501460a641ec83db042e21649898635252225142aa53138c32197c32888db114a23749118fcf047d4c46316904b09ad4c061448f250716017402d80510d763adc75d8cbd1d5a3b041fd817908d60e3c75c83d925e62294469842b11b20f6c1108e91010200fc75952f39e4a029c04a805b24e210d424887b1064a0532938c65f0c6a0c9426b473580ba1cd49389059073e415a938c39724230e54833473580ba1cd475d51e79da6119446951d39cd20e7472851379cca0e6c72850519e4a016c76c846b11a540c60108017059a03a2761c1b50f5d0a2641490310512414476191368a0b071412e91650a093b0e8318ec2a26f0e2c1c88397240a44dc8f391d2a40b0a6472b51e7872e0e44046863507b2481a8e9c39707220e54046838b1cfe480c45e8634a0a320a4761903120a20a228e5c2210fbd22ce48882211165463602e913b1f6200e4737c1ff1cdd414689b808d00ba484c735839d073e47fc90884d72096414289bc05d226e472c1cb91d2a26f016c028918d072a0e441cb919d240e487486a84d122d244dc1ed803902d60da47ea518d80ba4634938920500ba457409691e7259705dc9b651e78cae194432f80a5014601748f38311259644d414587f4a5970a2c3fb5271a40a194432f80a501460174909812d15e6099c135831123cd481602e805b21950a26818882905123b0a8eacf3b05160c4289ac7b5047d412e0a38021002e412a899c2c902b91bae36386ea86d306c40ff8368a257025400b808886d3020403e83690d26447e56c80c6a1b301746778ce3071e337a835c0a5004607dc0f6905b1d3207e474e50698bde41969a79272a0c7098c79b505b83f607fc77f4f6791b2229411088589e6f008400b80f08533009400b85e306bd0a2602e8f6b1eb23c9414c8393071e3d9c7a782890c5618b432f865b114a236479b83db0442085c42c42899ed60a647928f1b0146025426b81470fce126c46d8289034541461ec8634a097098c074503787de40dc790806f0ace158c9805037814a008c0f785690aca082c980806b1d4140d601080170bca03ba818d0211d85409e88e8395223d408e90284cd224540860108017029203aa80fc021002e0484075501ba26a0e5489550118c1649c2804c7a3200f1bd4939500380ba462c96591889fd745741cf915a9d87017482d8ec3072e0e441ca838b1fd641a43c286bb0e793fae7618391072e0e547f54ff18a660d7a7f5c05b20d641a47f59051099a401c1e6906307ea0cc41df87390e524bd480d433580d601c474883d51d790cce28a9333264e0dec00883350666089413682691fdf183c7f6c6750f411cd676083931d7d1cb602d8ead02d63ad402e8ebb00a2469476283fd0a2a1cb41bd800d00223402396c72d264e493499980090205145e1c584b08a2318541d387350f55030602893430f7e1ebc33392b50a2e144406080c303aa19d495c87a10c1e1fd27f2c05b238647548589149079a0ff48e780710f393f7602d90d3014602540908129034a44ca7dcc65d23d9350637a825c999b0f447c04861814602549794785804a005c2f1835f1a811cf60538095086a16c42cf91a523462184829903707fa1e1439e904b07a247b47bf806b035a3fb40ff90108e7b408c28a83fd014e025421a859f2346029401183310e7a154c8188dbb03dd1e1681190530a2a0ff42cf80a500461e1482583310e7a154c0fa90308f0b408c81b859f014a008c1e887b11efe01ac7f781ed206207ec95689670f0921862cf83cd07b61ec47f28861199a41847c1906500d60ff47f78fdd02964aa2666cfe5014a008c03883f51fde07b47ee92a90242052c81f8f871f72333481a4fef81460254028802103ee0b2c0ae81a91fda3ff47bd8ff1006a4cfa7f6c05b00a2348411386eb0d221e147b9816b1edd2186051809500b6014401090211fb6409c7bb83f5006a21840fb82cb010205740d4817102d64362430d02d204e029401181ed203e07ec2a988609fcb028c04a805b00a20b2416281a91fba3fe48108fdb204e3ddc0b5807107ea00d4040933f03f63fbc158901e9fbb016c0288fdd1fda40248328f8b025205ac03883f51ff53f7602d805107fa3f748018fe51f0604a40b5806b1ff700d494c4fdd8a2a0ff4052805b00a2008c03883310e7a154c0f78fdd1ef23fec01a812902d64a62987c87909514c360a392a8a617017402d9081024a4002984c5e90c754c1e23084a8a60315442868f0525f706c43d752f9871612a2979c14b03554bc619883bea5d705c486752e989be13fa8bad1750c294b8e13592fca5c3071428248798c3621e26b7c013000a35ba96ec39b21714b3602e92cd072a0e6c82452cd80ba3aec1c68eb8a57303e407b92d2917b009400b850906bd21e643c92b9117a01747b58395242522f62a788bca52f4a5c97a48798536153c43c48eb845e23aa965c05d07260e7c78a52b985364ae2964ce031c3d4b1602e8f6d0a2a3d5a95dd361044d4ae630d8297014e028c04a805d00b606ac2a7853d0a9610d443c8f6521a6483c8b39133025222f43e187ef06d21e7243cc8790fd54ade84a8f0b0252441a7a1c05b1e863b340988fda9e8704b40938eb489231fac4698491117921e624b88bc8a77029c04a85350a7610d214cc05d00b63dac76d84671eb1) (q (ReplayFast.packedGroup 6 0x9b40e78391072a244423583fb014e025421e8435209a073c1c8838b051209b4488846b0fce0d8c04688d90d7510f63f38179090e127c3fa86150f461c1c22f843d0206354626087610d5d236681a84870c36236430c87f49223016c8108fe091b305242438021002e03bc257826106c6181c22f84370bbd1aee30d838b1c961542352c5150fa61eba0e7c26d2042073a33bc05b02de05e4764433582f20da20e7c289039e09b433b86a50d7611ac1fd8349090e186c46c8ebf066a0e9c21587330f52185448882ad1d652366136861b0512073c33b86a50d7611ac0bc83fb090e23646a883db07aa355c8144d5180a23e141e684cd1f063dcc0388d6491b30fec35d817908d6014403588d9099a35447fe92e7201d354601a806b00a235446b2c129114935460288ff906d23fda35dc05b1fce0f6c2668f6f1fae05bc7ef805b1d5a00d47ed805106d23f62352c6770d76073c1c58299069209b4243828900b61a942358ead0e7a3f9a352c6770d760a240e783fb07160a641a4826d090e016c352861b0e7a3f9c81481791aa23e141ea8d57a0be0cc40388051114a4ccc090805f264e03041bd800f03a608926a8c6bb07160a6424383490e7a236681e8035205201441b490168d4b0fec02d8ebf1d5a0cd41e681791d7a3ad402891a51d8a1a9486d46778512073c1fd805b072a3ab423583351d66016c756817900a20ab433b8416855b3ad40d8805b1d5a05e402886a10ec2131c3d786370b3e029c052850d0aea166c76241cf84da0a2402e82ad0e7e415c02e8ebb0c36016c7f1817907e240941c5805111b24ccc35087290d922b643a481cf082e167c2a8850d018e06c480941cf89f6404c01c81b125ea073c3ce81d50242094c800826704d60a74191904299d31e7480949458362075246cc05d00d601c47c083d520a91cfe810826c8e6b077c910467d8aea146230cc67d0c290d8e02e805b0bb2173424243338aea0b6c84842ad84da0ab4810805d099a400402e8ebb00b63f8c1ed8f8102521cfa156c38b00ba09b4144805b079a40847f1905502f20fdc02e902107b63e0430d805d1d7601ac02d8fe300a212c4254812108c22292136c2891e4a016c1368735055a0d8c1fd83331db23c6423587cd246e3c2c95a81b103aa099c1358f4120a214ec269433386c63c94231833286c70174792805b1eae3b4c232833391a6134c26a8619028e236c24d87e6855b3c9402e805b055a0ccc1cf90c7025a11943f3814709aa234a199c05d00b6483c86483f11fd60ccc98691290f9e1e72199c0a3012a134c26a865f19d10ab6792805b07f60e5c1ca919921a605e423588dd22ce1f34090805f03623f743d784d306ca1864060426d85120e2c02d805106660234156826d07220e5c9028d5106c63fa485890bf26220f6491d9095210e00e41ed816f06d23e721b1c28904da0e2c199808d055a0e441cb8d51240a3c94051809506c6413c46e83d9024204a493881a320090d8e235817907160e5c1c89205011a3c94053805126221ec446c89451aae237402f8129224245541b183691f8935469028f2500b640ac84f9181262211ac6a8426d85120ccc156808d1e4a0e2c02e805b04da462c81290991bde0e74232931122f635463d88d5084db0a2419982ad011a017402d805104da35b48648fe3073a4c4485c83d92476423c84083cd007204cc0b790c500c242cc341426d85120ccc156808d1e4a0e2c02e826d2072356c8e48e2526220f6423286350b6235464a288d884db0a240bc8333055a02341c580a7014a0174028802304da04b409490591cd244a4988923b07b247f41b183cf1aa23f2c90583f703de3594455c1fb235d09b6199828902f20ab479292c326da099c1368269115611943f3829b0522236c940886a9157023402e90591cd24794988853b09ae18d40a383230fc616bc2b591cb0fe514ee05280a30cbe194418842ad811a3c941c580a7014a028c04a805d00b610d429d91a51156416473490c9231648543d8817907fe412c89481290f0e4db413391e5063e0c2415682af235e43cc03787b291570e2c8d28f250a76029c04a8435011a008400b8391240a1ec439e904b04c622ac82d8fe5024203a282dc3fb1e4a016c84f911308d61f343ce913e9fcb0e44792805b00a2237484390bf02de0f6c84a8f9d00720da246ec3fb00a205e423587cd114922ae1c88fe5223122961148d010d06000c030453b87161244469848f053623c2199c2891e4a2294199853b08c6234a29dc05d00b6479a199c38b1e4a017402d8f571db20fec0bc846b0f9a3c6402d8ed900ba3d5c02891a51eda4b1446b853b0666236a452d30105123c94052805d00b6008c98888ab1e6a3d5c76c83fb02f211ac452856b07ba21640f7905b1d5122967928cef16461f3478c805b1db201747ab80510c6a49c491d86190ca2229477d88db11ba0c5c199928e91570a244559300a1b3029c052802526ea4b4406248aba622029c01288ab0cb616b426b8147206a1ec49ba81b9018922ae9888f25014a017402d80231156244c6718f2f1da6119486c86350ad60f7442c81ef20b63a8a86cc0a50146017430c865f0ca2134446d88a51dea126c18b91d50fcd22ae1c593111e4a118c1c788d9128a436479688ab0c324a4624a88da915722ac79280a5004618d42b583dd10b2) (ReplayFast.packedGroup 6 0x3cec77182ad855e05720e7c05d055a3d540e780c100b63b4c6718913074a048407e812301f63bd42678f590e5a18d42b583f10e7e017478a80a500a2008c9998ad9178216aa39fc0a500ba008c03785aa8e5b028c04a8491864a068a1d2c3a508c210f61c58ae8874b052c1d280c100ba073c0a58ef500b63b4c0b580bb1e2a01440c886c126061a7c6a282670a763cea1d2c1cf09b20ab602e81cf087a3bd424882ad09123d5a156c0c100ba016c7698123081e121c30d83a50e661ea430a87f5051601747ac861b0996016c769816b1e2a338c489888704d63cec797872d0d0e18d4751803d05591cb605280a3063e0c2445982c910c9124621581ce887b017402d8ed3099a0e867ac84651ead0a2614d84a8839f073c14d805d00b63b4c1448f5708c24be2144c46504db123c43c88f0839f0e2c230805d092212ac7ab40c187160174144826d074203040e7843d12223aea21ec38b00b6186c92289111d5a3ac4235872d024212c20e7c1cf07421cfc67443d780ba3bcc77c838d1de9082e796838d1e6503061d081cf04da0a2405280a300ba016c028802307ae03043e8843d12263d1c77a8ed31d76052c26687d502f23d5410583f11d460104797808103ee07ec2d5c1ef1e4510f63e8838b00b6234421e8eb91da23bcc0bc84cd0faa3d2c30d9036887b16ac2668eef00b616ac2668ec908d63ac40a4861b0cee132c46883fb0fa20e2c3c986351aca10f43f5479380b63b2433b83fb00a218cc66683cf0a1a3bdc6c387928b570cb41c688d107f61f4405380a5014601446748cf91df205240bc846b0faa082c75388630e621d841bd84c70a1a145431b8f690b56166a431c06b0d41082e96c820b10c503061d0826d00ba03048108eba8d0f132c3434d65a06244aa156c0a500ba0144011856b079e07bc7a98f2307ee02040fd8f2e8183062c1d082ad0c56136439f83dd01823a426abc0510d41346e1fd818b0e620dec2868ccc99f3016c768838d1dad0ab614481cf074209b43e888d107ae0ab431a84cb204233a69668ebe91a3017402d85d50b96187c36d848508d623423e8c021002e17949b38cbc8aab3f3c2d140c184da186c035826d039e0e841eb828902de21641fd84870aaa3ae40a48f05036200fc3d7836501811556144826d039e0e841eb838d00d605bc156885908d60fec0c5838b0fa2335c2aa8f331e02132c0d88635199a14343d747d1865a0e3403583fb02de062c1c580a7014a014435087310ec20dec263850d0a2a18dc66682170fa207fc7848f0d0b5a166a666c6250c5618bc26c87b11f79216602d80511da23a4c0208ecb06d23b3a156c05b055a408475642ad88d6062c31684d907f605bc42c83d1199a418c0b780511d663adc75e8071055a3482666c095002e32ea42cc85920c63ada42cc43d0fd6408475c47eb8c66028c0288021065a1f4416482cd1e6e05747598e911d5e06c4023806b208a4ae486747d190b20d8c285834f10b910f683582c71e6e3acc0ff8e9087af0e8413690211d690e86136838b00ba016c046843d07420e6c1eb9025213246246f78149067a1334265910d02521f4431a83dd231a45ba3e8c14900ba40c489587df22763ec40ff916e87af0e8401d843d04da0a241eb87eb099a33340b7902100ba016c3e88fe2999b017481090008fd710f4136838b0fd6017492290011223052419e47eb87ae0e2c1d0803b087a09b4144816f00ba016c02890211fc604a48d2905d07fe018434190b3045241540358ccc87af0f5c1d0839b087a073c13682890716017402d9057218e44dc0a481790c361fac25848d984d61e1a3f5c05b00ba431c04680a501461f5489384d902521e1c32f865126da099c18891e28fab412c68d47d182521b46368806087af0e841cd843d04da0a241c587d107ae06d40d880a500ba008c2b581ef22851f4602e805b1fc6415c1e787d120aa400403883f719d11cf6341806087af09b430d8149074200ec21e848705120e2c02e805b07ae1f542d783cf0ace0f742a8873d0a1a1fac85591c502f20fdc3d747eb80ba016c06386cf25be4ad4348868300c21fac3fbd08f12063e5a3f5d23702520fdc89247d58c56136425843d787420e6c21e826d071601743e8915b238e0e841cd805b087a01741c5826d0fa2431c01d84870512158c7de850d0a66031c36792b50d221cf491b83f719f20f5c4818fc88fa313348d1473d8fb21f4430a87a30ef636543ea43a1887a02340e7826d0512025402e805b2092394485c917b029205e41d091fb07e21cf43f5911d2096133c31a88d90fee07541358d1723ad236602e917b036245423fbc05d00a22b6495a933321c201ac8d38fc304164b623f5c05d0c3647ec824814900b642e4243818b02521fd426c865f0ca2196c3f187f70fe646fc3c2c5a1062e4a3a39ec05d0292016c85c92a9204e04a43f543a180ba073c21e826d209205241c5833d039e10f402e805b217209b4266911d0252103c8248149090e0e8430d87330fea1ea430a443d887a04841ca8391039e1cf43c2843d0722073c136805b099a23647f081291ffd236680f843c8f0b10f4090826d0d770e2c19e443d85120e2c13681cf07220e544888487087a052435d84a111b910f61c5826d039e0e441ca843d067a10ac39ed2b120991aee04687850e7a413221ec2890716)))) (q (q (ReplayFast.packedGroup 6 0x2940518dc9018916c6053802500e216c49ba872a8b631a6415880710716029c04a83d107ba339c31a86870b6210d234cc2b100e201ac1c580a7012a32e434c8ea50f620f3c21a86a3899618d2158c06d00d601bc05180210d463a5474e82b102b91a8e0368071074a0f44772420b8d4e1a8c9a1419180fa049c07380c10322052c1eb8121052a05ac05d80510f92063e3ea818e8323049c03e820b01ce052c1eb8317062a05ac09080c10fd60e3479c87f70321217672a935121c11fde0b580bb00a21b043ea930300de01b434f8f211dc21fc61338e388fd7052c1eb831702d6048405d80511e7e1f8c18a80a501463b9c3f3c28b06111f8e0c887d58d821af498182290d470d9c081412781ce052c090807d01820e4409387d50d460f6c88580bb0cda1a0c97681ad22451a8e3ea80c1006e039c0a581210d463e8487f8e6f22111a8e3ea80e700fa03040a58121017619b434192ed035a3eac33686a30d091f5603e80c1024201443ef812700fa0e440608037024202ec3ea8cc9035a0f6c8c147d582d6030405d807d0faa460c35f81ac8fab05ac06080bb00fa0f340cd8fb31f6e0fd419881ad0d4e4e041df412780fa0304073814b0242049c3ea87d08fbf05ac05d866d0d061ca497692df0f120dac1b38d808fab186c1c580370176018434192ed260e1e223e8c391072a00dc05d805d204e44443ea8fa70fa244123ead105222200dc02881b107aa44b403883311cf219b23e8c1b100d64bd434192df21be0d961b280c68a7721ac1b5886e824f04840a580bb006e018434192ed035a0e548cd81ad072a351402e84d9203647c43c382670a75039e06080bb00fa039c1cb8395024a049c8cc866d0d064bb40d6921c8f8f0a7c0ae4127824e3c9406080e7024a01f41c8839711ba481a093c0c100fa039c09280bb079a0f6c09381790e7f0fec23586b39aa206b2093c07d018200dc1cb919d1faa486403583310cda1a0c86f916881cf0304359812700fa119c0738f2505364a42073c05d00b6039a359c6b300f91cb632786348d673c947b5846b103d1aae2e785dd04fd16be01e806b02d64cf20e7c6cb039906b60bc846b020501f603e80c100ba016c0d681cf0b5e3e948e4839f238e01741ed8fbb006e1a8c34280608d4700dc61145af839e0e2c0d680c100fa00dc02e8095004a005c2d781250d460f6c801866d0d0a1b1c7f581b106be13ec65d81cc8d4716bc092803700ba1a8c801866d0d0a1a4403f8fc9073e3f2a351c3cd024a00dc03086830d0a1a4403f805d00a23f347e38179216516be01b805d00b643241cf8131218e0184342869107b61fda0e7c38b035a0a64060807d039e0174489805b0296186c2d781252156423c35586a31f2d1aae02d805d024a42640a5803703fe06c43598903062a1a4c3648ad9214a0754129826705391a8e0518095002e068c0d2808907be1d322d7c1cf02961f722d5c0a3012a4bda0d6c1cf00fa03041c5805d035a1a8c922807d00ba03040e781ad0d4644dc48984cf0b56167631a83250b3916ae03e805d0182073c0d686a302961aac0e7807d00ba03040d686a30c36052c2d581250fea121c0c587e30ac61fcc30a87a30f5a1d9c39185af0fbe0c76110831c8b5f15a43f691d90fe116ae02e805b25ba431a0d6c05d014a008c3688d5b0b563c940d683dd0b5e159c2b581ef0e5a3d9c39f885d069e12248fe473f80ba12244558fca8e5b067c355c28f241106b62d5805d12261aac3689271035916ae02e86ab0716029c04a91a3086a06b42d883250b551b460a584cd25511aae1c5931923a516ae02e89130c6906b602e8913014a028c02d86d123a61cb4864918b024a02ec336868325da1aac6a291e5035a48ec2d5921321e605d45d8826706120a7c0ab472d80ba016c098839d217245ec05d866d0d064bb40d6805d00b642e48bd8d4523ae244c91d85ab23fe43bc0ba8c848da3133443046a38d460e7c1ce91fa8d4747f41cd920e8b3b028c04a814b0345073e06081cf00fa017402d908101760374985910d0cda1a0c34286c70d2200dc2ce91270d4644741a5807f1f46440486f807107a24492351c05d07b601fc7d1459d80ba44341c58095004a005c207839b204e0d7c88084fb036201fc0e68cbb1f4512ae09780370da10a2614484aa874b028c04a8021002e44cc04441cf839e05ac02d805d02de432a0e7c07d018204bc01b81cf19aa1b020e7c07d018204bc0c8407d80ba030402d8ed30176073c03e8ef5024605ac08193030d82017402d8ed302d6048c0c843a1807a01fa03ec05d00fa3d5c02d8ed30176052c02e8f1500b63b4c05180950042068c0d28f59064613340bc8f3b1eaa09ac1f89369044a3b8c3e387cd2022057203ec05d00b63b4c1c58487024e116c24a8f4700fa017402d8ed3024e121c06e814d01cf120c3f3407d917a0174671891300fa18d419381ad0cae3c9446d407d80ba016c76980bb1e2a029c05280a300420c941d281030d4e1ab46898717256a01f4771815d0b560a7c1588f3b1e4609ac17581b503ce076c31b857b0a1a16747ad407d80ba016c76980bb02061a9c351869100da01f475183d507b63d4c7aa83ed219d01f605d803d1cce01f4073829f03ee094c16741cf80ba016c76981cf074116ae051802105590e9602e805b1da6028c010817702e2) (q (ReplayFast.packedGroup 6 0x1cec0a9403d80b6039c011807d099a3b6c33b83fb018200f402d80511d9e4d0c34889031d95049e266805b1db619dc76683d907ba2162011c0e700fa0e2c09388bd00b6039c0118ed707161b6c03e81270532186c06081911d9e3b3476581b1051218d41b182cd24110d8e0738023071601f4093805b01823b3c7668ecb0362010c012801722563a4c0ff835f120613ec19ac6930d920732144c3ef00b63b3424384cf0cb6197c3288ec91db619dc144850d0f5e1f643e487d70f0a1f6a144c05b1d9a029c052859b0d4a3b720c8c38b00b6009400b84a106be13ec765805b1d9a06c4021819125be0d940c7419180b63b340d88043012a005c34786c500fe073465d8e92831f014496f80c70a1a0dac3e686630522037c29d4023871601f4073812700b6030406e80a5004a005c0118037072a42740c7908525360d7c27d909303624bd434286c7039a07dc85781f903de429a0c7c61b00b6427414c84cf212606c4857818f0ac614242a883df0a1a3e6c63d80c6831f016c0a586db06d1049e02d8cf907220e5485e40e780fa039c0c7819107220e540938289204605e419a428980fa06441c88395031e0a248bf80c1024a01443ef412781ce186c09385168513039c36881270182064409287c300fa0e440c78051051205ac19a87df23050cd60608191024a01f405d873e85130144891817907f611ac4524191831e049c07380c1017601f41c5819102460cd430d86bb087a0d9c26684cb1dfa331c7798eed06c60cb402287930c6a0ac4215850b05110d9e0738127087a017402d8367074f171c2e0848486cf03040738127031e064409186bb087a0f5c1b1861b066a0e2c05380a500ba0d9c2b185670aa2181c29685990b56224a1b3c4cf0b39064609380e70322186c3fa4191824e039c1c5860d095e063c06080bb00fa06441c683ef08c23d3c0bc86b28323039c2438127031e18543d48733074e0d3c3f6856706c6142a0c7c12701ce121c0608349031e186c0c881230fea14440c880c1006e039c30d8127024605ac1c580bb095e118474541918716009400b8ff107160cd407382990322186c09380a3012a12c426788bd06cd0646073861b031e0d24093848700fa03041c581910fea49a43f785eb0c1e1ea439983a70fa20f3469f87e8832301440928eed1df20f6c74b8eef007a064219ec4b726e50cd686c889a84171a0431d418f81ce186c09380c1031e048c0b580bb071612bc230820a831f0e2c09380e7067a063c03e83950716049c07380c1066a133c1f782990c3612442b183df07a614242a88e9b1d563a64752850d02f206c403887ae892343641b4c0a3012a0d9e2488634866b0e5419a80431dd50cd61ca8e9707aa3bdc19880711dda0e2c30d83ef017601442578eeb08c206c42d8866725721b3c0ea42899dda01442a8850d0b5e3baa0c7c07d024e039c0c780c083233bac0d8890306d21a4c07c86de831f00f403d839507160a64028818f0d7606447768eeb1dfa0cd47774191804a029c9ba80a3012a133c2489072831f103c1c588bd07c9049e03e80c101ce049c0c7814b1dda05ac09080bb0322082e35f8102832311ac78d418f818201f40738127031e0644105814b024202ec02882891dee16c4038833106d63bac02185ae8513063c0738289018201f40938191041612841f7812101761b34235836700e23d821b3c16b06cd1b360b587cd1a010a2603e80c101ce049c0c7819104160fbc0a5812101760a2423085b102d61f3c68046998cf218522d8c3ef01763bdc03888611a010a26073838b051116be0d886cc841716bc0a5812100a216c44308051007a01ac05d820a8b6300f403580bb02d6082e105807e8b5f048405d85af07b63a9403883f50fa916be0a58ef902d63d74038812106cf02ec02887e28323063c1c580e700fa009400b81910f9e12841af87cd06d614cc3e94191831e0f5407383cd024e052c03e80c103223be47778e9707de218401e8051010207fc7754191831e0f541e681270242030405d807d03223a9c1f787d4832305ac09080c1007a066a0c7c12701ce052c09080c1017601f402881910b62063c34c816b07a20d9c75083a104171a44105436787a2011402887eb08d60d9c2d78eaa8fd705ac05d81030d4e1a4403f8eab07f61caa3f3c48509511f563f58eaa8d3302ec77e817907f61f520c7c07d01ce049c0c885b10296048406080bb00a21a643f383f50662063c7898ef31e7205ac971418f81760144022818f1dda3bc46a286a70cce06c4775418f808a02ec028818f1e563c3c6a286a70cce06c4780418f82d6011405d80510fee063c78847f782d602ec028933325fa19ac13581b11e051f9e0288ef71e623cf40b5818f862e063a34cc07d01ce049c0c885b10296048406080bb00a21a6477b8f171e9205ac19680450416199c0d88f068d3302940518699063e1fdc3f38095002e0b2404447f78c660f9a395c16b1a011a6603e869901ce049c0c885b102960484060838b0e561fdc8d183e68fef1a642d8814b0996129c3fb816b10c305e477e47f78fee18d41c588611dda1e4c77e486186620fd402885af1aae3aac2358d1a8fef18bc1f3472b87ea02ec395868719e61fae0bc87d588d63402395c38b014e025421a87d502d61caa3eaccc70f611cae1c583f51a021184235930e8d33) (ReplayFast.packedGroup 6 0x110c7508a030bd2071411788b30df21bcc3b58675089e40ca753ca7313a217a40e286130f461d9c37a903308ba0972751c9f113d610ac32d84d3090e27b475191d91d4b15344f24ea38ed61ea493e89f69d43182c08784809d3710ac26c4e978856134a737c60706fa11f2727c5fd0c85388e1628e6e999317ac30848dd838a22ce117825691370b1444d486b838a09723ecc4e70af6155a3e4c2c5048e0bb415e41f18c420b2446e81f10c9e399c73788d111e236ec16885c70b8212dc32182b71c46084c1e8805d102620a4424880b1992234c0c58fbe83e3386403c82c90fae0f1c31088dd0fb2393c32e886b0b8e170425b87c900b60174414848503e11f6616487d70c422374538884908561f644594e4f80f20b241e487d7078e393c215865b09a6234c91884b702b21f240d184a50fa5393e0f581e91d1627ac4148a6d14e602bc01887c90bd2393c25b80f305fa10dc2ec8a4d14061fac245822f14d248b43094b09a5122c225fdc5ed17f53a5620784d29d27100420485b29d17112c0ad84b69cdf188417988d08d0f17443434e6785fe18143234e4f896e17749254e2380f2102410e8e0a867f0cfc3e045ab8b56191a70cc2c9041d382e72780ae9b7718846dd4dd58c3a180c2ef4dc98c0e14b26dec2cb042d365e57486129b234dcc20083e89b1f1c2c6c6c5e91b213616165889a9b071df439291d09b030b4c7df4d778c9a14da6b7c0231191359616d8fbe885f008c46142b3859207a40128c350c8e4dcc159830306764054042842e99f300b400f80ee84b708bc12d4429885202ba012c02519f1356e2f086570c69355e22280309a8349643074d1b8bea0b6c31e4cf9814e4dca325c2ff0c9533a63288e0899ab103c2d1405189ce17ac028464b8c0a192a668c23d24fe08fa288c5eb0a2246ea666cc450fd31fa43dd47cf85e61f3a664c48709161254269847d084a28e2662c42509a532ee9159372990b1dec63dc78d0b4531162f885750c75308e2b8857b188d2ec6071893495d335043d149678062093c489c4470bbd244661a864f1179240e0718920885f10bc1f448f18c420c0c46848b38592188432d88d30c6a470445948dd8bc2382a46dc42b1725234e32d84d891a3193c32388bd8b8218d2459c5c9249522ae16b863c8f9f194c3e7489b8bc23862443cd9b24ea2c2a43cc64f0c911ed63da861290df0dac28c486b859637521b2c3651895219621284a309a5218e91487de90c30d6428548598ae24a3a3fbd00924491fd63bf87bd0c791fae1ae850a8fd31e9411f47d985921f620f8c42b09a613640f887e3833e12ba3efc57521211f6e0be80ae8fb31f243ebc085042d1f566c992888fa7008c40d47d19b2637a23e7c6490c8e180421e47cd8132025c0fa802b02b914de2fe864683e316cc29b81f08f9307a40ac80ae8f870b8497287979b7a18f23c9c77f23751e1659d857b16811dd62ba91528e7f16f412c473b843616621a2c47506891b862fa8e228dbf0514662467d8be219f236dc05721591b361f884c687a717b41e946bf807e240a35dc17502ad1ace01c90a48d4b194426b469f82f61e5a14cc3ed05311a4e16d927a8d1f015434f4687858a1dd22d7c06d0c3e01c46c792611b1a01bc6c28d83250e365c2e985cb0b5d058e30f862102c600b495380ab26e6061406245938ca6164a29dc2410a751a0632791e88cef193493746738b62225a336c51507b916c6036806f1b3516be28a852d106d16ae2e882ba840f0714103459d8f4a18422cac2f30c89164e17a8f268a770b1c15d4517803600b41af45119b26184a284c5a91f9e1852267d2c100c5132e09780370dc112ae12082c7057912461968376887b10241efc21b0b2d0f766b7867287b306d40ed43d78c06110c23e43d3891610e423743a59246125449943698bee17b42f98cae86cf0d94624856f189d0d962ba857118890416963810486c713dc018420b8bd2082a158c33911d90ab632e85b285330cbc1df42898a4a491a136c30f19a20c220cdc0d11a1d064601b8060831f164c0568594824f15d431e87bb0e021d8c13885bb0a35039e0258088818306943a681a280fb17ac26f91f90c2101467f68610807b1454063402380b60e2c060807d01ce008c01e8397006e0e441ca909f217e434c1ed8f9d216201448d290d70a2a425448189672491014601180e700fa030402d803d072e0374028814d210e04bc3ee4051807a0e5c02d839521a60e4485f83d91aee1b6c93880a3012a068c02d803d072e427c1c890bf212a06c4792839521a60f348688331006e0484336818f0d0500f602d86db01ba0e2c051809519823b641c9838f1dae3b441ec803d1e4a4bcc76d846300a2236c32b84d70536068a028c05b092a3b6201ecf2511a6118c13640239052039c03e80c10716008c01e839100a2049c01b84cb099a016c36d86350d0e0f6483f90c11f2a04bc0b7819a824f016c14c8d6880a3133405280a300b60144093812f02d205b40b79077216e4284157831f0612425c1338af2824f016c0518021211205d40bd906f055a41f2028c391006e133402d8051095641fc84483db07f63e3483d806b26861a444819078807b008c266805b01ce1b6c03e80c119823b6c33b81270d460644158803d1d2506461fd805b07b60e9476883d11d8e0cb476a80bd077e))) (q (ReplayFast.packedGroup 6 0x407e10c81f4a0374dd40625017a1ce0c5c86e4ff79fee2bea6f8c5f51be140465f082d31745402616b831aa0070f241f05001817e1caa7f5c5e921ca49f27f1cfeb1fc53ffe16b8b429ffb0b4c5ee4ff981aa177a7fbccb503be2f82122c243048a00c27f8c2491fe13fce13c85de9fe3092c01848a580ae22927f1cbaf05c22d727efcfe31fbd30fe64b8495187d2d2e68d8b4b0c793fbe24a8bb29fdb0b5c152496985a625a27f5c2db16970b5c5a54fe78e021eea066c0cd019e177a588c5eb18bd2bfe57f82e116213f963f4930885e30b6c94742ef85de0bc27f1c48b093225b2718ce311c2d3f8624584991315263e4c78497091a30b27efcbf9091a25e27eec5e908af115c159493b892a126449d4fdb8916126449e4ac1892a122c5604c29892a122c6144bf5879e18d24c7c9830912263a565cacb091a25224bacb5912ea03f45fa4fd7872204da7eac5e90bde2e827e6c099012e0c427e4c33907093f1e27085569f8b10941dd4e319c623d9a7e1c2db06313efe2b88fd324f93ef61a4807c90df15bc4374fbb85e6224a7dbc65109a52bde57b81c5167d31ee3b38c7a9f6710942574ed784423b5a7d8c2db067e346a7d5c42503113b9e1808ee705753e9e216841f015d3afe242837d09613aee0e28ebe89eb3aec28043638c0e177c27a83628e971d2c2364fa58fd23b823dac5e90f69380e70190328ed308bc2fa87689f47111427a89109b07360c7b34eb98bde3ae27d0c60f246643e27cdc4990916261a7cbc64f05451e2e8d0878a9f2b143c3ae84c08cef1dbc3b387230f1a0c6433b85a49f1b0884951490b845e242a7b4c3bd07c51fd63fa8f6789c215627b0c8b31ebb459487c4f49838a46c2714cf49063110a67148258883b10742144f4f809203ba781c5ed1e053d2633d87209e7b035408d4f378c02191233bc56d05a219da799c2d103ba14ea798c3bd25193cbe22285de9e5b15c476a4f2b877a0d241f04f238ae2346a709d2571c260af2790c2210b493c6e071825c9e2f07742ac4f158f521ddc28d4f138ada190a788c1b30cd61b7472a466fa52a19ba787c5710b45396e2f184ef1cb530f661e89a292ff125424c897e9e133fcc3084f078bd6139c7f69288987b125c61e41278bea049a30cc61908bd3c160398079012602848714f0389ce15bc28147e580461f9277ecef10575309e77e848b092a309a77ecc3d0912316a5ccc5e90bde17ac5cc4ef988121f3a77bc4e70ade1562581c5ef0bda2c0a77ac2bd057e01dc7784ef380ea01dc15f4ef1849a093c0184eef89e60702776c5ef0bda2d3a343c6871dc936466c883e69dd7088418c4ee7843619125b5c5ed0bde2daa772c65305e6191a396c5e30ac21cb2771c5e925053b862b893089db7178c310824d09e6177a71ac4e70af638d48484ed7a54618f2143c2ed048e09fc14381189dab3f4c11f4ed38aea168a716c2471c593b4620583809d9b07e42d24ecb848e0bfc15e4e4f838a17a475f47cf8c9a393a2d5c2c50f9e194c2d548eb844207144754ebf9d4e08fa75dc5b71c053ade2b28dba9d27495c15e821903dd382e24386149b1b48cc30749118c0e177a478c57b0fb24acc84848d38ac60ab2468c565055919e633c86108fab091c16142b3a07647420f8c7d50fb100960f88eb7085636342b1802511a63aec2b1864f1d2500962b1864f03e200943108079059236ec48888d111e2170418082b31c1536362b18d8c9d7b038c6cb4d8d83e229842a585451b193aee9b98b93003e48ba6c6ceb70cb607c41de8ebb0856134c24385b30ada297453284e10aae36343be4ebb83e2299a31dc57b0be218ea75cc22f1fdd3ade52d81f18ac607c22d5c2f30b55140e1b5848f0a053ad63be87630a313ac60ac8303096e173c32341f18a8a07c2281c5030c2521e63b887a08a071ea43bb851883e3140c3278e670d0207c443c89f113ae29dc53f8a091c47071426f8b09a2da22ca43cc8790ada193c7118e67077a2c243408eb109c2155c3be87251d6a272451789fb038a17e4117903308a61da275ac4e10aae1e04391877d0e4a1e94340864f1d6e274475a842b11a614dc6cfc18b1b3d3ade0e290f89d6b27544ed89c50bf21842758ca75140a139c2fc822f0aae1df437b876908aa0962584c3bd13da13842ab877d0f4a1a0432789eb0856134c2438b090a9627d2757c4df0bd648d26d0c22f0bf219d243cc64f0c4221e432185cf0b82368425b4b09a44a2c22756c4e70af621ba753c7a30dea095c2dd92349d4315b42d94865a2ca0972281c5450a0514d627791cc8a0707c47508ea70cb610ac2698487077a3ab429a89f113ae2a240e28865094e290c45485028a6b14d42a589db1522071487c87650ef21f6429c8a828a6b196c4fa89f710ca279429a877d0e4a476229ac7d90a6a27ba756c54b14f53a9e5368ea103e229a41de89eb13a207145388ea714e53aae270822f0bea22cc37c86f30ed619d422990329d4f138429a850114d61d943bc87d89d47038c4914ea183e23a8c7508a6d0856196c26984871516275c53b85e9038a184c3d18e078ece1bd412e825708ba381a750cea303e20ef4750842b0cb6134c2438ea709c218543d1876723b214040e2854d13953a9e53e85e90c261e8c3bd87d90a7229d2750ca6909c23a9c243848b093229344948a7313a2) (q (ReplayFast.packedGroup 6 0x2a664bd8a9b15520b8455f497b95322a9c1698ab292d3254c4b4897a92a7254c4b04f2f9fc63cba7c7d225172107f67c781fd03f23e4a7c7cf8f03f64232903c17d096d25064a08adca40b246407189c2a343468473f51ff809a03c28fcc459197947c626684b0a2df012c8b751e9925a038c4f7495392a625525d8cbb113ed479e16b8a16a3ab035c0ae51d3891a125c51c4fff85b63ffa8e5c04d24bd351e6a3814ca1df077c38dc2210e35403e912926d244108560398077042920b68a5882c9e3f15a46de4f05a1de1a4a780c1fd03f6403a77fc56b1b7510a611884289d3f159c782835920793a7603b8075048e0b0274cce9d1dfe3a640fc8e9e9dff07ec0fe8f00857f01dc03a82c9057d37ee03b8075058e37ea74ece9d1dfe07fc78f51c780f201cc21283e4a387384465483e484a300bc0168250a37f112425a51b5946628dc3ef8a2e9b1b36348e851b18ae217a430790730f51054630e81509deb0b2477a81eb1df93bd6018815b1de946a61e384b4a34f0b341075167877a3f1a59fc5e10bca459c59f51a5872a372a8d1c52d0aa146861ca8e68836f06c40db8256a33706c40ed51998bde4d3c459518da57a13fa8c4c1c52591438e0cf90e2a3070e741cf8e52a2ff004c06343a18d0a1a441d0502982ee408a04fc5c90c62027c8148308a2f7065c26b4db58bde36d28b7c5e3082945b607189f4a2d312644c4516781c626f28adc60904fd455611882ab83be0aaa784c4e70ade3c22343c17d0d0d454e8319220a2a312ec6a98484a28708842d283190ada46a289fc1c509e944ee1cd91c2a267180c323423384660962764c17102d23b22896c0530a1d431e86392f4a257187c31a474b8be61d2c31f5127a3b212546c6512385c208dc152511d8ae21562888c6cf0d221afa886c0cb019e12da885c42b07c139de03b821b1ced19b61fe866ca21305b435051078c8e063a882c21b03e9440620183868e374884169871aa1ff194c82286468eab1c043aa827321e716f423750efa54246da872c4d3016a135a871c65f09ad16a67e785a8866b00fc0ff83350d7d43660c986ef8d861bba767cecf026604a48584ecfa1b23b3a86dd2db02a543660958f34a1a702fc08150cf817e054a0f6c1bd03d9432e3a48412a18f4d8411150c586620fd41ba50c1877a12d285fc237054d22de0d981f9116d42f603781f9253d42e6286924880ff034403f50b7880e0d041c450a59b0e0dd4850c00d213b004c3d7427580aa015c13a4b158aca2c5284cd3030cd610fc81150938192046a78bc18702393a9e071929c89eb3a9c2da84f49d4f3a9c3084ebba5760192668c2c704c92b2e2ee85d10901250624c894090573f6c565475b8982054c96d875a904f168c8da84fe850328ac84c82810ace3aec5358a2b0502158c53785751056209c5348285061a33446648a0305ca42da75dca2b050214f453885e9051e27ac2b38a691d7615ac4e84cd18be20a3c14b89eb1d7629c2140ca2b052e29c48508a69050228ac84e87a1245217a450b88e70c7a0b4416287a30ef63344285853314d61e8c3bd87a1245220b4414835706ba3bc471a8a6c99a313742ed82bb1e2e29b2140d0a114d229c4140830d11cf15144738a6e85034284534854514de0a04473c57505c714cc535428194564284534909d0f461bd41708a03050227ac585854514de08c45388cd105c61e8491487a90cf620ac413930911ce168c8498ed491cf1c242d18ed507e207e49a182ab25b6239a850ca2b14e217a485290a113a1429651590a514de42743d482cb215a29b285bc7a124521ea433d85a3261242be84985a4a15b15c483950ab8b4a429e0bd9092a14b42743d187670a9a28f48ec8a6ca1433aec14789eaa13b08fc84cc29714e1425e3ef93451c3d424e1f8929ea0e71dfc839508f859619741944c85990a155a844c17d00ea02d49824ddb80a6376a843c3f506620dca842c0bd02d2054a440c53f1101018e3448062a1030b4c83f46a987fa06c435445ab8ac616aa83fc231054d41f60a792e49f9f3f3c308507b846219d2694c03921be34a273cce7900c941e63278f26a0ef08dc1698270a0e73d9c831c1dd041d236e2b188da8247048c831472d8c3a1cb23f5c56b0fd514de3268536a0df015c94b4d6782da359a3d9c06d0f6541ae28a90db264a0762354c5150d5200f2831c16b2045417e1cd803b00c53586369868900c2001406340118252498c1ca924d0f1200440018d60a0b701b497550578ca2136229bc5fd0c86087429b50518c021644322504d859a18d273bc0b51ced412e110867725c141260d090449b6b36d43084db78b1636da822c2f905ee02ba214c429201135ae88390191f5e35ac84a5043815202ac2cc503d80e601e41f3503b80ea01e425d50399c2232a41f0503798ce122462a503597ce15ec5f44249849207024a9c2d712a503be02680eea023092c3824f2fa0223092588c60b1e5d0da61b48b10a06709f42ef420383be080a818c48b092a2f8a442c8850ab1244e3038912a05301d403b9256867701e419d50258c3e409254cc2db05ae2a62813c2d7054d40967f88750961f0b4c587475188861d4203fc18302310106020807ea043060c068811686770cec0185005a042401476081291fd1408e05d8102a043408476c812f210d408609181251df5) (ReplayFast.packedGroup 6 0x177a14cc1130c6e2be47c583f91eee015c0688f7100da11847c481750a1e1d74264411395f23e2c1fc801105323df47bb805701a23dc403680b91abe044c1898f89053e05d496a86ba9abf36b47c08af91f160fe4008863905323df47bb80d11ee202e401683890a1a357a6d6caf91f163ddc28a801105323df47bb80d11ee202e41fa8d5f9f12015c03681750f4e143c13392951a8b0c4c14f86ba95f3004431c82991efa3ddc02b80d11ee201b406a80b9005a00ac7c48175067a3e0c1fb90b30a1e1efc3749295256a1aec14f81f51ef23b0c5e0850d04ce165c184859f062a08ac7bd46399eee18e47bc83eb00ae03447b8806d1a8a3e04203840b1f123e0c7c581750aa61a8439b8af89a8b3ddc31c8f7907d6015c0688f7100da35147c584091f123e0c0ba8d5e9a8b0fac0688f711f1214540ba8ec28c730a647be863904f644c231cc0d11ee201b41f58f7700ae143c94a863895f30fac1e14639817200ac7c485878b0e1aea20ec17301720a840ab429981a23dc40698299252a0b4405c802b1f121aec150841c899f133c95e4299853203447b881731eee015c03680d501a600b4010802700221a2428783eb015e3e2467e8cfb07e20fec7c08ce12536491a20ec8a51ef10a667c580d11ee205cc7bb805700da351495d850f26661d74993829908c210747c08515213a0dea20ec46101a23dc40b9802d0042009c0088f890c721b347c2841d19510a660688f7100da05cc7bb805725761a8439b802d15f214547c090b7070a4a1c7c183ad1f0a0a647bf4d459f16143457cc0d11ee205cc1688f7701a600ac4528f7925763b0a452c1f5249607ba2c3c29f03e9133e20490ba86eb05ec898827b1ef9092e0b7929e8327092c06a9032820b09ac08281d880233a44267838b03263e140088f811eee02ac1cf839b1f0e3dfc4728d750a1a149423084771f123e2c7b781ad06ea076c82d8f7d030a3dc2267c1931f0a49d474888a51ee63ddc2c3806d000200247b88183030a3dbc7be8129099e35122c3c5871eee059c9be48a58b0e3ddc0b3817d1d223dc4036937c8b0f3a4428680111f02059c05585870706384419c8f831efe01c41da45878a1a00447c080ab0b0e22944cbc8e51efd229601d917e8b0f00441d98f80876b00ec6ed401183263e140088f6f07de060c7b8806d02ce3ddc02b82290e8236b47484255871a0952008d25903263e141da8f7307de004474843b583263e141f78f7702fa06047b88f891efa11ac9b441ad87f6161c7c041939d223ddc02b816703263df40c08187030a497c7b98f6f1ee239f47c4806d035a0ed47c08587114a49343c4846105623dfc01d9298914b064c7be925f0d121af697a8f748b0f0ffc1fb8f8b0b0e3e0a1dac1931efa06147b8806d1f12061c7b7925f1eee059c1fd846b114906b61c583b507623dfc7c0803b099e06b20c9c1931ef5161e1a082888327064c4cb8f6f02fe3dcc0b38317032a064c4cb8f6f03063dc40368f891eee015c0b386bd0d8608a46b083fb0a1a2be47c04193932e3dbc0bf8f7303063dc40368f891eee015c0b381210b0e186c9628f8107f6143c3618f7b062e064a4cbc0ab012e4afc1ba858702523e2c1dc89971ee54afe7bb826b15e63dd292fc181030e3dcc0948f6ea2ff161c7bb805702ce4a640368f710306061490e8f7c95f33ddc0b380ab07ee3e0c7088341216e0ebc90e8183217512462488f7e86eb0dd42c3cf871f5a04cc0bf8f7286eb4aec02983751ee605fc0be81811ede3dc47c48f7d1eee4afc2c343759eee02ac09092bb02523dbc30d92c51f02059c02981831ee201b49998ad9264e2be48bf8461095e0e2c1db925f06e945fe8bf837aa58b0ecc603c477095d2be62868515180e3e022c3c63900da059c05586a126d21c64230846b0b0e3e042868af8a57f02ac04b859f1ef616847c289518772254295ec40b07111e0e7c585a1015a0df43c141db82ee015413592ab2666089456c800f03b54aae004800b25551e0e1bf8782a5770ffc7c452b9a54606527fcc0d31ff14aa695f8064a547048409492a1822e3dba863c4611ee63e241f8816f098d32260fc90c71912395294fc3f125dd4a6e1c58f8504ee0ebc7b98e911f0e04cc5d55297801e031a086c14502820432948d2bf03b14a3613b8d4787de0fb41f98f811f063e2c29290b6821b043c084810d1a8d4a1e1d888eca4ff075495f8baaa4eb0fc47c4526fa48a016401c80650d064b5c96f8f77036248cc0ea8f8b04ce10247c48f832166421c0bc817508c23dbc71e8f70a4d309dc74892451a11498e1fd8f889f333e6428a872f256a492292fc32d1efd49662358f889a4b06d46925245872a3a42920cb3d1f013b0e0378ec2a47738e47b8473d83b21e9c96f80010e7948ce1ca866ca45b0f347bf522ba5f63dd265fc001001632fa90ecf6f1f5a4db2901c1451d220e5c7c351319fc63dcc34e90d981a242367b881751f113f8e0b78f888f070fcc1c0838308c214347c4863902f6161c366875d0f053e6628a832d07fa0dea34fc4610d3e3e22578caf1062e05b486c4f93a4824d4c7cc45238a4644c27b2c3ad051130f661a80ae968f2d1c7a6839524052d1e1c683911ec925fe4bf8c3c955315948d34aa79722304c1698bd095372a6c5aa82e117512a6e16d82d7168d11d623a84710bbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48408c846119851aee0bb8f6f04ce44c231ccaeb062a08ac2b783c486eb0dd40bc8f6e8a571e4421a44cf872a0192262d2a31ee512460d8803900ca119e0e684478d961a2a20ed19b00724aa220cc121022d0f7e7c08f7524de3a421c4c16f1ee50c4e01380110e522b645d5858702423eb4133811685470ce420c85a11eca3e2a112cf6f02ee487210fc397073a3e0491c8f7e8227051408c811708e611e47f941039eee3dec1128f730b5a004402b8e911eea06c40818f8702662bcc97a82670d061a2456992df0d86031c18982a30a1a3df46448f891ef2044c21e8f82820708947b980271f12040c10f8f6f11b21e747be806f00da3de4193d09b1ee1087e2d6840500ae009c0088cfd19f6051408b8119043e09e42398f790a460f7a151c13305450c4e10e8f7d054705b454b4225864e3e1c2d68405044a0c4c7bc868305463dda193c0b50b5a10144a843139d221014189806500723dd2189c39d072e3dfc7c0852511c90a8e01392df255a2f0428682670d3a3dbc1358da51ef9089674880b50b5a10140088077043639dc262805d00463dbc7c086d11f0e3eb42338bab10ea421c7c1843d0a1a0f34248421f80de009c00881171f12099c081816f17b106b619c8f64822705bc859410387f63e041d881ac807b14346b04027804e3e049318f891eee00f474841018a2a018a01ec1131ede05e40138f8108d600f47b8802d0056018c28a8f8b020201bc0388f791f06086c20481f502b64dca080c1131ede05e40138f8108d600f47b880d7017200446808225024204a47d6826704d63dcc30d8f7d06460a7410e8cd10611018e6c390a106f500f60138f8102263dbc01e806304ce3ddc1358f7d1f1211ac0b8806d00aa0404350876126864b6c05c821f00223512080c02724c63e02031c02700c63e0201ec03d1f163ddc0898f6f004e3e0410e8f7d04d6018e9318062807b009c7c083fd1eee14540898f6f02e201b402a87bf0d424ad43988101007a3a44009800506f603f494c4101804e3e041fe81131ede05c40368f770a2a1e9a031c0271f02044c7b7806d02e202e492c8224804f3ddc0898f6f0a1e3dec0898f6f020209ac7be8e910546018c28680b9005a0e24205802706463dcc0948d61249a040c2308381071632fc9be402780c60e24294852b08160a8c2868e911d863de40898f6f020209ac7be832704ce00b400d8021004e00ac0088cfd19f60c2471c89671ee20e04036831287130a8c031850d1d863de40898f6f020209ac7be832704ce1074915838900da0c5491d441d80c6149c2908f8b005a006c0108027005633f467d85a11f0a4a1c4b381f4871348ac115800b223e1bb2193c2191d863de2151ce9107d6018c080826702263dbc016801b0042009c015801119fa33ec151812925763dcc7c5852b0a523ddc1358f7d043a0c8c057830912ce4a32151c2a3011e0fac031850d02263dbc05c802d17560e2c1c084610daa040a151c08f02263dbc05c868325da040c23082a31a8e3e12151c02d07d602e404781131ede1a0c976810308c20ec41c041079efa3a147bc4063805a041c1c184cf1f12044c7b7817907e23a44016810707060e2c1c4846102263dbc05c82a302063404926800100c50a8e01681070706044c20e41078202044c7b780b901360fac2038f891f063ddc0bc807104d63df40838d010242345c74881291ee5041e2018f8502263dbc02a83eb1f1205e42038f8300e208a43418101005a118407e8465070a3e1c1d58f7f20be3a42080c1131ede02e4016810107d6101c7c48f8302f201c4112846108ca3e1c08383b30709041e0808f8902263dbc1f58179080e3e0c03880550f7e4ad428681d91eed040674886391f0a00b4080838108c20e0c0898f6f0172004467e8cfb088e3e240bc8107249a1aec09081291ee609dc2668aeb086a0c9419382a28d77143435d4447805a04041c08447249e044c24046d5a49a1aee6b08f768c733e240168101070614341c0846102263dbc05c817907e208949558f7682033ddc7488101249a1a2435692b50716161e032800503a904060898f6f0202143e0bc8f88899f0ec47c2410182263dbc05c8101083b3a441d98fac858709ac0ea4113817200b40688f7100da044c86c850f1f16087410d8f7d1ef23ddc1508057083a0b0c7c08f89099e3e0c35d83f725a90b0e089850f1f163dec10e8f7d21b23a441618121240605045d58f730d120c5c36181948587044c2878f8b1eee161c10d8f7901323dec10e8f7d1782099c0688f710542034c1618011023a3dd410681f9116e25ec18a8317112606ac7b945878226143c7c580d11ee208747be821b1ef20a8486c80b90d9e4b6c0ab441d8226143c7c58f7704363de40da821d1efa03447b8850d083a1b54063450f9eee3e241ff8e9121b2015c0688f7100da4ccc99387bf256a00442878f810a2a00f43d38013000a099c1bd929908c2048408e450fa1b203447b8806d022602b406a80d3005a33f467d84c907161e7a264d37d1bb6143401d899686270e2c9be411382263e0c31c80d101aa0a66016833c82272be47c580270042004431c80af1eee015c0688f7100da02e401583f902263e0428a82991ee605a42878ec3252a3e242c38f78853309dc922866d1d21044e089863901aa034c0168cfd19f60a641c486010a42) (ReplayFast.packedGroup 6 0xedc6d8926908c24902049ce91000e3dbc0bb8027002204a418b92f50d121b0c95c400180023dda006c0071ede03ec7488053004e004413b8f731ef61edc6b387c71ee100060038f6f1efa05dc748936d04ce001c7b78f7d02ee03ec04d8e911f5a04a47b98277001a00f47bf8d751f020e5436a800100162abc032403d8076041c1cd8ddb0d06002c96f81d4801b3a4407d80071ede3eb47be80950126009c00884610c164da40ed827f1ee214342ee82470e0a003425a91cd06820eac0278ff0801b37dc003c1031d223dec0038f8108ee3e1c7c4800d0d061d0401e8f8507e20e7c08382a31efd00f607d8e91016a3dcc09986bc801b040c0038f8108ee3e1c7bb8e9101f604341cf8f8504ee00347b9821f0d8604cc01e410d8206001c7c08f8908ee3a447bb83130d821d140068f8507e2104a006c7590206001c7c08f8908ee3e1c7bd8e9108c203ec05a8f73026605bc0ca8315062e3df413d8fcd0c6e130a003cf7702061184003868325ae4b7c006810d0d76031c0098376821b040c23080070d064b5c0068f7701f64b7c0138f85016e0fbc1b9801303aa099c34e400d800e1a0c7bb810308c23a441ca8f850d7600347c440079d22009c0088007022e04849018baa800f3ddc081846104ce3e2474880fb07f604340b78f7304ee49142678587000e330c36b410d9d22014c03186bb1f0a0e549b78001099d00361fd92d701f63a44029837906f60e540068277071208a2081c0270022043207dc0fb02030dd47c440fb82063e1408080fb1f0201747bd8f771d22009c00881611ef201dc0ab8f7f00760e6c0838ddb197e1a0c34580710016143496f87590de23e0c85b81d5080e099c74280af1efa086c1358f8b1ede390434e82db218d055e0b08f7900ee040c7c2810101f63e0402e8f7b1eee3a4402980110672055c99980711f06101c74280af1efa086c0f3850d0f0632fc1c58b3c83cf03ec7c080711f06101c472415782c23de403b81031f0a03ec7c0805d1ef60044195815707063a1405783811efa086c3c1415786562b6408080fb1f023ddc2038f8300e2055c1c2850d2455055e74880531ef604047bb80fb1f02101c7c1807126864b6c7c490b30dd2040c7c2840b1f1616841158315015a05847bc801108c2079c7be83610c6e0c446f08267053e0adc0ea8f71001e055a1b0c4611d22014c08080fb1f02101c7c180710d421d840818f850d9a3e220f3ce9100a6040407d8f81080e3e0c03886a10ec23e24205937b1f1505860818f85020203ec7c08f7b1eee3a44029801100de06d476190e1266614349a8875f0e52041c7bf83390656384492383831f063e2c05685530b4205840f38585062a0b5c34a8f7c86573a447bb81031f0a1ca40838f7f01f63e041c583ab0625041e01d839b00c9040e08180fb1f02100c02e8e911eee004408383df1d0a3de41e1850d24723dfc01d832b0e721ca456c80610da22f02195c3dd01f63e0420183c30a1a0e0c19583611f063e2c008805d020e0f7c7428f790aa604041e243c386c23e0c7c580fb1f02100c008805d020e0f7c7428f790aa63ddc08092ad0d9e4e041e1410786c23e0c03880fb1f02100c080805d1eee004420c8ec307fa041a20ccf7b1eee0d847c180711d22014c08086a10e6e3e2c6bf86e901f63e0420184c907ba004428692390706440410f8f7f06563e1c01d847725323dbc09081290c723dca1fec1011eee3a44029802700221ebc3d3800504ce09ac94c84191edd0f7e7be817b1f110f7607d83b11f010d8607d8f8106c203ec7c0850d07623e2c1ee8f7d01f63e0459e81011eee11840ed8f6f08f60d042018e9119fa33ec3cf83df1ac21d7434f43df804e00440908279022d0f7607d8f810682100c080805d1d223ddc0088e851ef20ec49438e110a1a0f349568ec31efe4b7c01d868300ca0e747c3847710e90d861d88e10823f149483841019f120fc41ff83fd1f0903ee013801101f6023c1ef810108c2043608c810d023d03ee7bb83611f0a1aec748802700220f741cb8f870e7a03ec133850f1ede045c0a183891f11143e287873c8da3099c0138011024203e495040fb8e7a0d847c28e911eee1aec0818f8b07ba0e447bf889501f641ac74140fb8242009c008846101f61b4244acf7706c23e1435d8e9103b24b7c34186d70e621cf41ee83971f0e009c0088061000e3f8c1bd8f7308c21f2c43ac50f1edd1f2e0a181188e7b3ddc1b08f850d763a44013801107be0404230811f0232099c090873c8d7714541fe410182020fd435d8f8282030d847c28f7702020ff235dc3611f0a3a4435d839124591aee1b08f851eee3a4433683fc87bf0d847c283df07fb040c7c543df9eee3dbc1fe925902010d861b08f771d22004491983df072a0fbc7c583dd0a1a1aec7bc8077043602bc02d8f6f0a1e1b5403887cb1f06153421e46d580a608a49998ddb26de1a0c56c8005175603f40ea46bb9eee3a449198f8b06c20f7c35d8f7d043a1b542878f6f112a01d484646d59eee06d403783ef1d220e540298027002208a4999936f0d062b642308bab03aa048407e86d08d773ddc0da806f07de3a441ca8053004e004435d822926664dbc3418ad908c22eac0ea812104d61b4608c8f6e8d770fbc74883951eee009c00881771ede1aec0ea86d725be1a0c0328bab000e)) (q (ReplayFast.packedGroup 6 0x28aa2a1c2c90a9e21f42ff853d239914a622188de868b363c43a415d8c16110c318862d03ca03cc32388d9060a0c1c4a884b50812354c1a3815d1bee00ac1a2852909f2150c2cb46bd8d7a49f24b4c5f50c261e8c079870920f9022e2f786130f4628dc384808a92c7038c48f48df91be12d24a9c7f11a7e134c21288de92a3110c07986031aa61202478c2db0bea110c31886270c5a18cc37992290dfa18f46f8856d01ea12d42d98acb09060ec43cd48e5830a0dda46fc44301e6354c23f47b585ae1ed246cc44301e6180c3238dd5030a4752457c87d239922560798d3309b121f66a980f290f72a6c553487585ae41fa431cd3309a9209e2f785e916e91b4e05a86d28d1f17c434747f1879246fa3e5c06f22591f1e2b38de48f6f0fd4978425587de09520a9c56b02a5027e0bf87ca813b027404f47a78ac6442a39dc4090e750da630683688f3315946de43fd8ca20ff2281c5ed0a051d4630f875086d317a41b445858b0a263a3cac65f115d0ac659e82b107c91e460b890d28f17136c31583e0834f069c5a3839707260e3c7a541a7834e1e2c1ce83991ea91e2e8fd839f1e8d069e0d391fc8f13159c212835907c11e0e32d8e968eb30b4c39e413581fa04d23a2c5e322f91cf611b91448e730ef421283e08e6f3f4c30847058aea0c32374c12107bd1b662ba85f10b0d1b562528cc48da7101400746d19126003c38846cd8d7610ac2b1865b032f065c0ce8db70b651b06025922e8d7b243c80446bb8cb63a6a0d3c1a7241d1a7e34f8cad0af632c234fc5710aea32aa34bccaf196e15bc65a469580d6014c7fd468f89ce15ec28d463982de05b43da458f893226422c4c57118f647422c3c78b0b4505862ba81608b0b125424c848b12f90f76026835e83fb0f740fe8f908aa70a2c14180ec84a309441a1450f90c61d92267d27904e113262ba8ed4898b08dc6d744c38bd63f3c2d1447b838a381a238c0231ade0c344664419825204ac754440b8cbe195c14e43fd8c02163c321400387f2000a1efc04d19f20d7a1eec07b03fa422c0ff90a2878b0d0c1c0401d803a00ac07543c3813233721dfc04d02a90eae32f91ec871315c47b343798c02191a1bbc6970c8d0dd616982e117d90d861fb83be8657077c77b4313819e355a188c55922060a9217ac5c10b961e4215bc5631be50a8e45992771a3509ae2f580fb18d617bc5bb853f186209ac24d828b125109ae07d85eb18d614cc634853f186216d430a87a30ece37fa07dc5ed04d603ec3888a4a826b185409a86b10f5509de316917a81f703ec135c5e90bd631fc2da826b18f214fc61c834f09fe1dac188426b8bd217ac2998c7e81f715b413b85910b1e162413582a318da0adc61882f5062618ac316865317fa03ec188c7a9092a185217ac8df0bde2ddc41485b70b6a0c1c17a80af17fa0cac1108acd010a0a0c598820d03ba15643bf8310865717bc5bb82f517fa0b4471485a4864f15ac086431384ee162413582a30bda44cc62b43118f521be412c82c388b2185207dc67b0b4a0884566907301f50ade29f8276854719442c785910bde0a8c15b8893058621f443d8b5105f23eec5d642c3a1da28a215bc2a30bda17bc5b490ed17dd0a8e2b685e70546103c2d1878f0f2a1e9439187151b3e382c35242a38ca2179c38a84d309b20b4424382a18316305a13bc5eb14bd09ae4418c6e844b038c4f9421f81c627a2108c499091a316a100c42507d1079e7cd89a283b7091c80841a7968e0e6c7ab416189be209a0abc14f054212ec1de88f082a7187c086411784021b6412b410d8bca4132081c56f0b4504062b4850a81f714cc63440b7a2464b940f1879902a5024e170823701fa124c7f5408ba5ca053c25b405f83be448a01ec4e11d71009e1178ea70f46489a008c3f102f608a2007c21d21050036065815e8017254c4b482db05c2258a003c26b0d1e4b1c0ec4003865e3e7a000c0fb0002000c93a82768007000407d80b700163e0c7b992631f02001c7b78e911eee000c34192ed25be0ec459e8e1108c2143494b878880170fdc7c440039ee63ddc0038f6f1d2204a407d80b7001600049318f8100c200f41d880031efe48e4158850d08c235849268788801700041338f7724ea001c7b780fb1d2209dc3c38f728013090466840019eee00040038f6f01f60264748802700223dd40d8800d0d062b4c96f81d504ce002c7bd8c891ef200241918f730f3a01b419340099d2200447ba81b101f60264000800d0d064b7c0ea826700162b4c7bd8c891ef2001c7b780091c7241bc0b88f708017001c7b78f750362003434192df03aa0004748805302521b447b982290646002a006cf7503623a4401c8001000e3dbc07d809b19fa33ec03080651f5a04a41c58f7304ee041c2678f7f1f0204046ba833911ca1184238850d0f3e1ebc0d392aa801701bc036800b1ef23dc43f881d48013001c7b78e9100de01b40458f791ee21fc496140019ef603ec7488053000e3dbc7be817700124ccc56c930304521a0c000809b007a3dfc7bb826b26da1e9c2c382c3001a143402f800f099e36c47c08461042100f6748803b007900260048f74807b03ec74880270022041c0308277098900260388f83001200040038f6f1efa05dc07d8e9101263dcc13b8f7704d62514112803d0da64b7c7bf924d0d06) (q (ReplayFast.packedGroup 6 0x2dca34bcf0100010d561aa9002898f00dc097806088531a7c34b433f867e1f7a1ecc3e501cf039c1f0430f87b20c3c2148a7b0d5a10a453d834f098e2a0c1ec803314ae10e416689f505922884118918d0be61a0454844c7885229ec1ec803314ae10e416689f50592288411885f709be19d43b2854d1bfe291a214c54507b300cc52b8439059a18b454684c7148e122421485b50bce17dc2f985fb15062a445068a7107fa1abc1ec8a7a8d5f2124426834f09fe1db43a787150c86117c10e830701ae3e9c057819d09b10f660198a57085217dc1ec4429951a131c523803314ae10e416689f505922884118842914f60d3c356918c88531abc2148a888d5f00cc52b8a8d098e291c21c82cd13ea0b2451082310b7e1ddc3578a888dab15b466a46af951a21bc1ec44cf881e415a263c2cb0066295c21c82cd13ea0b2451082310c5a29c426386af14f614c42678789150616fc1de879315111abe31682cb059a00cc52b82c91442131c36a843913ea08c406b823d0de619d4356c4e11511131e21289f5046228d42f985fb1522283482b84c703161b5449986a79d4e39ca267c35909ba0402263c2d105ae2a44260c6050e2910a627084e714f60f662998a8287070c148284343878a14b2187c54d148d0576267831a82570e0c24241238b6e4a7208acfff1779020e0c09132809f198c36281cc806700cc0278a5a806700cc22c808281174bb409140838686022c04182d3046e18b416582c90066121c08a830f02ba013c23082cd07b22cd412c86f324521bf433290bf0b62322c2fa842916961a4c6f883ff025640021ecc3430116020c3168033090e0f621a2c71d068a0c6a1ecc2d3068a36d21a1c08b059a045416482cb009e00cc5a2862d090e0c3c5c0862d090e135c0c5845908522c12187c6030c8e1a9413bc18106ed05760198487059618c4313862d02b906461698db480e701cc10641758c5a100c26941658636243c11f41158516182c0198487059618b426b8535022a0604565827e82bb134c2ff814109062b2c0ae414189ae05040bf853482bb0d0c1d8853d1951020e02782c9142900ce0ae84a10c5a00cc26940558cd20592019c15d0516057425082c9009e020c953803321ce048423082cb0c5a33d48758175202e051c0a090fb090635c47fa907524c2408c02a90f7260601c41fb933282eb11840fb812102ea43740a381411fea41d47748191258240a20bac16d0329020e25082768067057431684a122f63c9426b90e5029e0484027846105920b2c31886270dde1a9c5658483248613042019261243243448e081750f2246cc35686af256a1d8467a826716221d74187821d232600cc041921b07b215ec263475d8e220a261d882888d4f043c87a80910e220c2a260cf2502421184241840323821e6c35390d502ea0fdc260875d0f963b62353c46102421e4435392db0f6b05c4867479ba37242a40ba83f71aa21e42377c15d0c5a128426b8121009e118437791f502ea050485a84830f22498435791eb0ec213061fb84c08ddf05cc0ae862d0942135c090804f08c20504241879b0dde49848688f5f2596464a3cdd0d51ed64b2c8ce46ef80da0fdc7ca905b00a63b620cac2230dde0652334c8df146e0b844fd415d809e0b340ae89e88a6b4394334415d8c5a189c31882cb05920b34027815d0f36249c319853521ca135c0c580c102fe060423080ed0f6a28a407184288f6b28444b18fe9208e3fd416d8f928f3720944108a670c06190c2a1c6471f6e1b4c35243458316135a0aec04f059a27a4166849f009e0b245328927142a09ac10f92848117013c1658a28809f0b3416482cb0a86057404580f3009e0d1429a8487146e28d450889e3124208c40718ee28a6b18c4313862d0c66439426b817d01810d16164808b0c5a12844a9404f811623c42508487059203cc0a782cb02ba1184166804f068a1e6c0718534868b013c04588f10942121c16682c901e6053c165815d08c21e6c1a2853593ee2784402880105ae1ed435e928f07fe06347ca434585920b2c0ae808b01e6053c4788487009e354c24e8631068a45d45114345a4fa3b8c1a287a30b7a08b41178a130e0e117c4fc834f0c161d4429a8a188f3724d448d8345123d013e2a182c9011623c425082cd093a35bc0798d531a7e0b2c22186310c4e0a746fb804f0f35035e8b68932809f022c25082cd08860b240798d531a7e37dc1a0862d01da40ec06b8ff1112a0f441e6804e91e318b4164895301151dd616d82d715f9101e5878b1681170b344f582c9142e022c30582c90596150c0ae860714e629c45158a6b14061dd44b48a6f090e23c422c823c8117110c25b84430592354c24284810766022c22184b50592354c2428341080e01742408487029e0b2c0ae903b059a18c4313879f045a3fc44a886150f4625ec4be8a17068a28aa4bec48705960b240ae8bcd0c2a1e8c3848d9b03ba021c106497b8e122ce45899027163925462a18a7081170b2c164815d0886354c2408487029e150c166808b166e2ce458389691625022e16582c90a860574243808b12a22f346048b87210249b49124951942e0d144b48b528117121c221808b1795239616990be820b05dc082408b811629c41a28a7291bf0b5c1698a0e811728d404589fa82bb18b407986030c8e057447248d9a3ce) (ReplayFast.packedGroup 6 0x451c25142a1947a29140138a3b142617f438a82d1083a129c3e7856d0c9a11c40a98a2512460a844f24471944a0ed62fe871505a21f3c2b683b513950a8611882a11d4e062c3c6863a854308c43534027804e291a0c8c56b24a9009e0c88027147e284c51d8c3b002e43b45b182370ca6231c30e879508e2130c623849309be107c87f90450a56173c3248ac7096e15b40a7910f189506465098027147628fc61d8191090e122c20e86031855064600b8beb118e0a840c88b628543220c91287a30e1223940a784b7086e312c27084c4804f28f400b8a3f147619448a380270f2a130c249841f054243fc822878d0f1e173c2f386030c921dec3d284b50ada183c1de8fc71851124e876865120ae124c26942a1802e1e54328840f083e168c82291908323181472f871505a208741838fa70542415a013ca3b1426194401384870916107426b86050c06062c818819116bd009e51d8a13147e009c2f385ed1cbe1c542b682d114862e5451c40278ca2183c3d4867b0b5627f40138a410c0233a41bc83770ada060431dc4cf0b4516ae00b91470c0a397c38a82d1043a0c1c7d390570316305c512459b8ada459a261c0170c020ff487f44a3802e17f46bb879505f243fc77c80d981b212e2249c19f026911c600b85c10b8e46a43ca90450e290436327861d0219093e2b58d8480f701ec7b4410b8a861c4206dc24f0216036a232c0dd001110be3c68f20883b005c8a385431cbd0f060ce9056876b3c841108e28829b3b942e085cf058a12d42d58150826b12bc301812d81e640848e640f18ace0fa204ac17d034501767fc8118802f1f4c2a7801680b7139c437402789be4a243d18767098a114c9744023865a1aa2010c4930269005e1da801707721f4a00bc849002e15243e94017883a0ed420780950042005c01180f100b648243e982850a9a14fc1e088030c221e8c3b38095050a0174420882f0fba20d44058499029a4ba426180271f32416202dc2950129008e20e8017004203c41da840f012a017402d87d3052a008c2a6853f24123acc805901320323f64096866d0fe6130c3f743b5876a10761478094878317bc2f58880876b200c1da8095050a202a1dac7d3109215241da84870bde18443d186f5012a20bc2a688dd10821fec165856b0a7e20d410781dd0d5a20ea1dac05d07760d242a4853f105e01f441a437381c64a120a6cf432055029e0a788e4814b15bc79040a387de0dca04ac7d3014a025424e8828812b1f4c05280950946212204ac81f029a1f7491387a12452029430684ad0f8a029c41a80a3012a068c3e9842520ae153441d885110820ed431d4287879e12d2053c023014e11920d5c22f0bea0b6c68d87b90f763ec437a8701078209ca053c50d014a121c0118813035614e414388c50b3618543d4867b014e15b4790853f004610bc45f8857006615ac83940a7804606ac2cd80a70e2220a2053c0230a1a14e446287ed014e15c429f88c2814f14fc05341ab8a7e0294230860d029a12ba053c60d014a121c011881300b61fb423882f105a20b5c4478877048e456a052c14d0046029405388c511921f9446084650356103c792841d1171232601180a5014e23140a6854f0a7e1fbc48381ab081e3c9446b841da44e124c3d4867b0b46232402e805b083a3d5c2358ed8883b017402d88cd231643248ae80fd0839233602d866d08d6427a464c05d1ed646743369212918b231429f890488cb14f429f88c88357008c052828703561194792859a8fdb14fc466459b8a7e22e2232cf2511ad0a1e2998549118106ae0d5842f014a14fc48041ab8bda02943e9805d07760d24159853f11e9029e05280230a72153446040a5814a21242a787d2814b02940a6895f0fc90296232814d014a15243f640a58a9211944b388f9014a053405180950932029c0d186a4814f0534051809500b6008400b81ab01d64012052c50d014e029447e859b0aea0a1c79288d492cf1194011854d0a8a22fa47cc023118a152447c496388a613124afc0a3012a016c24c92b103464012232cfbd0fa620a402e8fc4829b0a2c0a6428780ba016c7f2828708c61194866481b8bd615bc39b414d8046053440d49518ad6085a0a6c2911016257c4a88017004203c4051809500b605340c581a912c614fc41a49639026200c1178db505a20b6c4288893103e20ec21c848b1e0d257e14d884892a7194479b4951894a20a2487c65b0219128e251882891e3137c1b584ff1c3619f2086c565021912fe26f8f14850f017402d8286876b12f425f859f0c6e008c05380a500b614342ba859b11e211ac76e83b7076a430a478c02300ba3d6c1db83b524010a1e90a846b21ad060e6a980d11c7a060c14342b98bbe0ae40f648df8ae610442d147db8bc6188476d896680eb01d43ed48958c52134a413c2c9057508462f6882683cf08440f348218c3e2082426c65120a120862ef84498896112401842018ad608023e5c06f00e246ca3cdc1410901150e32885428f2747fc28547918c221e8c3bd873703f215623b0c5eb0ade1d7475788b70e6d1d762f58f0883c706d40f146ef9d923b7c0b58ec68d5f049434a40db82b6112c06d42b5830a0ad48ea4669812e02ac21a405580aa19a451146ada512364c77b469f88861202112c22512611236246895f0916255a246c48d0932)))) (q (q (ReplayFast.packedGroup 6 0x1c442b68651004e125426c8615081e15525b4c50d017d079e24384db03cd2d9e5988a2c96b32d641108dc496cb088418c8fc31ff92d7e16b885896a715c439b4b518bde183c3d1877b1f42138442c8fbf223a0b8445b4b4b945a28c41c48a36968f3f0c2d082f08b5703f4879914486070c0c18085aa968b0c0c1bc48b98c221eb439187a10dfa0acc5188b45117228725a2c58f03e63f6a3b5d1d10ed61ea424c8614917317bc59b900f05a641dc45c831884ef194482b82770e291ece43d87b2817f280c5158a170bde0b4c11b86110f461e8438486fd2442239405f9076967307cc5454b3792fa0b4c4e6873d12312cd60ee925a95fb127457e4b318ae20bc2155c23705552cae315862d041d2c7664e8c99194a2c5e2bd82f0962724246ca88fa8f0b1e144f84b11893a150a048c49d06fa02444af4b0f940a29dc4e98a4f145a2864245897c960f282c54389d914661cd450f41c183d60702582c48b149d2bf62218e6e931b197c0cf8faa8907122c24c898c8863180420e4423891627fa048c42301220df64498da50e210246218837d11261c4424e809109052be62f685ef16e12bae4d7895b05b625c205fd2ad04e605c405f90db0d9d1666202859895a717ac56949b5893226d21ecc40907b1263e1208e34876b263c5c8424384860ed2569c5ed0bde2dba566c4e712d325a43fb488391063f5215ac2b50e292ade55b8c0d00be2ea2565c5e30ace0542563c2db1c2d2abe0768000954f224c3ca87f28fb7181c3ed4a9b8de61bf49324a1185b61fd24cbca2d117e28624c7cc1319422b9c5e8897d83be403a251c621094628f24bdc5ef045e45c24b4c4551d71259e45f8bce83b701fc0ed827e92bf212426a494d819a03aa488c605110122b6182858d20f1156e0ef9155115a156a483c449096924161238e34920315a43a648fda1821f6220fc41f09b104462b4821680bb09f4088805c91f3212426c48f5a4d6033246bc605119923562459168919b0c1c32348c98ada41e2463c2fb05fa02ba462c48b093225322c7c48b0b1d003e0ce800e8a8719442a148c380fe09fa3d9cc0d1c2e304a3adcea11a351b8631084a2888b0c4c4884363888a0d8a1bac6e10eb60dd451f89e51c9e272a1c4c7a124521e8c3bd83891e66385a35ec0cb01d50dd652280270eb60dd43d48a3f01261af4162856b215a290a3adc02718862d9c2f786e1165608bc9408c4f08ba0aca370c28f0d7b28944fe88c1148a0b6c18681158ae2290a049ca4700eb01d404986bd090e28f424c811507491af646089fd012601d493e87a314260b84947856d0dc21af451e46e18e12272c89181df14851af621588d0822b067c906409380ea024c4608a3d004e04542438a2502ca062c906409393fa009c08a8a491426024c512447f81e6110c23f8d3e81ef0ef469f4093846e489437082f10d7a43a43d987a307fe05bc04980f70e121d6c81347b3846e489437082f10d7a43a43d183ff0e121ecc813447f89624084241847f06fe38421b9c49906e5029e2b88fc680eb009c51d807518aa31046288b65177617d417088c30e1e029a461c7c11c2e3132053c2e10bea4b940a780f3185a313421c8e1709c213143dc4075947623144648027014e121c24588cd00ea231c615407585c217a403a870f0f82230a03ad2e5029e03cc03a48cd890e231c5af48c9890e122c5d988c781e634fc2948d530682120a053c487177a30fc24c80a721c62612462ca13118227f452282e124fa1e8491485e91187385c52148c1804e292245fc2e1046e17a417892251b021e8c3d086e102de1c2437e83ff22463b0c13840a796ce2fb42458375185e1e8c0798709014d22e611092fe86eb184411f85ef16cd07ce1108fc2822b04545a6811506ea2e9208ac11505a63ffc5b341bd837a07ca447c1df1ecd220688386448ef31d943bc8f6690ef1804772486f8ca23ac429a45438a86190a42bc56d1cbd2146324818104d921360bf811c9093026c05581a2908346543f9483b8b2e192241acecf223120be182884c868717642ee8342804f009c51e43b5803a0992013c027076a053451d4075948e122c51c4017802e01d2410c0171041112600b84488a87005c2a147db802e1f6a368c0170da11b4e00b86d28d9b005c3664313802e0c4a1b1c01706c5003e00b800e9053005c61e481f802e3bd2409c0171ba1202e00b90fe9007005c73b47fb802e3bf23f9c01720891fbe00b90488fdb005c84447e5802e36da19dc01706751f7600b902485df005c1774245802e09123e9c0171f4d1f1600b8ff08d53005c77846a7802e470231dc0171d0916ae00b9014899f005c6be40af802e02ba018c01700610ed651e83b50a96005c26783b522961b32295c2ff1125133e01383b50c9e28ec21584d30d02399c09a44a3858e179415b44938ca2399c14e43b5944a28f452284930c9a17840138eff0769042e00b85fd093e042a249ca3d144a009c249889306060c041688a470ca2009c7338017103a27f47d384d9031636d2249ca3d004e28fc51c8651087228ec5238a45144a290c2f6848b09c2399c30789fd0f521eb475c867b0e4627940a989cb032f0c74911818b099d009e013854b1476009c51e80170ac6193c8a3842b0d021e0c35d8471032e12ba238c603115d0a866e68e5e804f28ec01382a1147a) (q (ReplayFast.packedGroup 6 0x1ea43bb82df12e625ac21c826989ce01441b5851d04d20f4a16fceed0c1e1e840dd88b90c1a12bc3a980fd05be154427d843907a615f4517473d9fae117a2bec2531dda183c3d184e706d613145f58ba50dd60024849909485bf151407e860f0f421d4c91487a30ef61d9c21c83d305be2f9c8ec8c0a85bf01441b5822d004e01d45f682c71c6906ee29f82df169e10e41c58eed0c1e1ea433d877716ae139c1b880510a9a2d6c3ae856f020606ec28d81d521961b5a16fc53f07163bb430787a90cf61ddc3d1877b0a9a0b7c5f98bf709ce15bc8dd81030a320fb491f908685bf15347768549145e183c3d1857d146628b430787a90eee139c2b7851b00ae206c3ae83710f421bf47d08761217a0b7c39e48bf92da25ec58d46eb89ce1d742b7881b03661e4411186eb039515f6273897712e210e42be48b98c1a0a72441c4e71b4115f62628760826f03f40108137031a376a1b8c4e70afa0dc428c4465925e119450e487b8c1e1eac35887a10ea603f42378137065a123a40fcb6d227e2a7a3d9cc5d13621d645e945ab94f2276423d89f28a071d4c37e8a31125e29fc52980fd06d611bc2d585b905a20b6c2818a8b0ada1eca2cdc59b0b651fee50589ff00b6281a3ebc67b0eee15bc02d8f2113991ece32886488f3f0c2c0f0476b971a2e245c5805b16d9119623280208eab194419346d58c062c421bac60d06e901d630680748ceb180c2a143478bb20d1a15ac5d10569163e3018e628a5b194446b40c381864262247c0531cf112362fd8754868f0d1c19e42bf857e207a241cef30ff5016e2fb805a888b19442aa434393c627cc59889f6842b196c75b41f38b9e0d0a05fc2910a7207cc05f8205042908662b587d6840b0b342b585e502a2002452d8205019d08560f982cd048602fc004828f050614cc286860d04320852122cebf24850866303856b048237ec31082cd0bca0c9c3308219048a007c178c087009a3642122c6070c4203ac222802d0196032470980ab1976490c24e86a307ba0f8210cc56b0c42110c07980cf0bbe4084043804d24861a8c1f44215842218443d092290906002416682f1169608140678a0114c22cc453342058ad60e02067d10d01d502fe147853f0a7207cc14182cd0a661794286856b042a2f2410b824303ea441404380a9015a086405f8607019e099467680eb062600b480d879f0909033e30385db040a091205fc56b05060b342f280cf02a202fa1c0c087042d033e30682830ad608541ba82cd1792085c12181dd03ea02a405683c3023a021c30685850422183c3d18709095e15ac166848d04ca03ac01680cf06be0e040d383d1096a28545009153224608dc6098b75183d12361168261048a40143f8800b054a285215ac5dd056a12da241c2110c1a120c2c7848d1fc22b1c7ef41f38a6614e4148828303e511fe29f84ae85e33f54241860f0f421d4c37e8a79146629544988a8714162a3c23f80fd05e2359416d83d304de15fc31c90a4876b138415984530ce907ce1da81f31faa183453c853f06ea11fe8938a86876b0a3c0f983b514de11fc1638dfb07fa090430086511dce2d14057842d09062be430787ad0e4618341bc82d114660c6c29f818b095e136a23fc4830c02183423f827788623ecc13b447f9902300c5be8bc512fa2b521dac1f30c1a14fc1ba849514de07cc441860f0f461c2423f83b504822c1a23fc709058e2c1a1dac1f30e12180430e85e504ca0efc5b88b0683e70a0c0f94389892a122c617420586fe14b20f9c2910daa14fc306837508fe14341da848f040a0a3c108860f03e628243d4867b0ae20e245aa8f21154114ee5a3922313ad08163068375091e22fa03dd2230442103c18c82d10a7607746c5807b0409123e108848f093626444c4898b071208fa1dac60d06ea0ed4147821112ae183c3d6872310f61ecc4ab876b069e084445c43b5876a255e247849b132225944ab893d1312262c11b82e103be15c42708310876b0a3c1da487ba4fa1e8c3bd85e910b215c47df887b15323d9c7d0822103be22da36ac53f0c1a0dd423f850d0daa0a3c24a88bf24fa1e8c3b38b6f03e749f43d687230bd2259c1c489d703e628c24b3d27d0f5a1c8c5b38ae103e6303245fca0f0bde183c3d18767117e29f236ac495051e1b523d9cb4916b22a8a3b5d27d0f4248a42f4887b0f6621644b343b5876a265c5ce8961069e1daa4cbc5ef0c1e1e8c3d68b690e462bd45b28c1e8dab18543d187670daa03cc0a78ab7132e2dbe50491d91409265e38492e5132e28745b4c76723b12ade3b383b5117f476454546d58c2a1e8c3848a01142a1b5445f8ab716a2300236ac5ef076a449c545447f85060a3c148853f08fe1b545b483fd0482180416386511dce37ec5a2861d0bca0f14013860d0fa612bc5b781a696d712bc2184b6996d6009c534912714d91b5623f86010a7e2da43288b730daa28245008e5f04ee1c541bb856d081e06142d184b90f1a0ef43bd8fc7161d1b562f7860f0f5219ec72f86d504ed2dd630787a309c236342298dae96e7125401345558f5a1c8c3d4867b228511fe148828f0c0214fc30e855508fe2dbc5b8c3fd058e09043288b451bf6180477387110c3a17943e984d9099e0f8c65d84430a452dbe12085e5077e002223fc60d08fe296a2aac53f16d219444498cf50106) (ReplayFast.packedGroup 6 0x1ee2f780a1019e183c3d4867b00f60d4405f8a2d14f2274c0528a7480f717bc067860f0f5a1c8c3d4867b0f461dec37287670f42028401091d923a20dd41a4810d08ca0ed411b818d017e06ec04881d31662277403d8a22837729ac4e880a514dd06361a188070daa27aa086c5ef019e183c3d180a10042043405f848f0ece47642378374821b17bc30787a30dea06344f140cf819e0d4405f810d08da28b2086c0cf06a202fc0108a6914ba15343708470819f17bc08691270a9a033a086c5ef0c1e1e8c3b391d908ca3a92050c1bb04720dc405f810d01422c745988a7c814304341b880bf0c1a15440868371017e08e40108a6901230284048410d86e202fc11c81bb021a11b653a8b1714f90436086837184720d4691287a30dea485c93989ec84ab18342a84239837648943d48021006617bc893846d017e08e42a6856b06a248943d4856b0bca00cc0a8837081c3011c2b7875d020614640d980e104a911b623292250bde449c3d4803313ca15ac2a689f320e615bc29f89ee88cb48943d085ef07ad06ee5168021006617bc23280bf08da123c2b2854d0c1e1e8c3d4876720e647640dd448f94662d4451b446d88ca00842f7846d017e1534237c817012228aa236d127004d11962f7860f0f42278c1ebc22f07690f4e2588a5b07ae384469f437194de29ac2b58136814302841be435183a62cc499a907283a72a3c58b8a80837740d45f6418d91ba2722010c0211412008452981d30376063405f8ad30042183c3d0875306a224bc569860f0f421d4c37e860d01fa1d641e98549095e15141b8836b14fd0dc65628bb918960024110909321610d4605f8975182a0f4c1b5854917d106360dd80bf004228c4529818d06a21834569860f0f46294c21c87ab0d621e843a986fd0e0e03f41e9855106e2002406e873d019d0dc6049836b0f650636010892f004206ec05f8ad30c1e1e8437e81d308720e2c51887530f5219ec3ac80fd07a611b402c83fb0a9a20f44eb8465150e063491e922286a326044d889a9069e01f20e9c021037602fc0e98ad30c1e1e84521850314d9074e01081bb017e2b4c3078a310f4248a416685e50a9a074c62e8c610666318c2b5815118b1074e01081bb017e2b4c3078a310a9a1e8491482cd0bca074c4d889b7066626ec2b58151133d074e01081bb017e2b4c3078a310a9a1e8437e92290eb2074c232818b14da109426a41d3859a179430684ad14fe2a1c2b5833302a22a2a0ddc0211412008430a811d8f461bd44f8803d915249ca010c1bb004200f445c80bf15a6183c3d4867b03a60d442a2811d15a6183c3d487770ff50d460e988b9017e2b4c30787a90eee1e8c3bd803d004215a42a287fb16c22d8c77b82df83ba469a0e9c8b9017e2b4c30787a90eee1e8c3b3803d0c1a008425781d313fa47643c18b8283a72b4c1ba91270ed504765b08a9d014a2d8a01ec60d004212bc0dd92250f5200f445c80bf023a074c16f8a550fae294216fd2250f561ac43d087530dfa1ea43bb87a30e0e17bc13482df16620d445428a5f14d621bc50d4351a44a1e8437e897d0eb2250a16fc43913661d6407e8bd508de002406e873c84d310e42f78268823b22e416f80bf007a06ec3068021095e074c91282cd0ad21ea43bb820f023a07741a88a550eba29421a8c0fd1262016c49641d3948a290449181d314710b7e45c80bf007a1834010855084731e8491487a30ef6009c03a8a49131e29020ebcea313c9047612981f70ad2469c0ee81d70236047471e8f1701a600ac05488a483af4254858909f1db206c435986c50d924b7c37680c70eba089a01ec545037600f445c80bf244a1e8437e85ef00422cdc06781d7161e1b8453441d78c1a12bc6c683490f06158c2f28a1714b6188416387b1034e400c1c240cf894601d201ec8b9037648943d187090c1a008425782cd0aca454c10b8b23010e179416682b7142e296c0678008804306ec01088b9017e2b4c30787a90cf6153401e8139940e27140528a0a807b153445c80bf15a6183c3d48021059a15ac2a48a07141604dc50240218042249401081bb007a15342a480bf244a1ea433d813914a2295405289cc82730b342b58a5514a2293c09bc56f20e503860e486cb0e5d00f601092250f461bd448589e6804306ec01e80bf0042153491287a90cf624c449680a50eba24640ee8bc88043153401e80bf07161524010883714ea10e491287a30bde13846c683511b5e117411d823910f500862f780fd037648943d08753087211b41e983fb00b202fc3d1877b03a601441b78b13047608e409b8b1d0c6e00840c681d6804303f491287ab0d62008409c80e1091d04de2f780fd244a1e843a9843908da0f4c1fd87ab0d6236341a8845d026d00f621c82df0a7e15241b8894f007a269a1b8c4e71d72246a16fc54d037614fc91287a30dea242c1c589f313de074e07e92250f421bf43ac87ab0d621ea433d87770bde139c1b880a50eba15bc28d805703a6217472a818d0dba008409c8729006e01920ddceed0c1e1e8c3b381bb05be2d348ec8b550a662d345a78eed0c1e1ea43bb8b5700b615145ad42df8c1a0b7c05f829c85bf1834776860f0f4606ec25787a90cf61ddc3b382df17c62fcc8ec84e717e222fc129854517ee040c2b786eb0a320e5478542df9dda183c0dd87a10ea6))) (q (ReplayFast.packedGroup 6 0x244545924924c9024632882b50c020ff47738eb1015d013e010804f031a081404e80a10242128414885ef0c221e8491487a30dca036c79180dd0122369c05f40dd93ba1ffc33a40db88c227cc4228675023902860108291013a0084102818d024229bc4e8809113d5027601082910042013c04e856b006608142f7818d0c221e8491487a30e12036c56580a101ba3c8c8a98a2281430084027818d040a027406d8033159617bc30887a124521e8c37a80a11e4627dc42a822f24e6299c22c8455088634fc75c80510792137454287eb0fb502860108121009e0634102809d01b600cc56585ef0c221e849148461023a14cc050411d8bde18443d086fd24521e8c37a927301be210c54782db02ca346c6f8857f0e55036e2b5803301b6047206ec5ef0c221e8c3849153143d036e2f185ef0c221e8c3bd86f50c1a29bc4f58a5b1d3e3bfc93984430cc203743018d3f01b63b6c1de83c9237600c416f8a6a813b00841488205031a013c01081bb094202742f786110f4248a411c8a791e4629f211cc5ef0c221e841da8457045e0d0a04ec56b00660544449809d0ce908162a28021009e08e40108291037727ac0a98a68831b0084148804f004208140c68a2b06a2128423085ef0c221ea43d0867b2452152451988170cea14cc0dd43518bde18443d186f5139228b446e89e2831b013c102818d145600cc56584610bde18443d487a10cf648a42a48a33037628dc2778a291c2e1fac69f82d100aa0f2415f42df89de1faa0c6c04f040a17bc51682b3224e0dd422b845d0fee063211cc4a10f05013e0108291009d04762f786110f461c248a98a16821b36547888d8a809f04340278239023a09a624a848b16510476298811c8473013c2f786110f461bd409cc45924e5013e086804f0a6604762f786110f421d4c3d487770a92279c4f2826913dd013e0868239023a0084090813903a614cc2f786110f461bd49399199009e024416f41d3894a14c41ac8789084a074a027c0df008617bc30887a10dfa08bc13a84fb08aa3ae402884eb09da20dc02742df8bde18443d087530f521ddc52a8a4504d22a02048c5ef0c221e8437e822f04ea1eb439187a90cf61e8c3728da7063a3c841108573012219e211cc9eb021a17bc30887a30dea49cc3d0853314d6139c22a8da082731514086c139021a08e42458b2c847317bc22b410d821a2c1209cc11d004204e411c89ed0bde18443d1877b0f5204842708d8d1b2a0d2416f8453068627cc2628651017e27842b582c91b7641cc2e08f1285bf1dec32d842b0ac6166c3d3423988ca17bc30887a30dea49cc8cc822f05be08e453c8b3108aa29f44e980510ca215543009338847317bc30887a1245220b432d842b0ac608e216fc5ef08ca18443d186f524e6466402187a10dfa08bc13a81f701be11544188eb909d613b402742398eb61b3453e413993d6119453440bf8bde18443d687230f5219ec4e18801063a3c8411080be81ff0b6407f8272823b04e42a485330bde18443d087530f521ddc08e42058a8a04e609c81f1852200820e9d0b7077504e62f786110f4628b4159845d0271054e2f7861107ae1e8209cd00713c504765128a2704d228ba010c021023a24ba010c021023a2472010c021090e17bc09c811d02a618443d187a10e1248a40e981f10e6a24a448f892710de1e0c49a8ac7126107c62a4893a83a717bc22b892a82730084306811d027215241d24139823a04e416685e5004224a42f786110f461ea449584e10566113c262856b02a2247c10a8935215a24c20a9c11d124104e6010811d123617bc30887a30dea08bc939810d242e18341d2853108a20144496410d8bde18443d186f5021a49ca08ec4990041043622d82b281ef187c48740e199c2121205fc3190ae6024616c92ce807b232c8659108804300f450480bf0a6600f4048802101ed02fe01e80910042038405f80f781ee18543d4867b027103de01e89fa81c318543d189df140a11ec4e240918a8a00f430a854d0f461d9c50291d913f9008601e810d117202fc0108033012215a45038a0b20c61ab2048c03d021a22e405f80910042094c0fb84610c2a1e8c3d487670eee19ec07b8a07140a280432885eb09ce474487c8d3f01c20ef40f88ba0821b22e4048803d0cb603de0a98a00812300f4501408381c645d203dc5711f7e216477090a70b4500f601085ef00f6183c3d186f50106024407b803d13e202fc086823914d904362f7860f0f5a1c8c3d4867b150e14ec54540f7812201ec041802101ee02fc53685e5006617bc30787a124521e8c3848a87023a15ac8a98151021904762f7860f0f4248a4543820515160ccc53f410d97a60ccc5ee408380f6008407b8091021a17bc30787a124521b8432d856308561d6c545889320ae020c67a410d80f629b207bc5ef00f6047430740cf91ea03aa048ca3100f717bc010807b117202fc048860f0f5219ec06780f7021a074c5988a85014a27720ddc811102a289451b91b511be3b841728f94819f024445c80bf00f60084306856901ee033c0e98b31150a0b7c35640f7812222e405f8021146628bc07b8a28821b04340dd82398e220df4202884920ad06ee5358a5b01ef03dc288410d94de1c441be8567013610141ec40cf806614cc2b485e302a215241e940a18f0a346c5a040918a8a) (q (ReplayFast.packedGroup 6 0x2af45d785750fbe425c11b87b90f7a1c2433d8ecd054908162f887df0aea1ee43de867b0ece169410284df25d2097c1108ab112c62a9212fcb5d12c62eba102cae51e4230420c3d0211c26061c15e41e18a7e024a0dfc021183a2d7455e805f175d06f60108afb17c232dc6128ba31fee1c6a04ac021040a02546518ae5171e329c6088f8d1a3503ae15d818524ad024e14980930aa102566088b8f05b6329a049c28f052603ac004830b012a1144148805503c200840df85dd04be024c2f2815f08c9024e1478293052202540758021037e176c25780931b92299407990431a91024e1478293052202540758021037e097c2ee8009061601540f084af0c0e1794292809319ca012c4a8830b037a28845468a911512389c4ed409381260154185844f04c72a345488571151108161e08ca2837f0024185805503c212bc2f28313037e0d8c29141bf8c0e37242ec845682eb305c51440eb812a11441478293052203aa0afc2870d4503ae13182610bca06fc25780eb0616024c02a81e1062608143518021079e34fc53240eb895e007413182610bca18846fd83d30626057c00d80ea82bf181c0af85d90909057e31086070bbe3724221904302bd0256228828f05260a4404a80090a1a05d42ee8021012601541858367079211943f884b50a522cf20bac0090616024c02a850d0bca0994010817506cf29943f8835f009614a42c29177237a453416f8fc082eb07841e485210a4e05d41e283630bbd0256228829105260a3c04a434d937226f42b889c0812b09842f2809500420c2c049805503c206fc1e485210a4e253402480cd0bbe007c1a688ed06c7110c532434d8126015418581bf06ea218c1ec80f30b090256131824304c217941298dfb0042291c1e98621037e007c2868363081e10b4211809503ee3bfc2b584d1042e01241e880eb0b0a4a1c95b83510362031c36793810d8e1acc1a68f4c812b0f4c74986bd012a01241b385850c0e1a7c5324367a56e0d9c41a81ff13b5108e4dc89bd135a27042c4834f13590d8e31081a70a42108c1b14471809234121b1c3e9034e0f840248363167911b6097904688a30a4c147841886eb0c2c02a8374879311b422883c888df474497489b088db475c79c839723b911960108a6488af121443e8a6488a30e741c78f3a83fb153425741d196ba25e455e81fd17f1072e0e5800503a1113e7a291df073647ca223c021085232bc60c8d1b172d108e31584d28833008453844118cae0c9a1ecc3e324c208121ebd1ef1e820e548f2437586ea3d02095ce13015604aa0afc15f1c250f4e8108cf105790f267a0839123c90f066538571193d0eee24c89a4876b12041d98484874b2e64308413b827612121bad1ef07364772189c52108e903ae30380eb062625340648521090908161ba820507220e6c8f14375a3b63ce41ca91d686c7244c1b1803086e324ec24b894886cf3e7420c8fa883fb03f40fe42059e760e3479f41bb840a06ea1b2c4470d650d860d087e486b340ac092909e86a30d4478c401f805a007c0754351a3020e448c541a5813202a40d24035806e00d4000420586ce08121a6c34d071e0cb47af83611ed50d367a98f59065e0d821a1c5710b0d0b7e0d89111018d08e62f98eac8423151c01342059846314a0f8c56f266d074e1a78439231906fe02683dd005a03aa0ddc365189d043e30584a1021e1a7a0cbc6050839063643c861082cb181472f411d8ece1dec8e88f2b1f8d02862f4809d8ae21e42033c52d07fa20bc3e983c1015d013e3f887c48043013c504804f00420284033809d0942280469f81bf077a19d450785330bd245843bd87d9140d02760108291009e27ec03380a10042048404e81d3023a282c406842313fe20244e289fd0bda08842848d410cf2036e20880da813b013c033809d084618543d485490a661ddc3fd89fc813b013c03385e30142008410a810d0a5e084430887a113fe277c4fc8a070872027208ec54500cd04368a586cc80cf0084148806701bb013c50240678042013c0508067094228043c181bf0cea03744ef80dfa27e271206ec56b0066282c5078fdd2361019e050804f0042037403387a30f5a1d9c39191d106920d3c4fe84a5084a0eec2a6853f216e1e2c0c589fb138a0c742d540dd809e03742f689fe81bb013c050856b03ee138430882b3246a1e8c3d08349008e1bd43bd845d069e0d341da89df101208f44fe82350e72043206dc16d259d02860278a02813b139c83d40678c2217b440f8b02809f0284033804f0bde18443d487ad0cf61c8c04e80dd13ae036c59c8a8681bb151406140db832e2a1a061c1f100ce013c4f88a77017f44fc4eb409185c21f7a033c1f103ee013c4f8809109f602740508067017e2872033c5ef0c221e8c3849199045e4a040218067244102fe41e85ef0c221eb439187a10dfa48a43d186f50bc608bc164821515962a1c545833305b6346c6f89265063615e40b581b70f5d02860278a6c813b013c5184091809e00845188a6d13e208bc2f786110f421bf413a87ad0e461e8c38491992502010c090883d14ee070c0488a1d05a62394910907706360c6413981691c8e144c36e84df01863682048c5ef0c221e8c4f8822f2502037c8cc81c3107a20fc3d086fd04ea1d9c02182c90432117427f807d14c2138c53f86670d9e) (ReplayFast.packedGroup 6 0x276427090f91e5a22dc88e409d847e1e8c3b385e91c9e27c44f984e1013a43e2140c009047e1e8491485e9064e0cec17082ad13ae385c4ec40bf801202fc14042ad847e1e8c3848e4f13e2017c4ef40bf8ac610ac05f856d055902fe2158563047e1e8c08e80bf13e10d1e21588d285030c54140433d93e6282c11292728677271c72789e0864f271472789de8627181411b4307a27e273a15ccfdb11aa44fc46241c189ee0702124c4f704910426204834680bb042402e424d97360ae20e0c24d03810be6468856d20e50bde2458fee85e30cec48342e5848e230c15e42c78c1622ba15dc49503750a4e0a184d885233f242064283872a12420c1c18322b509de192863484cb07743ae425f83320d82122c65305e60ca49288687099d090e736836c832b0c5c0ca4241876e12a2102c1450fcd07f632d912a83cb125424c898483c31814183888083a31f4c182871481c31de487c4015866200543db40938ca60bdc82840558c06110c0f28647043a165c2c7840922a1007e21c8a4a803b194482b814b09a5003632980a901560be441d40098506007c29e8265052200240798055052200242f281d10482110c6ea801f0c02188481082450c0203843884009812601540048a71003e14fc5b54009812631c40e88241058e002400e862100aa1d5400640098012074600f853d0506024c02a81d103c20a3c53888930ca203cc0c28cf483c3081402a8651051e007c34080930c3a0c9c15d41d1803e14f40e84067a28e019a0e8c09314e2007c14180550c020a44147827704c9007e149801e83970d7c81e401f8506007a067c7d307c9007e0e582c70c42179402a8f9700aa0744301825f0396090416386210bca0784148856b0012090c00f80cf09f2375422182f083c30a4412f81d100aa072c12082c70bca0024121801f03fa07820e8c05503960b1c04985e503a215ac0a88a7083a3024c538829100aa194414780930396090416382e507a600740f08e9310de1af4257804d009210941f19057077a0f1c0c583c30b2e07bc32481d105a22a0c18d871d0ef62a248dd8a8c85cb00240e5425f83960b1c02a8acb04bd0aee6028c87178e2dfc56b90ef1905072e0e5828300a90a1e252855084cb024c532425f812629c20fec44309f237520e5c28f01260a0c0e581fd14e21c44449858d0612060435d41cb812629c40fe8283051e072a0fec28f05220a0c0498a7104be07f43c1425f8ca2299412f8135084a415c42483c30b2e214212fc651083a1a942e792070a6908ee29b8596846f12942a14205812631c20e5c6510395078600e800c83970df444980ab19e9072634b900c837f102406c41bd884a15420c3c1031e621442095c5751e4104462d180f7881e047204ac4c10a5a05941828d8901b1024e1478283004101560498545051e03dc04a805481ef04440498293030e04ac07b8a648257061c0958293152104ae1498187141a06f41498095030e288454488471096276c0958a7a837b0a441498933030f0a3c0104111851e0a4c0108c97051e0a4c04a80211e5e024c1488c9317962e144778c8f134623cc2fa823702562b7455481dd0222448a095c2370bea017c0ef81118e161c3c3fa87010f8215fc8a2827324f603e47ca409581261b84228400d9d26025400640eb9df644e4889912922420e443364095815207bc075409385260a3c0108a8d051e0a4c0108a9104a6024c27d828f02220c2c14980211e5e02540c78429229e04ac0fb81cb0d8a4b7c2b4828703c21f7c3dc87090ef6469c8bc81dd1dee25149108bda8257008479781bd030e04ac3ef87c10e460c6411089da830f008460e8b5d037e15c42fa8796825700845cb844715da0b6c7c6411185260a3c0108a9102221524049411180120904163828f05220a4c04a8111009a008435e82bd24ae0b440ee81e10fbe1ee43bd8ef7151104461478021052607241ba809300120a4400f82c704860a3c0108293012a10a40c78241030e081408081110bb2173402486bd1c260af409580ab030212bc2c2833d097644e47b690d702522662102c02108523a4c35e804903c217c42c3840f01e107860108a8283930a3c0108293146902562998093851e0a4c0f08021085207247978093196232b46518c21173e32dc5ef84e70be242443fa87b90e121314472843702ae321a049c1e1051e0084149842903920c2c797818f012602548a781f70716094c8bc8f4500720d94032409580423cbc2148095037a097c102826515da32ac0ef8362839307841478021052610a415d8bc903ba07246588cad194630845cf8cb70be228420e4c28f0526024c0f082bb179207740fb802108520e2c12982e5196a32bc48b8ca7122a30945d184e71ece360c2fc877d0ef61c9438087630f1a387c28c851b0206011c19683ef0362072436292d721be08a4051823b01fd0b96147829303c20aec5e481dd03ee0904163802108520b94189836306ce0dd616d8a0c86cf17c43fa8a8886c72e5c65585f514210c4e64f8c9b171e139c79192b322390b9614f8021183a30646088b5d116222d417287b90f7a1d9c3bd867b1c3e3bdc45b85a485cb38d43ef8c450ef60b943c690af02050aee0108a8d00422a44143802115062a2450689db1e46499c0524287804228d2132cbd7156215d43ef92671e41097e60c8c1116ba))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c17440158ad2005401980c50bc618d200ac5490a8e005425780ad852a0a2c01040158a66152402e84f1070a17342ed85470a8a03142b485e3002a02b49298369031e008430887a1245203047f2863d05a2099c004828b0aa609fc2c2807f20da48548cf90fd02ea0fec69240c180120d1c1458553176241b2056c53300ba141c2798545015a008448881e105fe0c1480f826d1786165c20484051af502b62f18190802b01742e6856d0c8614cc02e85490a8a0aec0dd856d09e20e1428384f3001215a40fb8015041a085c78f82c90042407c0fa828b0786154c15e80eb07922bc481f401580e614cc02e85490a8a0aec0dd84f1070a141c00480c50ad2178c04388130172069c1e886350596082401087cb064e0a2c2a98351057a015c0da901920c241648278047002901762a385490a8a14cc062856903ee178c27d87eb02020d5c039863500660b2c1648fc9015a017410483d5010a0f6c06080210f8a3bbc01880b9035206e40d782bb00120a2c2a982bd050506e60f08605015e177c18280d50d5506be0c783690c221e8491481af071240c445582f6835f1f2c90f916b242a486c1988f6d233e0e5469441a98c6a0b2c0108033037103062f18569018a18d42a3830e80bb178c2b480c50c6a01742a382cb03cd01762a485e30ad2031431a80330a8e06e42f18569018a18d401985470a92151402e828b0b09017610681dd020214cc03983570fd6151c00481f70bc613ec145855300ba05d400081d7203101760d7803100ba03047d781b11f69030606081b11e16425480c81250485030678c8359048502b62f18569018a18d416482cb006601cc2a385490a8a14cc00481f709f602b4060820d03ba07d401581af0f2606a40f3c021061d06a60d481b9851612ba0d4c2670156026c00481b90352309c145811902ea35ac00081d7866a40fa0dcc0ab015a1f4c2694175844a035c8f4875d12190306055809b020214cc2a485e30ad2031431a80331f9201cc1ab87eb0a8e151400481f709f608241ed817503720a2c2a987c51dde03040f384d30062017417a8241050608948f481d714da3c0c4c34283a032419c82c8ec1050640aa120c98301ae0d9476041b985920b2c01080ab040229920bac10107b60f542f18569018a18d42a480ab0a6600cc7e482c90a8e151424382410402103426c818b059606e4168817514c906e60c782cb220e181423240c58ad2175430e85cb0ba6175c31385330a8a063c1f181b9018a0f5410b441d80224dc21f3c65f058a377a1f1c5e30a1618942ef43d7a42e003406b43c18bf217c45d1432b87ae0f0419543d980221d021e9c56b0ca2171c31885c1096e397c3238185043a01dc04287cd04250f1600489f0848b17ac25f8cc8839309140e443c1873e0e5c8f14387973e00345c6437d8bea09c47f3927a86eb077c442823c86db11ec217436785160b921b2d21120b10d8e1fe852d105e02ba030c611047e17ac6244035806a0182101c1df04061b8c7b343618ace218204ec42b0cb6158c04e85b286b7071421d43098cbe377a0e8c5a303a2155a04cc5ad0cd1025e04c809706110d1e1c49036868704c41b6433d830235da19dc9a512b20b6c4b7432b9e760e4c79f43279e5246bc1c891aa85f30e1c880895e85eb474c80242f3895e135a15ec225176215d48f4423b84761f3a158d0b722023f241f041118222415a156c68f1dee0ab43898bc0855b0cac1734281a4fa1e8c3bd87090ae2156a134c2c91d95097e0138bec848b000434b81ff205d08061e380d883a3103c1de86b8834b069497441cb8a1e4ba20d2c76d0e9e117a0a9cb3d05620f9a08ec5e917f50446296860503a103de043835b040100a62b881108033006401481ca80ef40ec8d480ae80e701dc03940df8ae2385c1a180f70f71020e2e588bc80eb0dcc49f400d80420024006808300ea037c2b582f30ca60b1414a8dbd0652069412240df810602fc06f811c80eb020c03a8a72823b27ac041c00d02a604740068153029a0c1c0414153810602fc03a8153141d047617a8ee4810701d4041800c813b15b408e408393ee05344f4400d817e020c0a9800d1405020e4f5800d813a003417a82cb0ad602fc03a80830bde097c30887a910ae41ca12fca23052a2ec449a84992509020e4fc8295123a1264041409d801a0b2c32f923105ea15ac156911b13d246a43ca880a801b02fc006809d01bf037c1178f4913a102764f5800da32a02fc27084fb04be003489f828112d22712006c25f0cbe465405f84e109f60274134861513d21e8c3bd87950986003406c83bd078e155c3f99190813b465412f842b013a0d1a12fc07504be27da05fc9f1141217bc05f906485730dcc49342ad80ea27da03ec45d00f90a062438675057226345604269890e19d415c898d04d1097e89f89dc813b097c82b4075801208fc140809d05961ea42b590ad00ea0af41568a6e857b1884165856b222a2c543cc907303d202142b688d108421ec417785c9211e005c15e4075855a0274165823f0f5215ac14090ad0f461d9c53782cb0ad613ec839856d11a2109c8ec8074855b0a0404e82cb047e1ea42b590ad0f461bd4156829506790ab6165856b08560be2140c00913e208fc3d186f5141249cc05fc2951151027618a80bf05020a7c004823f0f461dec3b3809d13ae) (ReplayFast.packedGroup 6 0x6040448083228e194404986d30c82134c0d18237094e1542049c1810106068c3e78089037a194414384d28113020c328861f011212e425a817d0b9e191c1bb82af1bbd022604186510112397c32485cf096e024c05587ed003902ae00486510602093c565405d80ba0b3a049c0830ca2022432481810126133429a409381121f3c32884d30a9204d2044c5450812165c3288015029e17342e88545087a00240418acb0ace0b3c745809301120f3428540938d82142a044d14701e20d7477782f08107451c328814d21da06440558279033e06643f7809303421b4406c80af1aee1c5432483bd043600242e784b71a6e34cc00d80890506134c3f187c7090e0c941eb80830392276c0068ae115c6144456f4283815609e40a6819901b2451c3f787150b82187c26683cf24e109e63ca90570d4a02ac8769147098621046bb8425052a04d2100c6bb0b2d02ae055814d040106460a683d3032109b64478c8284cb24b4441891c849f00541674249850a0032120c2c91209083617788c70041082613c811a83eb10cc3f241f38be217dc63341e789e2142a0f0c1d300971514025413f827e472a025c56303c2075c1f283e100964e2c2a6835f0a2e00bc17841e18c3e158c01285e52525075e215804e83a7196c02741c78592085c595808703d600c20e1c5610bc63ee2049c1a10332024c1fe80ae8373002458641af81ae2aba074c5e31201032e15989f08093012406580e88353295c1b58a46831b17ac0c6851a834f0dbc274851882eb0bfc172415785ae0c320aac377060a191a0a7ce5f043a1c52096c5eb0781040603883ed247901f6212804e80e708bc54d927280bf077c2b882a506221c3c2da87c11c2d016e11882d70be215ec273909106221ee43848daf10ea10dc0ab405589c21fd42db8310809f013c0398a6e809f013c02a8a730ae229b2027c04f00b629a40068a7100be0a5c515405f80b629a453684e100aa29cc0278a031a361ee43dd805f0e12274408082cd059200cc4f58a17149a08bc3b49027029e01f2080c05514e6013c5018d1b00be27442fa805b14d229b416d87f501d707745e1405f8f721bd402d8a69009e280c46e80ea80b7013c501805514e617d452d861f0bc6159c02d810114e2093c32c89d123da285c170812d0c7a1ee4384805f14d904b602a88e714e504062b3805514e6296c5368101047e1e8c285877b0bb213bc47e8a6a82030154539804f140604041708a170bc6159c02d8fb914de29b416282d106ae0d7424181dd0eba0b8a080c1a7009e280c02a8a730bea040470b8a6c820301543f48a7280b7013c2a3841880ab013c52d861f00aa016c53485e30ace18d4329864d0831016e00489eb009e003453885e114b6187c02a864d0c6a15ac4e881c514da3d84501405580aa016a03ec04f140617ec52d84370b7210fc22084bb14da0ef42ab877d0f021bdc38087230e1e01f202dc04f14d2003453885fd001227ac52d854f0a7a016c526829b0259016e53584df009e280c2fc822f00b61be4381870d0e4216fc21f844100fa23744e8407d809e280c11782cb059228ac50b82d31166239493985b104ea0c6c0e381c30cde421202dca3d00e629bc3bb805b14d90156316800913d601cc537804f1406296c00a89d10a6615242a38a6b147a29c42fc90690c221ea433d817514560b143f88055070a29342548c2706d60c7c19291c923ca44a42658f5680e70404027800d0a9629c2027ca5b0c3e01f4027865514e201cc4e8815514e61cb4534913f01d5055652d861f00fa013c32a8a7100e6274400489eb1c9e04062a28a6880e704040398a72820301f4027882d0c9e18144568219119a20a2039ca6d00fa013c2b1807307020402039c07314d2296c30f807d009e195453885e905660d2411f87a30ef613840aa8a6b0af623f459a855882ab13842b1861f049207746c58559077a15b41f084b5084e10842e3844303e5040652d804f105a187c03e865514e208fc3d1877b089223f45358539009d01ce0278a6d00e614bc535407394b6187c03e804f0caa29c43968a73047e1e8c3bd87450cba139c2bd830d0ab20b4471688d8809f0a141468a7114de01f4515804f044204044e88a6905162f0c0ee807314d61d7453640738ad60a345388a6f00fa296c29f897f0c2a1e8c3d487670ef629b48d891d120e6362c53983490ada0ef435c86690c960362027ca2b051a29c4537807d14b6187c004828b0aa627ac0d78a69035244fc53589d10c1214fc2b5821700e628f44bf84b1010e142479a8e2f009e055489d41af851a29c413385330a9229ac4bf84b10bd6350481f917322923cd40978af282030a345388a6f00fa08844e88533178629b41328a6a80fb01f4075c00913d501f60758a6b020227440198a4d0bee0b2450b82310c5a005453481af0a9e29c403e9280835f04044e8862d002a29a41648a17046203ac53584df006629342fb81d3147906a640d8a6c820304041468a70820304040758a6b0bd6184489f87a914d219ec0ba81a78a8a29ba0bac0a514d903ae0758101850a28aa075c0eb13a20b2450b862d006614cc29e8a6914e214e429f8a6f184e18543d187a90ece1dec33d8a6d09c22d7c8e88a73069207442b68e0881d7002429e89eb14e244fc2998a688183122c24a8a38802b151c00a80c50bc6)) (q (ReplayFast.packedGroup 6 0x7840cbc67310d90606035824911c5058e035824911f503a607481c3108503a607480090f461c242d8854513e503a62a2889c80db20540c8806b001a20c4036816301d2013a036c06b001a1e8c3bd870900da01c4037883d1bd23bdc6e088370ada060443f885f11fe0aac32986010b2a225a0c0c77b00de3bdc0c04191850a20520c2c24900d506062998836822f01ac038806f0fa208fa035c06b101a0a34425406b801220140c08815030a1ff4035806f022e064437388b28323088442181c50a8a20c208bc1850ffa0024402822f109601ac0378117038a151c4184185904606140198852830b06140c8884b107a210c0cb870d0efe36542a08830832306140c8883c832f0604036806f101e0aa440a419180e201bc6f487810e1e01b40c882a9101d064642581630302222c45385b1082221a20c2c1630592212c2b580fe82c7058c2d74181852e212a0becded0b6105ce2b18c7482cb49744a2415f9e7a026c2ef4151a2ca4ba20a7c0570451053600489f2822304442458a4a826b28ec2a48a5c82230304245804f001e15245278a591fba294a086c8db07c900ce007804e8017043400582970cae178477f8111051a0c2a005c10d0bc2195c77f828d052e00cc088800b1246186c29e82f906560f242078349079a04d425a843708de1d94132892e826b002c4ca86d91335044600789268067178432b8eff0ad600cc0a88d5b051a0a5c005879e821b248c2a58947021a24f414b828d0a7a24e449b894302221f843b292290666042c4a5410d9246152c4a3834f127e003c4a588f1021904461a792e9021b14f44a140ff9ab6013a079c54b148903c63b8851881b321941ad40a98bee069a04dc0d30411025e2f581f2812b188444d403d919e00f2044c2050961020e01c8d2c80cf0e2c1b840618bf603fa009c9fd147e01842a3801300ce14cc1648567222e08641ae8357009e28ec2a282bf031e0bec17e88c70fa60f1c69f829080cf2074523835d06ae159c12385e30a8a29140278a3b07560224409853300621f747778a3903ba019c04140899476091c310815b089603cc72d8a3900ce2922041c083189d004e51f8545147e022427781bb031e28fc27780131e1a3d4478e8945008e1b3c3938353065a0cbc7ad8e111ec5004e00991852282011c03286850e4e0d4c196832f231e38448cb40138126455c01d801300c9024e01c92a9128902267258a3e80271a0c34292df0e4e0754009835280cf17b430887a124521ea433d89cb148231142ba87df1da612f47908413114622841ec40618a8e292452380610a6615140fb823f0f5219ec5228a3b058e06ec51c830d1fca3b542d184bd08261d1c3a086f104460b5c448888d0021018614285330a8a291403087a30f521e843d687090cf648a439180890b62019c5f68ac9189208849118f21063a15dc01e831880cf29140dd830d02ae4c244508be700ce3b4a044cbbd174a2aac11084c90a662eda041c75d1891019e1f8841c80bf137c2ba87b90f761ef43b387630cf64ba433e838d0b4501762fc857505b63b5a022c2e100bd00760e284e10462077c58588871c061be437980450d6a1dfc33282070ab2157434d83f902e64cf200bd2e90ece1e343b292290aea1f7c0b08c45066642aa007c0090ca2005c1bc82d10862121c0419147001e008403381110316305c00e890313c5007600b8083001e0084033805d08620074079847e803b003c0418651002e0084218848706f20b448a381110316305c29683fd19d2164426783631cce036415a80890c3e12cc3e6801d07a6148a00ec1c91391003e02e8009002e33a42b686510d02020c30f801d012a003c1678ddf0125003e041805d228e005c674865106f20ff42c884b7030a1f4c82b800f0012124a04ac05d0012451c00b8ce90ca20de41fe8591003a12dc0c287d320ae003c0418493003a194400b8ce90b22451c1bc84b7030a1f4c1fe9057099e15ac02e80af0f9a0c3c1094093944228d454689f5151229ec4ed8221038a080a00ec44300ba005c218847f0b8e0174004801719d2164432883790106451c30f801d0fa63ac40c284b917ea0c3c1674089801203b400b81490861017629e8017802e1aec02e801720ae024c11d405d80ba005c82b8093011202a4100408980ba005c82b914703ea005c82b86a5012a129404480970b9e12d42a883cd079e142a04bd147002e415c0a787d28113005c82b80930b9a022204ac017228e044404a405d8f9e059402e8095802e415c35283b90269017600b86a5094a1f3c02e86bb0aa101760418095002e1a9472f85cf0b9a170400490570ca2187c02e815e812b005c32886491cbe173c25b818520ae451c18087d28127100420282a08113053c025c5971cbd00960a380ec802f194400b81971cce00940258089058e12ba044c651002e399c2a68094809713040b286511cce14b48a381bf001d009600b86511cce152c04a40178106194404480170bfa0cf40258376802f020c0448009002e06040498e5f0b9e12d40128097021a068a049c0170112002404191470b16003c14e40178012020c04486510e2a19242e7858b0b1a12dc078801681130224049809b029a35dc0de414d9aee154432884d30e2a173c04184b702fa12940d140f1833a0a72049c0930137026c0ce823b010602ae004829c8127) (q (ReplayFast.packedGroup 6 0xfc40c282e6822315d431b84df04ce064c0c68ccd1d5e0c343d489450eee19ec56c867d1da60fbc08440cb8a7e060c30681e10c12032c145915b095e0b943168141009d032e29981110c1a05fc3d1850d0f5a1c8c16882ff0516154c25780cb240a40ac0cb89ca819704440cc8eeb023a066c23d80cb069e2c620cdcc1310b230320ccc9f3227e29e20cbc05702fe1eb439187a124521ea433d87a30ece099c0cb8319182e076456c86ed044e066457391d915e9066618686390af203520cbcabb157e01ec55c407f851601fc8ad41838c121f24176818282ff18540bf81108327185411f817f071218442f685eb0a7e317a0bfc04f051605fc328852d050a1854243853482ff18442f5823f032605fc6484193847e064c30a823f05160eea0c9ca670c2a08fc0878afd03c905fe30885eb0c2a08fc0bf89b4832305b41f982eb030b1c5c069417f821e299a0a7c5c50bc6468a034c069029d020e034808280f701a403d417d80d24b3a008c069002105d60348d2c82c701a47ca411b80d2092a08cc06925a5045e03492fa822701a491b410b80d2437a084c0690db5040603492ee81d301a433140db80d21a8206ac0692665034e03487be81a301a4338409f80d219aa04dc0690f5d02660348d20811b01a43ce401f8c6e152c00f4075838a2c2200fca6300ea0234017829b005a0d3c533864d0bc200240278927104a087c24b810b1dfe007c50a928b08bd0236004808d152608845338009005a0d3c33b92e90a7a2cca046c02d069e023404c876d0ede1d3c37d829b127e125c071873f08bd0266016834f25d214f4568408d805a0d3c8258a6680eb0a5c514402d94ce00b403a80270a9a298a03ac5450a922912016ca6700ea00b42a48c3100f3194400a402d94ce01d4016802f004e013c52e80790ca2399c006407994ce03ec52e856b084a00349c58605142a08dc15c402d94ce00b4532407594ce00b403c808d186e15240168ad7180a08844748075005e31dc04c8b7f045e237447591890df20b4416c8a830efe19ec04d856d0b4e320c27081010aad026e4a98c7081330bfc04c8f270ca231c204ccad70ada0db2046c02f011a28ec2a4808fa27e2972046cac3011a1524567408d94ce01e403a800d1586216c30e8605048e0bfc02786510daa14b4793827f051605d40ed81190c621f545d3819280eb00b4017809900ea152456b8c77178e0714118808c80eb00bc04c854900ea44fc5ff8221011e31cc300826b013631a2047cbbf11c2023c5ff4075959e2ab4006885b009e03ec189807481371114308409995862f945da802d186e009c11088bb011e14cc619408f80d217ac33c87370b520b542bb923c80f3299c017802d14761524533807918ee43b404782951325023e4bd8b7880f301e40068b7f045e2b5c0e2808da59214fc54140798b2615b43028ee5060e2b5c5e381c516161be43bf826c805f00244f4402d8a9e0842015c0690442488c18e80db0d31006e04783fb07d60fdc04d81450036173c13e847901d20a6408d401b87d602341fd83f70136045c0fb802f07a2027c0a285ad0772186c00d81090a3e03a40cd818f098212c200dc079013200ac00d802d01a620849b94099877216b40a28d0f0226410c38a8098813f346470681fb1c4900be0a2821b079607bc015802f1a1e4dcc0f0873b001e35dc69d409b811a05140b191c50136034c06a80d1019243c482a809f04fa11e44268c7d2249027e730808d03ee177c5d3817c813702340b191c51cc205140fb8d0f23c206140bf807f0136027c08d90f1224a099c13e918718fa1d5c82a91ad174e177c25c844c82ff02340b191c503ee05fc0bec17d235905fe23c8473028a343c04681631cc22e9c10d817f03da093425590f1224a31f40769054830b00bc046816303ee05f48d6821b03dd05f60fc915882c705141d7847702fa00b436f85e1095d023e1fb8163239e0644830808f225e05fc0c2408f811e04bc659419183ee06442388fd0832307fc8b1417f82fe200a0c2d1b303f2458a0b1c3fb07ee058c1a08288830314942a8417d875e11dc7684163a41647241e88fcb03fe45720afc1451a1a057a08bc341075e2262086c3a1098d03a60a29020818b17d43e1401d80d20072038c2cb018a0c2200bc069002d01be2198565010a0432036c0ab081609da035c6510c0617f421282f280d301bc035806d062a008441e8d950efa1e9411f86110c2a04440278069093203ec08787f880df20f40b1806b00de1df43d2823f0c22185447f85eb106e01ac2988495119d01be0b1817d106e01bc08b80e880df210c035816300e216d42dd86110f461c242a2806d00de23fc7f6889703c2238a038c07100de15720bec07100de06120b1c18102fa20dc0b187a30ef601ac03781910eba20f20c8c54500e201bc484818589ce15720c0c17d106e058c3d1877b0e120024035806d062a0084038806f11ee065c3ae84e705fe23ec464855e82fb058c3d1870900d601b418a8021001214cc47b819705fe1dec6e0856d12a6013a0b1c04f00d301ac30a8111090e01a433a406d80d601b4308806b102a17bc2f4816302fa0024876887082fb0024433416380d617ac41b85e90bde20540b18191111221dc439416382fa01ac03682c281d314cc47f406d902a1e8c03680e902c606040048709030a) (ReplayFast.packedGroup 6 0xfec031846108d6060c0af8d58816b17043148643080a00ac00980bd0166202c1ed8d0d02424bd434192df016a49241c88dea817b18c43178217017a07fc6858d031a3206c40b783fb013502f62f08ad68103001c040807c810717042f0814e8103006c2f185e11bb236cc2a8850d1bfa492496f868325ea131c0948d4f16f635e203ec01b198e33cc0b785e30bc215442868ccb19ae333c16f811719720fdc1e88ce68037178400d40078bc202041dc80070037133404181430961001e0038ccb19b6335c03e850d198e05b466782df022e32e41e88ce707ee33ca003c081077203fc040807d0a1a006c04186310c520ca42e085c904fe343409080bd000e4bd4341868925be1b0c9248dfd1b3a379c0bd8a96800f38746d18de3000e358a05ad2491bdd020e2f080b5099a10d42548403074d01be2f083a7095d006e2f2810501da02042f08105095e11dc25884cd002603fc24385c100de0e447128e3f1b56350c735816d062e04bc0ca814f0036020a037c0810bc20414257847708c212c4266807d0a1a17040a7806f1ca238ec6d48e591bd605b41fd806280df15b431886290652178c31785e5079a0f6c69f821700dd04160a2808081ff02042f28dc30772004c07f8dcb0722371c1e683db1b9e341c1fa81051ab204fc697810d0242050c34a816d1b3104362f084b1099a04346cc41058bc617940bb86af0d2a1ba469740ff877217846dc80c51ab24b2c094812123e23662062c5e1028a301a040c07d0a7e031403e850d002603440408cef01a738bc73483911cae0f6c68f82df1bf10206009806719ae336c6718059071e337c1e683db19ce32e41fa803f03fe02040bd8cf280cf004c31885e10c5e0e741cb8e511c4a0f6c10b8d1903fe090c090806681a3332c6e583971bad03162f183b1002603146658dd7073a371c19c83dd00fd031603e83b10a4a0314009807d0a1a178c0688cd71bc60e749248e2125be0f6c19c83dd0d0634441a18d3881a301f4009850d0bc618bc068815306fe116407983dd01a60e7407dcccf05be32e2079cd3105be0002069cdeb05be3452068c01322de03446f5839d199d03462e086290c8a14340d880c725be1a0c0678cdf19b633dc24a85e108b6125c2448cbd069a041409e8cc0819f125c97a40c580fa14942868e2f1c923a246fc924905be2b6468f83d11cea0fe40848e868047337c6718ccb0046333a060c5e30c5e006203ec5e30bc201f42a840918122337c0238cca817b04840a48145197a34c469e92cb1a4d02de2f183a9082902be9488064813f178c2f083b1030102560b58118812300ec01c8dc680ff11646974061809e18a426c403d999e338c28a8cf6802703440098a40804f0b6c11782590dea1c7418d82db0dfe1ee48a280610d2612f40be4017a56a034a009c0af002608445244013802600f40578009051a2c02009c027018228fc06784df05c2004c2f88a450122049c3dc8057098a114c00b403d815e152c01e802705c208bc00985f1148a15d404880c50f721eec37a87090ef61c04459823d0d3609d41398043017a06cc0b887b5016e1adc27391bb013e0cdc26240278026272c5098027015e0b2431080fe807b03ec4fe40138c6e00f40678a450aea01fc0798027015e004c04a803d169a03ee14680ae802701fc01e8637015e004c8c48231051a2d0a079c36d002501fe00489e4807b00f40608a3f001202bc7118297163100f6057805d01e5009e00489e501f602bc079856b09f6009c03f8ac902aa097c110847b06da1c743c6831d0632488c1f9803c80ff15ac0aa8633022a2ad40e2856317d229142b88f4921f208b42db82310e4a01fc5d241158c4a02bc31981150caa291208ac56b139604541b64155852e02ba07dc567147d034629e80ae819f152c05740c18a8e02be00489e5148e013c0578a3f1182003489f817f0f5219ec3d189cb148615ac014809d148902be52380af1486151411f87a90cf629142b8830d1fca3c3c1f8881900224dc2057ca4700562922047c57100ff1df43dd8e30805700ac027406b801200be4e7808f13d100ae015800f14ba00bc035817f0f460024007807993d211ec4e7406f939e27a45148a5d06da298a035c00d001e2974015c545001e298c0178651001e00cc01580fb0c2228a42aa89ce8097073c068402f8ca2005403f80af0ca200bc2b5801900f200ac019852d00d6012c037815480971944025823711f102be035802f0ad6006403c825480ff00bc2b5801900f201ac30681bc8033471c00c407987fa19441c1856b0a5a003c1b187d3010a2e4c067406f80d600bc328802b0a560bfc12382690c8a01fc883406ba29600bc456802b186a14b4007806f015d00be006800f00f22972015c04f0056003c017402b80d6065c30185cd00560d84060402b8c0a013c0078197006601ac2a2818d0bce2804117859d12f6184c38f878f0f42152437e827514c6273c51d802b1451065e027800f0bfa29920c9c03300410636027807900d7013c00785fd14ca013c0078605030900ce0358033232a013c329861d1bbe2a9c4498321083d01ae0198549052a013c8ca806b0c1a12bc2a1406b8066194c30e8ddf064a013c0c6829500d5063632984d8806743b40198185801a29720c1c3fd0c0210b4405414182fe0e92069c3f101a50476666817b1da6)))) (q (q (ReplayFast.packedGroup 6 0x8c18a829504561bb43948d0900ca00dc0338d2e807b17940768d308047062c00180070036004c01a853f00463aec012c5e5006e00e40128d2e8047178c2f085e503ee00ec01e8ca315ee008a01ec5e513e6178c0158141227e1e8c3d68c0f194a1bd439181b7236e024c78d927e807737d46dc8d090d1a1d2420d40238bc217944f985e31946008c01d8065015e1a0c03a92df09ca031a01dc03700761412011c5e30bc2328c2f289f309be387c03a876f173e1bec1458b3f04b9001e0038cbd0046051c01f4023800e019c65e40078bca00f44f98ccf00ae000c675801b0092121c0268b3f0056018c03e83f1000e4a3c0bd8100800f0124003801b0046004a03ec03d0bca27cc0268b3f0056018c0248487000e006c009820b00470ecc011406381c626fa026c049029600fa024c00300832254027403f803600f40018ceb199e015c663811b19e500f600380030c5e0f8400d8013006a000c675853f0b4233dc31886290bc218bc2f2843d19a6332c10781f9007a00fc67183b319de250422c84db004a32f201fc03d0c5e001c00183e90036004c01a8ceb0a7e168467b843d19a6332c0fc8631041e179401f92d9240a32f201fc00719be0cb40018ceb07de00f431783e90036004c01a853f0b4233dc21e8cd3199607e4318820f0122333c0da80570bca00fc65e8f4f009202e406486ef023100fe2f29204807b001c0488ccf0036004c01a800319d614fc2d08cf7087a334c0da8cdf00ae00f41d98149029605146718cbd198e33041f7832d0176025201ec28b0036004c01a800319d614fc2d08cf7087a334c66581f90c6218bc10785e30c5217846778459197a051c26d8add001a2b6a003c003199e015c675801b00260edc1d68cef19c60fbc003803d00820f546738cef0bca11648438cbd264e03bc024802501aa0324377403d99de332c66780350006170431886290bc218bc2e38217197207fc88889411056251426d8267027647e2003c01b00260eb4003803d199e338c28a800319d60fbc1db853f19960d2403183bd07aa10f474c8cb919a600fc0268743082501360d88d130d8e01340f14063800633ac1f78cef199e015c00d8ce7066201f422c80a3197a4c9c0a3813d00c6035203eccef0083118c67940078036004c1d68ce3199e332c0d88035018e0b7c36b8cb90e62001a00dc0350bc617841c5801b199e010466f8ccb0aa206c428680c705be1b3c65c938122de0f5467187b719cd0106001801b19d60e3467185e30bc20e2c2a8852519ee0fcc286839919de333c66580c5022e33040bc8cf280370e2c00185e30bc2179400d8df50082394c8c183911cfe39942a8850d018a374c6b9924925be1a0c97a8121024a01be0768d4a8083000c00d838b008239941cb8e7f0bc6178400185510a1a01047328df5006a374c92482df0dae4b7c68e87310d060f5497a8e7102420cc41fa84af08c20dea020c0031bea00d4317833922de470c68e8dd30a1a0b7a00dc38b006a0e6c1ca801b1bd637bc8b781ad1a1636e47218e00803700d41cf839b0716000c2f185e10aa2010400d8dc71bae0ce48b781ad018a0f746838ddd1bb2356469783f302f21aba020c50d072a0e7c1cd838b24921b3c56c92df256a1a4434192f5008244dc72b8525018a39746b483f302263962020c1210bc6179428b83df0d7e01046a18d19024a0f546b68e611a1e0fb473581091c7d010609085e50bc60f7c317916f02a6000468f8477024a33fa01ac0030bc617847158cd71bc600d434192df00820e2c2a890b91b7d010602080030bca03b43148149028e136c02740419a72000c7158cd700260104009804f08b2129471740419a7201042f085e5126600ac1128bb1099214fc8f44041806a1a14348868300a604840378d39026204bc7178da3008202c468b8e1d002238ca020cd1100820edc710406f8242019e2f280ec806b179401a8065175600dc09080ed1a7100d60838e210bc618bc1c5839f072a38bc712833922de0f740a98d39006a11dc0928d6280c733040b58cc6809b383c0e6401ba34a374a003c3d5218a339a001c04f084a001c2f186290bc2004c00d85510a1a013466b8cef1996018c66f838f19c6100c2928cf7199e492402782df0d9e32e49c080b307a2339c0018cd30d4e135a031cccb19ae0f6c07d404d8bc6178400d85510a1a004c03180671bae0e746e380b7009a01fa033c5e30bc2006c2a8850d00c61494003806700de02dc8b7804d08b203cc69c406f8026001c00d85e30bc2154428680630a4a019c1ce8deb24924b7c34180ce80cf100c0298e2f1d1237e492482df0d9e2b6468f938101660f448b78e751cae000c1fc8e1501aa059c31d40638026034403380d28037178c2f0855100c6020403e850d0036020c062806f1b7e368c71b8d6307fe0232037c05300de36646ee8db91ab205bc1ff80d5013604a466c406f80de0ffc1fb8e011cf60b7c1e88d2280df01bc6ce8d5502f2045a037c16f022e02346ae406380c6001c10e859880c7001c2e086290c86018c04f828b04f601ba031c0810b8218a4321840500fa006c00980070bc6172431885e10c5e171c2a8809f0a1a02240318e251b46378c1c883fb02de38847618e05085a0f6c1818217255d018e2e385c10bc2022400780c10a1a006c2e285c3016a36646e58db902de) (q (ReplayFast.packedGroup 6 0x1240f581e9042e021c042801b089246a403b820d007501262b58e1880530124006817f0f461d9c01491d900250126024800d02fe1e8c12986f5143a08f4145890c805300a4145800c8053014c2a6804f084a00bc07b800d02fe1e8c37a804904b216ec11e802f0ad613ec02780190ece13fc1a483e90d720214014802b14ce01d45114029805e013c2b5800d02fe1e8c3b386f5009209642dd84ff06920fa404286b9047a13ec00c8029003601d62b59003057e0f1c1064029801a05fc3d4867b0f4600bc2b58a1d0052287a029c02f0ad61534015804904a600340bf87a90cf61e8c1128bb100522432024c02b001200340bf87a313e200bc3d4867b0ad601244f9802913ed012600489f1001a05fc3d1809d009d00be124802e806f0b5418d8169054d00be027802f00120b3c01b8049038a00ac00d861f00a601ae4e489dd138e275c4ec857102ad00de004800d02fe1e8c3b3803723a227c201bc049005e0024167800d02fe1e8c3bd84fd13e227a430f800f00a600da024c009001a05fc3d186f50ece43e428085bb04ae27c2017c04f005600bc27d806a805f00bc006817f0f461dec3b382471a7e01241de84dd03c2140403a89dd13ae029c4ec4075801a05fc3d1847b029a0f140508071801227da017c075005e002400682470036032c038402f80ea0024006817f0f4611ec12384fb13e600bc06589f7022227ba03ac00d02fe1e8c37081e100f101c600689dd13aa04444ec406f8ad600fa019c17f006501b60e280d880d3019402740678a9200ca032c00f00350006000825080c700040fe406180023e8a02fc0010429014e00082b6809b00041df404980021d42022c001019901060008dba807f00043a6403d94f229f45a98a7680770564452401d803a0dd201ac0e30246365a019c021001202fc0048035006614cc00984950076064c5cc860f0f5219ec01081f10036168c20780010c3e013c32f80330ace0024306829500da136201dc9f3150e282c5668a80806f27cc4fb89c313c2077c88e40358a8a00ce00680dd00260a3c01a8295001a125401980370f461bd490b9273140900de93e8f8e806b0a3c00689ec803f18241b3401b8036007c532402d85b61bd41a2401f8536007c4934025869e004a00dc01f124e0a2c00d8a29030a15140158a671402298c16d87050a66297a00fc025003e04d2012c00913d20004012800d003e00b472789cf02fe1ea433d87a3009e09ac1b98a150ad60854531802914c10096532801f0a9e004a00fc01f001227a4532826b0936184c3d18707004a038c94185bd08be0d3c2998a5c804b297c00f8a6504d6002424d86130f5219ec4f480e3250216f430c8349069e29742a2856714c6061c530401f803628a429e8a5f0a8e297400f8a670a960a345318a0100be0cca011c0011dfd006e142801b052e299200dc01b030a01c4027401b800206140198a670036002402789cf13d228041178567075628540228a6080370a5c53281850a8a298a008c2670185001e38c875f01b6044c02b826e800b05bc04c400382e6013a000c00103ae0044011800719820014677847719c633ac000801b19be0e34001401b800a00446778007198205146758cf307e200042cf85e3076e145c687841719b61d04667817b00d100460118007000a0004314862f0b66167c2f18053004a00d401b800307160e541cd801b0a2e06b47358d0f07e238fc0088416806f39fc23b8e6500063a041fd85e30c5217841c583910962394c26c85171a1e1a746fa8e4504ce042456c89451ba500d600086290c5e16cc0038023004a001401a81451cfd00d60008003000218a431785b3000e008c01280050b82171c1cd801b035a051423e401b9cae11dc00d40258b82171c6b983b5074e004c0d6839b1ad1008e000854d0045004600887408047001c00280010c5218bc2d985e1023e008c6608cef095e0a4c2544023802618a42f091a1095e12a426c81431ae60e546b64007800a0004314862f0b6617842a68013000e047c01291a1095e18a42f08022804b001c000854d000a18a42f08cef095e008e254814b09b1006e7288e53072a337a003c62f0002153429c80f5074e384431485b3035a0f82002c4870081000e2a680128003013c00080050296000c44a40058006006c0098001009e18a40c440018006018400185e5000201bc00180011bea001c00d85e30bc217946e9809304ce0f5a000c01b002614fc01a80050b42000c00380530036178401280650d0600047008ddd0126099c05583231c9a00447464001800200f42f185e10bca485c06b824523d10006032868b0de2178c2f085e500ce008c0008d2f242e035c75791e880031784049826701560c5411181f703f2178c2f0862f0bca0f5c0008d35016210f4073402380ca1a143488e8e800b008c2f085e513e6000c003801b006a178c3188629007600fc18a8285052a0ca4115838705a21bb4117872915b234240328005006e031c12d85f90de61bf4139932b01da34aa01fc0350006006c0038023007617842f289f3007e343413380931ba636640248c2112ee05fc0718ae8809317944f982670126014c00985e302361e1c18b8049005644d427a8ca48093178431489330266325426d849d18ca321c21c800f0e9632da01fc0030036008c0098d4d009d008e003801b006a) (ReplayFast.packedGroup 6 0x346c3498df100060ffc0bc8117000e3aac2c1401196822cec5978003002203f400f9090804306e416d8044800b49cc37986fd245237c43498d1b01f20ffc0b14003805e000c2ba80291415000e001857b0789000e2c085750be208bc00184df00d600dc02f803d05b6008402b80051be203d4033804d0e3a36bc21b84690902016201ec57b0aea00a401e406f88aa114c0a8825880d7388c001c01b0ada15d453c81d30005013618d804d0631019e782804d254901662ba857b00523182026c16b0131001633f87010f821c7c31f831b000a0c62010c4df045e0b6c2f8802104e20df40b787030e021ddc38f851d0632016404c40338066101c01f403180c2013a006c00d006203ba006c3df04c20132005c00b0019006600c833a80c7006457540618cae003202fc6170019016e00c8a2e80ab0064519405380320c2a028c01912e1012600c8976808f0064590404580322c92020c019163d00fe00c8b26807b006460d403b8032255201cc01916a900de30d800c806b0a6c006403380321dd457f40318a0e0112007c00d0032127c2ff8657001e1e6a017c28d001900762a7800c8037151c0064019852e003200ac01b002a3cec00c91e4802b005400e8f408037477479c801b23ad00ae29e800c8053152c0064021845e17d40ae401f891a1eea009c393002500761c8801280370e5c0094019873a004a00bc497002500561c7801280230dac009400f8886006a006c015002200ac019800f002e07042b58041005e007401b8571009e012430f806f006a006400680310f723c8c00f80210be6091c01c8028806315ac3b3877b23b23d9c00981dd084a0d5407b86a90062056c160401f802e003c2b58011005600cc02082c9005e007401b8571009e012430f806f006a006431e8f2305a20084123801f00733a2c030806a802f003c008802b00660b2400684e1005e007401b8571009e012430f806f006a15ac02885f1026e037c3de82d105b60b74622803b0042091c1208827011e1dec0ee87630f1a038428d8103002e2512015c00f007e00bc00e80370ae2003402780490c3e01bc01a82d701d6015200ec04f0092003c2b5803f00c5003e0158009009e0124008800d00be003c00e80370ac6018c1678295002a011c038401d802a00bc2b88011001a1384007805f005600ec00e8032801f00ac008800d00be013c024800f03c200dc01c8285006a019c1b6403980560044006805f038a0054008800d00563d84010402b801200aa008c545006e14cc008402f809e0124007802e8023013c024800f0ace13ec2cf8051002204842a4803d002a063c273805300b60ac404b85190ee61d8c3bd878f1dee16948af8f5b00724bd40fc81b308cd016e273800f1a7e043c1de812d1d6a46ea029c05109ce004c024804f00a634fc25083bd190a0e4c1ca8f6c80a7014c02840118a92167c0278049001e13ec00480ed008e004401e818f203a40b482081b1066a016c1ea8d3f095e161483640118026159c01e818f20a63b14008839120724172000c001248d01c60e28f5d10d501ae2b581c6801b003453d4067801a098a02fc00d13b5016e00681ae80a700340d44051801a2a0a024c00d14c9011e00680d6807f0034187403d801a10a201dc00d108d00de0068a8c806b003451a4033801a2882017c00d152100ae00689f48053003452b4021801a283200ac00d151100462b3835703cd003600880210a92004c00a849b00661ea43bb87a30e0e1bd429981f7007600ac00680e3006a096411985bd046a117c023834b039a1b14074810b109e20e43478832802b0044010854900661e8491487a90cf61e8c3bd80150c46004c2a280670a6615a4056803b005600a44938495126a24b4497802f00b6090448f4021815a00344958021009e004401d802b001a17a4071849906e649f43d187a90e0e1dec33d8ee30b7616f450c845f00be0d2453b803d14f23c3c2d081d0805f00440fb802b146e28c4408807b14650086015800d14f90046027801100ce0a1400d8051004200442a2803b005601ac01f8013092a14cc024802f006e0a045184051802215240098533053e008411f87a90eee1e8c3bd85450036012401789d513ae08e447e84431399012611f87a90eee1e8c3bd8a81150e08e447e844314a900be01b8a2f102200ba01bc23f0f5219ec09582211e5a29fa010c0110a8a00ac01b802102fe0a143d4867b0a662a2c4ee8a85151e029451b40218c420f9c01040378022019c01580110a8a2a3c1428037005628da01bc02b006e227c0248ab2806f05fc3d687230f5219ec39987a30e121bd40158011007608c411e803701c603942a485330026125422e845500a20c74790922307e605d40be805907450146577805115e90126133817f0f521eb433d87231e42488c18e81911dd500fe2a48011807e0a2c0068a05052a004201fc00d007e1264495403f8076003400492170056297453e892b0bd2274c75e83731dc628642dd81e114f2028453b403b801200344f68009007615144f980150c5a14cc2b489f1041e07743ae89ee807700244f8806702fe1e8491487a90cf61ddc3d1877b04ce00ec2f489c30a8a27cc2b88fa51c2e3c840bd82ad001214cc1428b20807700ac038402f82fe1ea433d8267023a1c12014c03f009d00360178029001a091c1648e9d0ad6))) (q (ReplayFast.packedGroup 4 0x6c0178001009e004401c890b0df219ec74a85a28023003400d802f000228140278031006e00b4485400d800e007400d8001001a01a453e400d804a0034007c0e3034a16f4037400d80d200d449a40078052007401780350002005c003800d001e0094974876f0df601a409c8960801f006c01a899d00ca26ba006c01d002e006c01780350c6e17c4001800d00a2018c4ad8ed7067e007c151400d800617c401284df25d205843b2801301e1001e00d802f006a0004024895d1356268403289bf044a001a000c01d000200d400b891a800300fc31b8037007a003c0178029005600cc02991bd0022000454a822116750006007803f0c6e00bc019803700a63d045918035123600ac01e805f003a000c84891f70f8200043918015063600342364011801e00fc31b802f006600dc0299177229a06c47a0802b005207dc35986c525be031c001818f23ed003e00780351235003e014804f005600bc01f8637003a008c0dc8021001e0042011c02b005e00f401f80310046270c4f7805d13bd00fe027806513ed00f600d8041009e0184032803f007a00a402280370056011c74a8160807b006c020801d0049007e16d8003024e1f7c02b81b10f721eec37a87010ec649cc6f880430176073402586c50152022a003c2db24e601cc37992290dfa) (q (ReplayFast.packedGroup 3 0x4014804f005600bc01a802523d21414540800323d20194000800b150a20cc50380270009001e001802b00b5000e00d802f006a000401b801d0052001c006800f00062e34071802500da03b481f901902ca40aa001c00f001a001c014801d0036000402a822f00060044071890b227a0094037845e802332940328c8c8007000c0d5400f801a00a401a8930801b007400d802f006a00040068003001e004401d895b06da002c0274011801e00340018637003a006c01780350002004402880630546017400f833e802318dc0178035004a388c0e5800b0031003e003801d00020044012800e802300340018031006e) (ReplayFast.packedGroup 0 0x1d0012006c000802b000629d2000c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38601 : (runProg 6 (evenMask 217) (s38601,get4 s38601 0) p38601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s38601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4057 u14 14) u78 78),Z7075,(R u1 Z4 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z4958 u14 14) u45 45) u78 78),Z7802,(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z5628 u45 45) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),(R Z6446 u83 83),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4350,Z7195,(R (R Z270 u8 8) u38 38)⟩,⟨(R u92 Z1421 92),(R (R Z5048 u14 14) u78 78),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2238 u111 111),(R (R Z5832 u45 45) u117 117),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3341,(R Z6678 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z514,(R Z4694 u117 117),(R Z7404 u82 82),Z514⟩,⟨Z1594,Z5315,Z1594,Z1594⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6040,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R (R (R Z6795 u68 68) u82 82) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z739 71),(R Z4845 u117 117),(R Z7608 u83 83),(R u71 Z739 71)⟩,⟨Z1813,(R Z5487 u45 45),Z1813,Z1813⟩,⟨Z2842,(R Z6240 u82 82),Z2842,Z2842⟩,⟨Z3809,Z6894,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4090 u14 14) u45 45) u78 78),(R (R Z7096 u83 83) u88 88),(R u65 Z25 65)⟩,⟨Z1197,(R (R Z4977 u14 14) u78 78),Z1197,Z1197⟩,⟨(R u102 Z2059 102),Z5650,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6502 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4421,(R (R Z7224 u83 83) u111 111),(R u71 Z326 71)⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨Z2275,(R Z5859 u117 117),Z2275,Z2275⟩,⟨Z3390,(R Z6723 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z546,(R (R Z4738 u14 14) u78 78),Z7464,Z546⟩,⟨Z1635,Z5347,Z1635,Z1635⟩,⟨(R u116 Z2642 116),(R Z6092 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3617,(R Z6821 u68 68),Z3617,Z3617⟩⟩,⟨⟨Z804,(R Z4886 u48 48),(R Z7637 u88 88),Z804⟩,⟨(R Z1839 u52 52),Z5507,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2888,Z6304,Z2888,Z2888⟩,⟨Z3858,(R Z6933 u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4110 u14 14) u78 78),(R Z7127 u88 88),(R u1 Z42 1)⟩,⟨(R u121 Z1268 121),(R (R Z4997 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),Z5696,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,Z6576,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z401 1),Z4494,(R Z7269 u111 111),(R u1 Z401 1)⟩,⟨Z1498,Z5249,Z1498,Z1498⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5962 u68 68),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3471,(R Z6744 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u92 Z578 92),(R Z4777 u48 48),(R (R Z7500 u82 82) u83 83),(R u92 Z578 92)⟩,⟨(R u65 Z1698 65),Z5416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2703 116),Z6138,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3689,(R Z6852 u68 68),Z3689,Z3689⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z4903,(R Z7706 u88 88),(R (R Z859 u82 82) u83 83)⟩,⟨(R Z1894 u38 38),(R Z5561 u45 45),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2949 121),(R (R Z6360 u82 82) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3886,Z7005,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4238 u117 117),Z7159,(R (R Z162 u8 8) u20 20)⟩,⟨(R u92 Z1317 92),(R (R (R (R Z5032 u14 14) u45 45) u78 78) u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2189,(R Z5811 u117 117),Z2189,Z2189⟩,⟨Z3315,Z6630,Z3315,Z3315⟩⟩,⟨⟨(R u42 Z455 42),(R Z4625 u45 45),(R Z7326 u83 83),(R u42 Z455 42)⟩,⟨Z1566,(R Z5299 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z6000 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z6771 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R Z649 u78 78),Z4812,(R Z7552 u82 82),(R Z649 u78 78)⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u126 Z2809 126),Z6188,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3757,(R (R Z6871 u68 68) u111 111),Z3757,Z3757⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z4938 u14 14) u78 78),Z7776,(R Z1044 u23 23)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5586,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6404 u83 83),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3984,Z7045,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4061 u14 14) u78 78),Z7081,(R u1 Z12 1)⟩,⟨Z1110,(R (R (R Z4962 u14 14) u78 78) u117 117),Z7818,Z1110⟩,⟨(R u71 Z2019 71),(R Z5637 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6460,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4367,(R Z7199 u111 111),(R Z294 u78 78)⟩,⟨(R u92 Z1427 92),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u42 Z2244 42),(R Z5836 u45 45),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3355,Z6698,Z3355,Z3355⟩⟩,⟨⟨Z522,(R Z4711 u117 117),(R (R Z7412 u83 83) u88 88),Z522⟩,⟨Z1600,Z5322,Z1600,Z1600⟩,⟨(R u116 Z2598 116),(R Z6048 u82 82),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3591,(R (R Z6801 u68 68) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u111 111),Z4870,(R Z7613 u83 83),(R Z754 u111 111)⟩,⟨Z1817,Z5494,Z1817,Z1817⟩,⟨Z2856,Z6260,Z2856,Z2856⟩,⟨Z3825,(R Z6898 u111 111),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4094 u14 14) u48 48) u78 78),(R Z7102 u83 83),(R u65 Z30 65)⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R (R Z4983 u14 14) u45 45) u78 78),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u102 Z2069 102),(R Z5676 u117 117),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3200 126),(R Z6512 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4455 u117 117),Z7234,(R u71 Z330 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5222,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2289 u106 106),(R Z5863 u117 117),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3425,(R Z6727 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R (R Z4744 u14 14) u48 48) u78 78),Z7470,Z551⟩,⟨(R Z1656 u88 88),Z5354,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2651,Z6108,Z2651,Z2651⟩,⟨Z3642,(R Z6825 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R Z808 u78 78),(R Z4890 u117 117),Z7661,(R Z808 u78 78)⟩,⟨Z1845,Z5515,Z1845,Z1845⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6318,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3862,Z6942,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4114 u14 14) u78 78),Z7145,(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R (R Z5001 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5701,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3261 u111 111),Z6586,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,Z7274,(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z5257,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u45 45),(R Z5972 u68 68),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3491,(R Z6749 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u92 Z588 92),Z4782,(R (R Z7518 u82 82) u88 88),(R u92 Z588 92)⟩,⟨Z1712,(R Z5427 u117 117),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6148,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3696,(R Z6857 u68 68),Z3696,Z3696⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4924 u14 14) u78 78),(R Z7714 u88 88),(R Z885 u20 20)⟩,⟨(R u102 Z1902 102),(R Z5565 u45 45),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2953 121),(R Z6372 u82 82),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3923,Z7017,Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z194,Z4263,(R Z7164 u111 111),Z194⟩,⟨Z1355,(R (R (R Z5036 u14 14) u48 48) u78 78),Z1355,Z1355⟩,⟨Z2202,(R (R Z5817 u45 45) u48 48),Z2202,Z2202⟩,⟨Z3320,Z6638,Z3320,Z3320⟩⟩,⟨⟨(R Z487 u78 78),(R Z4641 u45 45),Z7364,(R Z487 u78 78)⟩,⟨(R Z1577 u23 23),(R Z5303 u117 117),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u57 Z2521 57),(R Z6008 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,(R Z6775 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4825,(R (R Z7561 u82 82) u111 111),(R u7 Z707 7)⟩,⟨Z1771,(R Z5473 u45 45),Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z6202,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,(R Z6877 u68 68),Z3778,Z3778⟩⟩,⟨⟨Z1051,(R (R (R Z4944 u14 14) u45 45) u78 78),Z7782,Z1051⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5594 u117 117),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3019 57),(R Z6416 u83 83),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4018 u45 45),Z7049,(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4069 u14 14) u78 78),(R Z7087 u82 82),(R u1 Z16 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4966 u14 14) u78 78),(R Z7824 u111 111),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2036,Z5641,Z2036,Z2036⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6472,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4375,(R Z7209 u82 82),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5056 u14 14) u78 78),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2251,(R Z5846 u48 48),Z2251,Z2251⟩,⟨Z3373,(R Z6713 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z531,Z4722,(R Z7418 u83 83),Z531⟩,⟨Z1604,Z5327,Z1604,Z1604⟩,⟨Z2629,(R Z6058 u88 88),Z2629,Z2629⟩,⟨Z3608,(R (R Z6809 u68 68) u83 83),Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u48 48),Z4875,(R Z7618 u83 83),(R (R (R Z780 u8 8) u14 14) u48 48)⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨Z2869,Z6276,Z2869,Z2869⟩,⟨Z3829,Z6905,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4099 u14 14) u78 78),Z7110,(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,(R (R Z5680 u45 45) u48 48),Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z6520 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4461,(R Z7244 u88 88),(R u71 Z362 71)⟩,⟨Z1481,Z5233,Z1481,Z1481⟩,⟨(R Z2294 u106 106),(R Z5869 u117 117),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3437,(R Z6733 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z561,(R (R Z4748 u14 14) u78 78),(R Z7476 u111 111),Z561⟩,⟨(R u1 Z1672 1),(R (R Z5390 u45 45) u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),(R Z6118 u83 83),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3651,(R (R Z6833 u68 68) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z4894 u117 117),Z7673,(R u1 Z814 1)⟩,⟨(R u116 Z1850 116),Z5520,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2921 116),Z6332,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z3868,(R Z6964 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4118 u14 14) u78 78),(R Z7149 u111 111),Z88⟩,⟨Z1282,(R (R Z5024 u14 14) u78 78),Z1282,Z1282⟩,⟨(R u42 Z2140 42),Z5705,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 Z3293 126),Z6602,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4590 u45 45),Z7279,(R u65 Z424 65)⟩,⟨Z1553,(R Z5287 u45 45),Z1553,Z1553⟩,⟨Z2500,(R (R Z5980 u68 68) u83 83),Z2500,Z2500⟩,⟨Z3501,(R Z6756 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R Z620 u14 14),(R Z4795 u117 117),(R Z7539 u82 82),(R Z620 u14 14)⟩,⟨(R u42 Z1732 42),(R Z5435 u45 45),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 Z2713 116),Z6168,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3715,(R Z6862 u68 68),Z3715,Z3715⟩⟩,⟨⟨(R Z890 u20 20),(R (R (R Z4930 u14 14) u48 48) u78 78),(R (R Z7720 u88 88) u111 111),(R Z890 u20 20)⟩,⟨(R u102 Z1954 102),Z5576,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2957 121),(R Z6380 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3951,Z7023,Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4311,Z7179,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5040 u14 14) u48 48) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2217,(R (R Z5821 u45 45) u48 48),Z2217,Z2217⟩,⟨Z3325,Z6654,Z3325,Z3325⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4666 u48 48),Z7377,(R (R Z491 u78 78) u106 106)⟩,⟨Z1582,(R Z5307 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2541 121),(R Z6016 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R Z6784 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4832,(R (R Z7582 u83 83) u88 88),(R u7 Z716 7)⟩,⟨Z1782,Z5478,Z1782,Z1782⟩,⟨Z2827,Z6212,Z2827,Z2827⟩,⟨Z3784,Z6885,Z3784,Z3784⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z4948 u14 14) u78 78) u117 117),(R Z7788 u111 111),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),Z5619,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z6424 u83 83),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4034 u117 117),(R Z7057 u88 88),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4073 u14 14) u78 78),(R Z7091 u82 82),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),(R (R Z4973 u14 14) u78 78),(R Z7837 u111 111),(R u71 Z1169 71)⟩,⟨(R (R Z2055 u8 8) u48 48),Z5645,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6484 u111 111),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4406 u117 117),(R Z7220 u83 83),(R u71 Z321 71)⟩,⟨(R u92 Z1439 92),Z5208,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u42 Z2258 42),Z5854,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3384,(R (R Z6717 u68 68) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z541,(R (R Z4734 u14 14) u78 78),(R Z7440 u88 88),Z541⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5340,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6074,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R (R Z6814 u68 68) u83 83),Z3613,Z3613⟩⟩,⟨⟨Z794,(R Z4881 u45 45),(R Z7623 u83 83),Z794⟩,⟨Z1829,Z5502,Z1829,Z1829⟩,⟨(R Z2875 u117 117),(R Z6294 u82 82),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z3835,Z6911,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7121 u88 88),(R u1 Z38 1)⟩,⟨(R u57 Z1250 57),(R (R Z4993 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5686 u45 45),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3231,(R Z6532 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z387,Z4478,Z7265,Z387⟩,⟨Z1490,(R Z5243 u117 117),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5954 u68 68),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3446,(R Z6740 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R Z571 u28 28),Z4771,Z7485,(R Z571 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5402 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6126 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3665,(R Z6848 u68 68),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R Z4899 u117 117),(R Z7682 u111 111),(R u1 Z827 1)⟩,⟨(R u116 Z1861 116),(R Z5528 u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z2945 57),(R (R Z6350 u82 82) u83 83),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3882,Z6976,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4218,Z7154,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5028 u14 14) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5798 u48 48) u117 117),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3303 126),(R Z6618 u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4610,(R Z7294 u83 83),(R u65 Z431 65)⟩,⟨Z1559,(R Z5291 u45 45),Z1559,Z1559⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z5988 u68 68) u88 88),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3517,(R Z6760 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z641,(R Z4806 u48 48),(R Z7546 u82 82),Z641⟩,⟨(R u102 Z1750 102),(R Z5439 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6178 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3750,(R (R Z6866 u68 68) u111 111),Z3750,Z3750⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z4934 u14 14) u78 78),Z7770,(R (R Z942 u20 20) u23 23)⟩,⟨(R u102 Z1962 102),Z5580,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2961 121),(R (R Z6390 u82 82) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3967,(R Z7039 u82 82),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,(R Z7188 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1370 92),(R (R Z5044 u14 14) u78 78),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2225,(R Z5827 u45 45),Z2225,Z2225⟩,⟨Z3333,(R Z6664 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z499,Z4682,(R Z7385 u111 111),Z499⟩,⟨Z1589,Z5311,Z1589,Z1589⟩,⟨(R Z2556 u117 117),(R Z6028 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,(R Z6788 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),Z4836,(R Z7604 u83 83),(R u7 Z723 7)⟩,⟨Z1790,(R Z5482 u45 45),Z1790,Z1790⟩,⟨Z2833,(R Z6222 u111 111),Z2833,Z2833⟩,⟨Z3801,Z6889,Z3801,Z3801⟩⟩,⟨⟨Z1077,(R (R Z4952 u14 14) u78 78),Z7797,Z1077⟩,⟨(R u7 Z1993 7),Z5623,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6434 u83 83),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4047,(R Z7069 u83 83),Z4047,Z4047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4058 u14 14) u78 78),Z7076,(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4959 u14 14) u48 48) u78 78),Z7808,(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5629 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3056 121),(R Z6448 u83 83),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4358,Z7196,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5049 u14 14) u78 78),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2240 u111 111),(R (R Z5833 u45 45) u117 117),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3351,(R Z6680 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z515,(R Z4695 u117 117),(R Z7405 u82 82),Z515⟩,⟨Z1595,Z5318,Z1595,Z1595⟩,⟨(R (R Z2585 u54 54) u58 58),Z6042,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3577,(R (R Z6797 u68 68) u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z742 71),Z4847,(R (R Z7609 u83 83) u111 111),(R u71 Z742 71)⟩,⟨Z1814,(R Z5488 u48 48),Z1814,Z1814⟩,⟨(R Z2848 u23 23),(R Z6244 u83 83),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3822,Z6895,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4091 u14 14) u45 45) u78 78),(R Z7099 u83 83),(R u65 Z26 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z4978 u14 14) u78 78),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2061,Z5651,Z2061,Z2061⟩,⟨(R u126 Z3195 126),(R Z6504 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4423,(R Z7227 u88 88),(R u71 Z327 71)⟩,⟨Z1464,(R Z5218 u117 117),Z1464,Z1464⟩,⟨Z2285,Z5860,Z2285,Z2285⟩,⟨Z3413,(R Z6724 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z547,(R (R Z4739 u14 14) u78 78),(R Z7465 u111 111),Z547⟩,⟨(R u92 Z1638 92),(R Z5348 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u116 Z2644 116),Z6098,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3619,(R Z6822 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R Z805 u78 78),(R Z4887 u48 48),Z7654,(R Z805 u78 78)⟩,⟨(R Z1842 u52 52),Z5508,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6306 u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3859,Z6939,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4111 u14 14) u78 78),Z7138,(R u1 Z43 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5697,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3258 u111 111),Z6580,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4498 u117 117),Z7271,(R u1 Z402 1)⟩,⟨Z1499,(R Z5250 u45 45),Z1499,Z1499⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z5964 u68 68),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3472,(R (R Z6745 u68 68) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z579,Z4779,(R Z7505 u82 82),Z579⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2704 116),Z6142,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3690,(R (R Z6853 u68 68) u111 111),Z3690,Z3690⟩⟩,⟨⟨Z873,(R (R Z4921 u14 14) u78 78),(R Z7708 u88 88),Z873⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5562 u45 45) u117 117),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2950 121),(R Z6366 u82 82),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3895,Z7009,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4240 u117 117),(R Z7160 u111 111),(R Z163 u8 8)⟩,⟨(R u92 Z1326 92),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2194,(R Z5813 u117 117),Z2194,Z2194⟩,⟨Z3317,Z6632,Z3317,Z3317⟩⟩,⟨⟨(R u42 Z456 42),(R Z4627 u45 45),Z7337,(R u42 Z456 42)⟩,⟨Z1569,Z5300,Z1569,Z1569⟩,⟨(R u57 Z2515 57),(R Z6002 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R Z6772 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R Z650 u78 78),Z4813,(R Z7553 u82 82),(R Z650 u78 78)⟩,⟨Z1766,Z5451,Z1766,Z1766⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6190 u88 88),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3763,(R Z6873 u68 68),Z3763,Z3763⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z4939 u14 14) u78 78),Z7777,(R Z1046 u23 23)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5589,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6406 u83 83) u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3998,Z7046,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4062 u14 14) u78 78),(R (R Z7082 u82 82) u83 83),(R u1 Z13 1)⟩,⟨Z1112,(R (R Z4963 u14 14) u78 78),Z7819,Z1112⟩,⟨(R u71 Z2022 71),Z5638,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z6464,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4371,(R Z7203 u82 82),(R u7 Z308 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u42 Z2245 42),(R Z5837 u45 45),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3357,Z6700,Z3357,Z3357⟩⟩,⟨⟨Z523,(R Z4718 u117 117),(R Z7415 u83 83),Z523⟩,⟨Z1601,(R Z5323 u117 117),Z1601,Z1601⟩,⟨(R Z2611 u82 82),(R Z6050 u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3593,(R (R Z6802 u68 68) u82 82),Z3593,Z3593⟩⟩,⟨⟨Z758,(R Z4872 u117 117),(R Z7614 u83 83),Z758⟩,⟨Z1818,(R Z5495 u117 117),Z1818,Z1818⟩,⟨Z2859,Z6264,Z2859,Z2859⟩,⟨Z3826,Z6900,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4095 u14 14) u48 48) u78 78),(R Z7103 u83 83),(R u65 Z31 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z4984 u14 14) u48 48) u78 78),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u102 Z2070 102),Z5677,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3201 126),(R Z6514 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4456 u117 117),(R Z7241 u88 88),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5223,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2290 u106 106),(R Z5864 u117 117),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3427,(R (R Z6728 u68 68) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z553,(R (R Z4745 u14 14) u78 78),(R Z7471 u111 111),Z553⟩,⟨Z1659,Z5362,Z1659,Z1659⟩,⟨Z2656,Z6110,Z2656,Z2656⟩,⟨Z3645,(R (R Z6830 u68 68) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z809,Z4891,Z7663,Z809⟩,⟨Z1846,(R Z5517 u117 117),Z1846,Z1846⟩,⟨(R u116 Z2905 116),Z6322,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3863,(R Z6943 u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4115 u14 14) u78 78),Z7146,(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5021 u14 14) u45 45) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z5702 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u111 111),(R Z6592 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z418 65),Z4509,(R Z7275 u111 111),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5283,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2497,(R (R Z5974 u68 68) u82 82),Z2497,Z2497⟩,⟨Z3495,(R (R Z6750 u68 68) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u92 Z591 92),Z4783,(R Z7533 u82 82),(R u92 Z591 92)⟩,⟨(R u42 Z1714 42),Z5429,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6150,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3708,(R Z6858 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4925 u14 14) u78 78),(R (R Z7715 u88 88) u111 111),(R Z886 u20 20)⟩,⟨(R Z1923 u117 117),(R Z5570 u48 48),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6374 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3927,Z7018,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R Z7167 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R (R Z5037 u14 14) u48 48) u78 78),Z1358,Z1358⟩,⟨Z2207,(R (R Z5818 u45 45) u48 48),Z2207,Z2207⟩,⟨Z3321,(R Z6642 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4645 u45 45),Z7366,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1579 u23 23),Z5304,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u57 Z2524 57),(R Z6010 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R (R Z6779 u68 68) u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4826,(R Z7563 u82 82),(R u7 Z710 7)⟩,⟨Z1773,(R Z5474 u48 48),Z1773,Z1773⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6204,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3780,(R (R Z6878 u68 68) u111 111),Z3780,Z3780⟩⟩,⟨⟨Z1054,(R (R (R Z4945 u14 14) u48 48) u78 78),Z7783,Z1054⟩,⟨Z1977,Z5595,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z6418 u83 83),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4022 u48 48),(R Z7050 u111 111),(R Z4022 u48 48),(R Z4022 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4070 u14 14) u78 78),(R Z7088 u82 82),(R u1 Z17 1)⟩,⟨(R Z1126 u88 88),(R (R Z4967 u14 14) u78 78),(R Z7827 u111 111),(R Z1126 u88 88)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z5642,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6476,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4390 u45 45),(R Z7210 u82 82),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5200 u45 45),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2252,(R (R Z5848 u48 48) u117 117),Z2252,Z2252⟩,⟨Z3375,(R Z6714 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z535,Z4727,(R Z7419 u83 83),Z535⟩,⟨Z1605,(R Z5333 u48 48),Z1605,Z1605⟩,⟨Z2631,(R Z6060 u88 88),Z2631,Z2631⟩,⟨Z3609,(R (R Z6810 u68 68) u83 83),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u48 48),(R Z4877 u45 45),(R Z7619 u83 83),(R (R (R Z782 u8 8) u14 14) u48 48)⟩,⟨Z1823,(R Z5499 u117 117),Z1823,Z1823⟩,⟨(R Z2872 u117 117),Z6280,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z3830,(R Z6906 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4101 u14 14) u78 78),Z7112,Z35⟩,⟨(R u57 Z1244 57),(R (R Z4988 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,(R Z5682 u45 45),Z2076,Z2076⟩,⟨(R u126 Z3208 126),(R (R Z6522 u88 88) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4462,Z7259,(R u71 Z364 71)⟩,⟨Z1484,Z5234,Z1484,Z1484⟩,⟨Z2339,(R Z5870 u117 117),Z2339,Z2339⟩,⟨Z3441,(R (R Z6734 u68 68) u82 82),Z3441,Z3441⟩⟩,⟨⟨Z564,(R (R Z4749 u14 14) u78 78),Z7479,Z564⟩,⟨(R u1 Z1674 1),(R Z5392 u45 45),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6120 u83 83),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3656,(R (R Z6834 u68 68) u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),Z4895,Z7674,(R u1 Z817 1)⟩,⟨(R u116 Z1852 116),Z5523,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2928 u88 88),(R Z6338 u111 111),(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z3875,(R Z6965 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u14 14) u78 78),Z7151,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1288,(R (R (R Z5025 u14 14) u78 78) u117 117),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5706,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3294 126),Z6610,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4594 u48 48),Z7283,(R u65 Z427 65)⟩,⟨Z1554,(R (R Z5288 u45 45) u117 117),Z1554,Z1554⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5982 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3503,(R Z6757 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4799,(R Z7540 u82 82),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1735 u38 38),(R Z5436 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2735,Z6172,Z2735,Z2735⟩,⟨Z3716,(R Z6863 u68 68),Z3716,Z3716⟩⟩,⟨⟨Z932,(R (R Z4931 u14 14) u78 78),(R (R Z7727 u88 88) u111 111),Z932⟩,⟨(R u102 Z1956 102),(R Z5577 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2958 121),(R Z6382 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3955,(R Z7024 u111 111),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4315,Z7182,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5041 u14 14) u48 48) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2219,(R Z5823 u45 45),Z2219,Z2219⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4667 u48 48),Z7379,(R (R Z492 u78 78) u106 106)⟩,⟨Z1583,(R Z5308 u117 117),Z1583,Z1583⟩,⟨(R u121 Z2542 121),(R (R Z6018 u68 68) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R Z6785 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4833,(R (R Z7584 u83 83) u88 88),(R u7 Z719 7)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨Z2828,Z6214,Z2828,Z2828⟩,⟨Z3786,Z6886,Z3786,Z3786⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z4949 u14 14) u78 78),Z7790,(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),Z5620,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z6428 u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4038,Z7062,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4074 u14 14) u78 78),(R (R Z7092 u82 82) u111 111),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R (R Z4974 u14 14) u78 78),Z7839,(R u71 Z1171 71)⟩,⟨(R (R (R Z2056 u8 8) u38 38) u48 48),(R Z5647 u117 117),(R (R (R Z2056 u8 8) u38 38) u48 48),(R (R (R Z2056 u8 8) u38 38) u48 48)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z6492,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u117 117),(R Z7221 u83 83),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5209,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2262,Z5855,Z2262,Z2262⟩,⟨Z3385,(R (R Z6718 u68 68) u83 83),Z3385,Z3385⟩⟩,⟨⟨Z543,(R (R Z4735 u14 14) u78 78),Z7455,Z543⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5343,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6076,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,(R (R (R Z6815 u68 68) u83 83) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z801,(R Z4882 u45 45),(R (R Z7624 u83 83) u111 111),Z801⟩,⟨Z1831,(R Z5504 u117 117),Z1831,Z1831⟩,⟨Z2876,(R Z6296 u82 82),Z2876,Z2876⟩,⟨Z3837,Z6912,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4106 u14 14) u78 78) u117 117),(R Z7122 u88 88),(R u1 Z39 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5690 u48 48),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6570,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4481 u45 45),Z7266,(R u1 Z389 1)⟩,⟨Z1495,Z5244,Z1495,Z1495⟩,⟨(R Z2347 u111 111),(R Z5956 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3447,(R Z6741 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z573,Z4772,(R (R Z7494 u82 82) u83 83),Z573⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2700 116),(R Z6128 u88 88),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3666,(R Z6849 u68 68),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z828 1),(R Z4900 u117 117),(R Z7699 u88 88),(R u1 Z828 1)⟩,⟨(R Z1866 u68 68),Z5530,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z2946 57),(R (R Z6352 u82 82) u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3883,(R Z6985 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u45 45),(R Z7155 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2151 42),(R Z5800 u48 48),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3304 126),(R Z6620 u111 111),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z436,Z4614,Z7301,Z436⟩,⟨Z1560,(R Z5292 u48 48),Z1560,Z1560⟩,⟨(R Z2506 u110 110),(R Z5994 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3519,(R (R Z6761 u68 68) u111 111),Z3519,Z3519⟩⟩,⟨⟨Z644,Z4807,(R Z7547 u82 82),Z644⟩,⟨(R u102 Z1751 102),Z5440,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6180 u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3752,(R Z6868 u68 68),Z3752,Z3752⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4935 u14 14) u78 78),Z7771,(R Z943 u23 23)⟩,⟨(R u102 Z1963 102),(R Z5582 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2962 121),(R (R Z6392 u82 82) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3971,(R Z7040 u83 83),Z3971,Z3971⟩⟩⟩,⟨⟨⟨Z247,(R Z4338 u45 45),(R Z7191 u88 88),Z247⟩,⟨(R u92 Z1373 92),(R (R Z5045 u14 14) u78 78),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2230,(R (R Z5828 u45 45) u117 117),Z2230,Z2230⟩,⟨Z3335,Z6670,Z3335,Z3335⟩⟩,⟨⟨Z500,Z4683,(R Z7392 u111 111),Z500⟩,⟨Z1590,Z5312,Z1590,Z1590⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3570,(R Z6789 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z4837,(R Z7605 u83 83),(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5484 u45 45) u117 117),Z1791,Z1791⟩,⟨Z2836,(R Z6224 u111 111),Z2836,Z2836⟩,⟨Z3803,(R Z6890 u88 88),Z3803,Z3803⟩⟩,⟨⟨Z1079,(R (R Z4953 u14 14) u78 78),Z7798,Z1079⟩,⟨(R u7 Z1995 7),Z5624,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6436 u83 83),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4054 u14 14) u78 78),Z7070,(R (R Z4054 u14 14) u78 78),(R (R Z4054 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4059 u14 14) u78 78),Z7078,(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4960 u14 14) u78 78),(R Z7809 u111 111),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5630 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3057 121),(R Z6450 u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4360,Z7197,(R u102 Z289 102)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5050 u14 14) u78 78),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2241 u111 111),(R (R Z5834 u45 45) u117 117),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,Z6688,Z3352,Z3352⟩⟩,⟨⟨Z518,Z4698,(R Z7406 u82 82),Z518⟩,⟨Z1597,(R Z5319 u45 45),Z1597,Z1597⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6044,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3579,(R (R Z6798 u68 68) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),Z4848,(R Z7611 u83 83),(R u71 Z745 71)⟩,⟨Z1815,(R Z5492 u48 48),Z1815,Z1815⟩,⟨(R Z2849 u23 23),Z6248,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3823,Z6896,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4092 u14 14) u45 45) u78 78),(R Z7100 u83 83),(R u65 Z27 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z4979 u14 14) u78 78),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u102 Z2067 102),Z5652,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3197 126),(R Z6506 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4434,Z7232,(R u71 Z328 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5220,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2286,Z5861,Z2286,Z2286⟩,⟨Z3422,(R Z6725 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R Z4742 u14 14) u78 78),Z7468,Z548⟩,⟨(R u92 Z1644 92),Z5349,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2645 116),Z6100,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3620,(R Z6823 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R Z806 u78 78),(R Z4888 u48 48),Z7659,(R Z806 u78 78)⟩,⟨(R Z1843 u52 52),Z5509,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6308 u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3860,Z6940,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4112 u14 14) u78 78),Z7139,(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),(R (R Z4999 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5698 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3259,Z6582,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z404 1),Z4502,Z7272,(R u1 Z404 1)⟩,⟨(R u126 Z1530 126),(R Z5254 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5968 u68 68),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3488,(R Z6747 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u92 Z582 92),(R Z4780 u117 117),(R Z7506 u82 82),(R u92 Z582 92)⟩,⟨(R u65 Z1701 65),(R Z5423 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6144,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3691,(R Z6855 u68 68),Z3691,Z3691⟩⟩,⟨⟨Z882,(R (R Z4922 u14 14) u78 78),(R Z7712 u88 88),Z882⟩,⟨(R Z1897 u45 45),(R Z5563 u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),(R Z6368 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3899 u14 14) u78 78),Z7012,(R (R Z3899 u14 14) u78 78),(R (R Z3899 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4246,Z7162,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1339 u82 82),(R (R (R Z5034 u14 14) u45 45) u78 78),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2196,Z5814,Z2196,Z2196⟩,⟨Z3318,Z6634,Z3318,Z3318⟩⟩,⟨⟨(R u42 Z460 42),(R Z4631 u45 45),(R Z7347 u88 88),(R u42 Z460 42)⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R u57 Z2516 57),(R Z6004 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3528,(R Z6773 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z651,Z4817,(R (R Z7554 u82 82) u111 111),Z651⟩,⟨Z1768,Z5452,Z1768,Z1768⟩,⟨(R u126 Z2813 126),(R Z6192 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3775,(R Z6874 u68 68),Z3775,Z3775⟩⟩,⟨⟨(R Z1047 u23 23),(R (R Z4940 u14 14) u78 78),Z7778,(R Z1047 u23 23)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5590 u45 45),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6408 u83 83) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4002,Z7047,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4063 u14 14) u78 78),(R Z7083 u82 82),(R u1 Z14 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4964 u14 14) u78 78),(R Z7820 u111 111),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2024 u111 111),(R Z5639 u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3071,Z6466,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z311 7),Z4373,(R (R Z7204 u82 82) u88 88),(R u7 Z311 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5054 u14 14) u78 78),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u42 Z2246 42),(R Z5840 u48 48),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3359,(R Z6706 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z525,(R Z4719 u117 117),(R Z7416 u83 83),Z525⟩,⟨Z1602,Z5324,Z1602,Z1602⟩,⟨Z2613,(R Z6052 u83 83),Z2613,Z2613⟩,⟨Z3594,(R (R Z6805 u68 68) u82 82),Z3594,Z3594⟩⟩,⟨⟨Z764,Z4873,(R (R Z7615 u83 83) u111 111),Z764⟩,⟨Z1819,Z5496,Z1819,Z1819⟩,⟨Z2860,Z6268,Z2860,Z2860⟩,⟨Z3827,Z6902,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4096 u14 14) u48 48) u78 78),(R Z7106 u83 83),(R u65 Z32 65)⟩,⟨Z1235,(R (R Z4985 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u102 Z2071 102),Z5678,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3203 126),(R Z6516 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4458,(R Z7242 u88 88),(R u71 Z332 71)⟩,⟨Z1475,(R Z5227 u45 45),Z1475,Z1475⟩,⟨(R Z2291 u106 106),Z5866,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3428,(R Z6731 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z555,(R (R Z4746 u14 14) u78 78),Z7474,Z555⟩,⟨(R u1 Z1663 1),Z5384,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u83 83),Z6112,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3647,(R (R Z6831 u68 68) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z810 u78 78),Z4892,Z7667,(R Z810 u78 78)⟩,⟨(R u116 Z1847 116),Z5518,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2910 116),Z6324,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3864,(R Z6953 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4116 u14 14) u78 78),Z7147,(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5022 u14 14) u48 48) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),(R Z5703 u117 117),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3291 126),Z6598,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4510,Z7277,(R u65 Z421 65)⟩,⟨(R u126 Z1544 126),(R (R Z5285 u45 45) u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2498,(R (R Z5976 u68 68) u82 82),Z2498,Z2498⟩,⟨Z3498,(R (R Z6751 u68 68) u83 83),Z3498,Z3498⟩⟩,⟨⟨(R Z594 u68 68),Z4790,(R Z7535 u82 82),(R Z594 u68 68)⟩,⟨(R u42 Z1720 42),Z5431,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6152,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3712,(R Z6859 u68 68),Z3712,Z3712⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4928 u14 14) u78 78),(R Z7718 u88 88),(R Z887 u20 20)⟩,⟨(R u102 Z1951 102),(R Z5571 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2955 121),(R Z6376 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3939,(R Z7019 u111 111),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4291,Z7169,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,(R (R (R (R Z5038 u14 14) u48 48) u78 78) u117 117),Z1361,Z1361⟩,⟨Z2212,(R (R (R Z5819 u45 45) u48 48) u117 117),Z2212,Z2212⟩,⟨Z3322,(R Z6644 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4648 u45 45),(R Z7367 u111 111),(R (R Z489 u78 78) u106 106)⟩,⟨Z1580,Z5305,Z1580,Z1580⟩,⟨(R u57 Z2525 57),(R Z6012 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3547,(R (R Z6780 u68 68) u83 83),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),Z4829,(R Z7572 u83 83),(R u7 Z713 7)⟩,⟨Z1777,Z5475,Z1777,Z1777⟩,⟨Z2825,Z6206,Z2825,Z2825⟩,⟨Z3782,(R Z6880 u68 68),Z3782,Z3782⟩⟩,⟨⟨Z1070,(R (R Z4946 u14 14) u78 78),(R Z7784 u111 111),Z1070⟩,⟨(R u7 Z1981 7),Z5597,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z6420 u83 83),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4026,Z7052,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4071 u14 14) u78 78),(R Z7089 u82 82),(R u1 Z18 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z4971 u14 14) u45 45) u78 78),Z7829,(R Z1127 u82 82)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z5643 u117 117),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6478,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u45 45),(R Z7211 u82 82),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5203,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u42 Z2256 42),(R Z5850 u48 48),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3378,(R Z6715 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z538,Z4729,Z7428,Z538⟩,⟨Z1606,(R Z5336 u117 117),Z1606,Z1606⟩,⟨Z2632,Z6070,Z2632,Z2632⟩,⟨Z3610,(R (R Z6811 u68 68) u83 83),Z3610,Z3610⟩⟩,⟨⟨(R (R Z783 u8 8) u48 48),(R Z4878 u45 45),(R (R Z7620 u83 83) u111 111),(R (R Z783 u8 8) u48 48)⟩,⟨Z1825,Z5500,Z1825,Z1825⟩,⟨(R Z2873 u117 117),(R Z6284 u111 111),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3832,Z6909,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4102 u14 14) u78 78),Z7114,(R u1 Z36 1)⟩,⟨(R u57 Z1245 57),(R (R Z4989 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2081,(R (R Z5683 u45 45) u117 117),Z2081,Z2081⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6524 u88 88) u111 111),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4463,Z7261,(R u71 Z369 71)⟩,⟨Z1485,Z5235,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5871 u117 117),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3443,(R (R Z6735 u68 68) u83 83),Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4750 u14 14) u78 78),(R Z7480 u111 111),(R Z569 u28 28)⟩,⟨(R u1 Z1675 1),(R Z5395 u45 45),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2697 116),Z6122,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3658,(R (R Z6835 u68 68) u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),Z4897,(R Z7675 u111 111),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R Z5524 u45 45),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2939 57),(R Z6340 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R Z6967 u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4120 u14 14) u78 78),Z7152,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1296,(R (R Z5026 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5707,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3301 126),Z6612,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R Z7287 u111 111),(R u65 Z428 65)⟩,⟨Z1556,(R Z5289 u45 45),Z1556,Z1556⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5984 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3505,(R Z6758 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4800,(R Z7542 u82 82),(R (R Z623 u14 14) u45 45)⟩,⟨(R u102 Z1739 102),Z5437,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2738,Z6174,Z2738,Z2738⟩,⟨Z3719,(R Z6864 u68 68),Z3719,Z3719⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z4932 u14 14) u78 78),(R Z7729 u88 88),(R (R Z938 u20 20) u23 23)⟩,⟨(R u102 Z1957 102),Z5578,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2959 121),(R Z6384 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3959 u117 117),(R Z7031 u111 111),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,Z7184,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R (R Z5042 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2223,(R (R Z5824 u45 45) u117 117),Z2223,Z2223⟩,⟨Z3327,Z6658,Z3327,Z3327⟩⟩,⟨⟨Z493,Z4674,Z7383,Z493⟩,⟨Z1586,(R Z5309 u117 117),Z1586,Z1586⟩,⟨(R u121 Z2547 121),(R (R Z6020 u68 68) u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z6786 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R Z4834 u117 117),(R Z7599 u83 83),(R u7 Z720 7)⟩,⟨Z1788,Z5480,Z1788,Z1788⟩,⟨Z2830,Z6216,Z2830,Z2830⟩,⟨Z3787,(R Z6887 u82 82),Z3787,Z3787⟩⟩,⟨⟨(R Z1075 u117 117),(R (R Z4950 u14 14) u78 78),(R Z7791 u111 111),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5621 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z6430 u83 83),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4042,Z7064,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4076 u14 14) u78 78),(R Z7094 u82 82),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z4975 u14 14) u78 78) u117 117),(R Z7843 u111 111),(R u71 Z1175 71)⟩,⟨(R u102 Z2057 102),(R Z5648 u117 117),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6498 u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4411,(R Z7222 u83 83),(R u71 Z324 71)⟩,⟨(R u92 Z1443 92),Z5210,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2273,(R Z5857 u117 117),Z2273,Z2273⟩,⟨Z3386,(R Z6719 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z544,(R (R Z4736 u14 14) u78 78),Z7461,Z544⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5345 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6082,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,(R (R Z6817 u68 68) u83 83),Z3615,Z3615⟩⟩,⟨⟨Z802,(R Z4883 u48 48),(R (R Z7627 u83 83) u111 111),Z802⟩,⟨Z1833,(R Z5505 u117 117),Z1833,Z1833⟩,⟨(R Z2877 u117 117),(R Z6298 u83 83),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3839,Z6913,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7123 u88 88),(R u1 Z40 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5691 u48 48),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6572,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4486 u48 48),Z7267,(R u1 Z392 1)⟩,⟨Z1496,Z5245,Z1496,Z1496⟩,⟨Z2418,(R Z5958 u68 68),Z2418,Z2418⟩,⟨Z3469,(R Z6742 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u92 Z575 92),Z4775,(R (R Z7495 u82 82) u83 83),(R u92 Z575 92)⟩,⟨(R u65 Z1694 65),(R Z5414 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6134,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3668,(R Z6850 u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),Z4901,(R Z7701 u88 88),(R u65 Z854 65)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z6356 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3884,(R Z6986 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4230,Z7157,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5030 u14 14) u45 45) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5807 u117 117),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3305 126),Z6626,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,Z4618,Z7303,Z440⟩,⟨Z1563,(R Z5296 u48 48),Z1563,Z1563⟩,⟨Z2507,(R Z5996 u68 68),Z2507,Z2507⟩,⟨Z3521,(R Z6763 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z646 u78 78),Z4810,(R Z7548 u82 82),(R Z646 u78 78)⟩,⟨(R u102 Z1757 102),Z5441,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6182 u83 83),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3754,(R Z6869 u68 68),Z3754,Z3754⟩⟩,⟨⟨Z1023,(R (R Z4936 u14 14) u78 78),Z7772,Z1023⟩,⟨(R u102 Z1966 102),(R Z5583 u117 117),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2963 121),(R Z6398 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z3974 u14 14) u78 78),Z7041,(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4340 u45 45),Z7193,(R (R Z268 u8 8) u14 14)⟩,⟨(R u92 Z1377 92),(R (R Z5046 u14 14) u78 78),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2236 u111 111),(R Z5829 u45 45),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3337,Z6672,Z3337,Z3337⟩⟩,⟨⟨Z503,Z4690,Z7394,Z503⟩,⟨Z1591,Z5313,Z1591,Z1591⟩,⟨Z2570,Z6032,Z2570,Z2570⟩,⟨Z3572,(R (R Z6790 u68 68) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),Z4840,(R Z7606 u83 83),(R u71 Z733 71)⟩,⟨Z1799,(R Z5485 u45 45),Z1799,Z1799⟩,⟨Z2837,Z6232,Z2837,Z2837⟩,⟨Z3805,Z6892,Z3805,Z3805⟩⟩,⟨⟨Z1082,(R (R Z4954 u14 14) u78 78),Z7799,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z5625 u45 45) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),(R (R Z6438 u83 83) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4055 u14 14) u78 78),(R Z7071 u88 88),(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u14 14) u78 78),(R Z7079 u111 111),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4961 u14 14) u78 78),(R Z7812 u111 111),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5631 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),(R Z6452 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4362,Z7198,(R u102 Z292 102)⟩,⟨(R u92 Z1426 92),(R (R (R Z5051 u14 14) u78 78) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2242,(R Z5835 u45 45),Z2242,Z2242⟩,⟨Z3353,(R Z6690 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z519,Z4702,(R Z7407 u82 82),Z519⟩,⟨Z1598,(R Z5320 u48 48),Z1598,Z1598⟩,⟨(R u116 Z2589 116),(R Z6046 u82 82),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3589,(R (R Z6800 u68 68) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R Z4869 u48 48),(R Z7612 u83 83),(R u71 Z748 71)⟩,⟨Z1816,(R Z5493 u48 48),Z1816,Z1816⟩,⟨(R Z2850 u23 23),(R Z6252 u88 88),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3824,Z6897,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4093 u14 14) u48 48) u78 78),(R Z7101 u83 83),(R u65 Z28 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z4982 u14 14) u78 78),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u102 Z2068 102),(R Z5673 u48 48),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3199 126),(R Z6508 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4443 u48 48),Z7233,(R u71 Z329 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5221,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2287,Z5862,Z2287,Z2287⟩,⟨Z3424,(R Z6726 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z550,(R (R (R Z4743 u14 14) u45 45) u78 78),Z7469,Z550⟩,⟨(R u92 Z1651 92),Z5351,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u116 Z2647 116),Z6102,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3633,(R Z6824 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R Z807 u78 78),Z4889,Z7660,(R Z807 u78 78)⟩,⟨(R Z1844 u52 52),(R Z5513 u45 45),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6316,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3861,Z6941,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4113 u14 14) u78 78),Z7141,(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),(R (R Z5000 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3260 u111 111),Z6584,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z405 1),Z4504,Z7273,(R u1 Z405 1)⟩,⟨(R u126 Z1533 126),Z5255,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2426 u48 48),(R Z5970 u68 68),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3489,(R Z6748 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z584 92),Z4781,(R (R Z7516 u82 82) u88 88),(R u92 Z584 92)⟩,⟨(R u65 Z1704 65),Z5425,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6146,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3694,(R Z6856 u68 68),Z3694,Z3694⟩⟩,⟨⟨Z884,(R (R Z4923 u14 14) u78 78),(R Z7713 u88 88),Z884⟩,⟨(R u102 Z1899 102),(R Z5564 u45 45),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2952 121),(R Z6370 u82 82),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3915,Z7016,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4255,Z7163,(R (R Z166 u8 8) u20 20)⟩,⟨Z1341,(R (R (R Z5035 u14 14) u45 45) u78 78),Z1341,Z1341⟩,⟨Z2198,Z5816,Z2198,Z2198⟩,⟨Z3319,Z6636,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4633 u45 45) u117 117),(R Z7349 u88 88),(R Z461 u14 14)⟩,⟨(R Z1574 u23 23),Z5302,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2518 57),(R Z6006 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z6774 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z4822 u117 117),(R Z7557 u82 82),Z705⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6200,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3776,(R (R Z6875 u68 68) u111 111),Z3776,Z3776⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z4943 u14 14) u78 78),(R Z7779 u111 111),(R Z1049 u23 23)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5593,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,(R Z6414 u83 83),Z3018,Z3018⟩,⟨Z4014,Z7048,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4067 u14 14) u78 78),(R (R Z7084 u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4965 u14 14) u78 78),Z7823,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2030,Z5640,Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6468,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4374,(R Z7208 u82 82),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5055 u14 14) u78 78),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2250,(R Z5841 u48 48),Z2250,Z2250⟩,⟨Z3372,(R Z6708 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z529,(R Z4720 u117 117),(R Z7417 u83 83),Z529⟩,⟨Z1603,Z5326,Z1603,Z1603⟩,⟨Z2626,Z6056,Z2626,Z2626⟩,⟨Z3596,(R (R (R Z6807 u68 68) u83 83) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4874,(R Z7617 u83 83),(R (R Z779 u8 8) u14 14)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨Z2868,Z6272,Z2868,Z2868⟩,⟨Z3828,(R Z6903 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4098 u14 14) u78 78),(R Z7107 u88 88),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),(R (R Z4986 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2072 102),Z5679,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3204 126),(R Z6518 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4460,(R Z7243 u88 88),(R u71 Z333 71)⟩,⟨Z1476,(R Z5231 u117 117),Z1476,Z1476⟩,⟨(R Z2292 u106 106),Z5868,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3430,(R Z6732 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z557,(R (R (R Z4747 u14 14) u78 78) u117 117),Z7475,Z557⟩,⟨(R u1 Z1666 1),Z5387,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2693 116),(R Z6114 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3649,(R (R Z6832 u68 68) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z811,Z4893,Z7669,Z811⟩,⟨Z1849,Z5519,Z1849,Z1849⟩,⟨(R u116 Z2916 116),Z6328,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z3866,(R Z6955 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4117 u14 14) u78 78),Z7148,(R (R Z87 u68 68) u82 82)⟩,⟨(R u121 Z1280 121),(R (R Z5023 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2138 42),(R Z5704 u117 117),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3292 126),Z6600,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4511,Z7278,(R u65 Z422 65)⟩,⟨(R Z1547 u78 78),(R Z5286 u45 45),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2499,(R (R Z5978 u68 68) u83 83),Z2499,Z2499⟩,⟨Z3500,(R (R Z6753 u68 68) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4794,(R Z7538 u82 82),Z599⟩,⟨(R u42 Z1726 42),Z5434,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6158 u111 111),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3713,(R (R Z6860 u68 68) u111 111),Z3713,Z3713⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z4929 u14 14) u45 45) u78 78),(R Z7719 u88 88),(R Z888 u20 20)⟩,⟨(R u102 Z1953 102),(R Z5573 u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2956 121),(R Z6378 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3947 u48 48),Z7022,(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4294,Z7173,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5039 u14 14) u48 48) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2213,(R (R Z5820 u45 45) u48 48),Z2213,Z2213⟩,⟨Z3323,Z6652,Z3323,Z3323⟩⟩,⟨⟨(R Z490 u106 106),(R Z4665 u48 48),Z7370,(R Z490 u106 106)⟩,⟨Z1581,Z5306,Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R Z6014 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R (R Z6782 u68 68) u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z4831 u48 48),(R (R Z7581 u83 83) u88 88),(R u7 Z714 7)⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨Z2826,Z6208,Z2826,Z2826⟩,⟨Z3783,Z6884,Z3783,Z3783⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z4947 u14 14) u78 78),Z7787,(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5617 u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z6422 u83 83),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4030,(R Z7055 u83 83),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4072 u14 14) u78 78),(R Z7090 u82 82),(R u65 Z19 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4972 u14 14) u48 48) u78 78),(R Z7834 u111 111),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u48 48),Z5644,(R (R (R Z2054 u8 8) u38 38) u48 48),(R (R (R Z2054 u8 8) u38 38) u48 48)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6480,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4399,(R (R Z7212 u82 82) u111 111),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5204 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u42 Z2257 42),(R Z5852 u48 48),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3382,(R Z6716 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z540,Z4731,(R Z7438 u88 88),Z540⟩,⟨Z1614,Z5339,Z1614,Z1614⟩,⟨Z2633,Z6072,Z2633,Z2633⟩,⟨Z3611,(R (R Z6812 u68 68) u83 83),Z3611,Z3611⟩⟩,⟨⟨Z791,(R (R Z4879 u45 45) u117 117),(R Z7622 u83 83),Z791⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨(R Z2874 u117 117),Z6292,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3833,Z6910,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u14 14) u78 78),(R Z7120 u88 88),(R u1 Z37 1)⟩,⟨(R u57 Z1248 57),(R (R Z4990 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5685 u45 45),Z2083,Z2083⟩,⟨Z3211,(R Z6530 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4467,(R Z7262 u111 111),(R (R Z386 u68 68) u88 88)⟩,⟨Z1487,Z5241,Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u111 111),Z5872,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3445,(R (R Z6737 u68 68) u88 88),Z3445,Z3445⟩⟩,⟨⟨(R Z570 u28 28),Z4769,(R Z7483 u111 111),(R Z570 u28 28)⟩,⟨(R u1 Z1677 1),(R Z5401 u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2698 116),Z6124,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3663,(R (R (R Z6836 u68 68) u88 88) u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z4898 u117 117),Z7677,(R u1 Z825 1)⟩,⟨(R u116 Z1858 116),Z5527,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2941 57),Z6348,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,(R (R Z6968 u83 83) u111 111),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,Z7153,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5027 u14 14) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5789 u45 45) u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3302 126),Z6614,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4602,Z7289,(R u65 Z430 65)⟩,⟨Z1557,(R Z5290 u45 45),Z1557,Z1557⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z5986 u68 68) u88 88),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3506,(R Z6759 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R Z625 u45 45),Z4804,(R Z7545 u82 82),(R Z625 u45 45)⟩,⟨(R u102 Z1744 102),Z5438,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6176,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3722,(R Z6865 u68 68),Z3722,Z3722⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R (R Z4933 u14 14) u78 78) u117 117),Z7769,(R (R Z940 u20 20) u23 23)⟩,⟨(R u102 Z1960 102),Z5579,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2960 121),(R Z6386 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3963,Z7038,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R Z7185 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,(R Z5826 u45 45),Z2224,Z2224⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩,⟨⟨Z496,(R Z4679 u117 117),Z7384,Z496⟩,⟨Z1588,Z5310,Z1588,Z1588⟩,⟨(R u121 Z2548 121),(R Z6026 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z6787 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),Z4835,(R Z7601 u83 83),(R u7 Z722 7)⟩,⟨Z1789,(R (R Z5481 u45 45) u48 48),Z1789,Z1789⟩,⟨Z2831,Z6218,Z2831,Z2831⟩,⟨Z3789,(R Z6888 u83 83),Z3789,Z3789⟩⟩,⟨⟨Z1076,(R (R Z4951 u14 14) u78 78),Z7793,Z1076⟩,⟨(R u7 Z1992 7),Z5622,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z6432 u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4046,(R Z7068 u82 82),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4086 u14 14) u78 78),(R Z7095 u83 83),(R u65 Z23 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z4976 u14 14) u78 78),Z7845,(R (R Z1177 u83 83) u88 88)⟩,⟨(R u102 Z2058 102),(R Z5649 u117 117),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6500 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4417,(R Z7223 u83 83),(R u71 Z325 71)⟩,⟨Z1447,Z5213,Z1447,Z1447⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,⟨Z3388,(R (R Z6720 u68 68) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z545,(R (R Z4737 u14 14) u78 78),Z7463,Z545⟩,⟨(R u92 Z1633 92),Z5346,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u116 Z2640 116),Z6086,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,(R (R Z6818 u68 68) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z803,(R (R Z4885 u48 48) u117 117),(R Z7629 u83 83),Z803⟩,⟨Z1836,Z5506,Z1836,Z1836⟩,⟨Z2878,(R Z6300 u83 83),Z2878,Z2878⟩,⟨Z3854,Z6926,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7124 u88 88),(R u1 Z41 1)⟩,⟨(R u57 Z1254 57),(R (R Z4996 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2097 57),(R Z5692 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6574,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,Z7268,(R u1 Z398 1)⟩,⟨Z1497,Z5246,Z1497,Z1497⟩,⟨Z2420,(R Z5960 u68 68),Z2420,Z2420⟩,⟨Z3470,(R Z6743 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z576,(R Z4776 u45 45),(R (R Z7497 u82 82) u83 83),Z576⟩,⟨(R u65 Z1695 65),Z5415,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6136,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3670,(R Z6851 u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),Z4902,(R Z7705 u88 88),(R u65 Z856 65)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5560 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6358 u82 82) u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3885,Z7003,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z156,Z4231,Z7158,Z156⟩,⟨(R u92 Z1315 92),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5810,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3306 126),Z6628,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4624 u45 45) u48 48),(R Z7314 u82 82),(R u42 Z450 42)⟩,⟨Z1565,Z5298,Z1565,Z1565⟩,⟨(R u57 Z2509 57),(R Z5998 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z6764 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R Z647 u78 78),Z4811,(R Z7551 u82 82),(R Z647 u78 78)⟩,⟨(R Z1762 u106 106),Z5445,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2745 u61 61),(R Z6184 u83 83),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3756,(R Z6870 u68 68),Z3756,Z3756⟩⟩,⟨⟨Z1032,(R (R Z4937 u14 14) u78 78),Z7775,Z1032⟩,⟨(R u102 Z1969 102),Z5584,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2964 121),(R Z6400 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3982,(R Z7042 u88 88),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4347,Z7194,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1393 u83 83),(R (R (R Z5047 u14 14) u78 78) u117 117),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R Z2237 u111 111),(R Z5831 u45 45),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3339,Z6674,Z3339,Z3339⟩⟩,⟨⟨Z512,Z4691,(R (R Z7398 u82 82) u83 83),Z512⟩,⟨Z1592,Z5314,Z1592,Z1592⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6034,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3574,(R (R Z6794 u68 68) u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z736 71),(R Z4842 u48 48),(R Z7607 u83 83),(R u71 Z736 71)⟩,⟨Z1805,(R Z5486 u45 45),Z1805,Z1805⟩,⟨Z2839,Z6236,Z2839,Z2839⟩,⟨Z3806,Z6893,Z3806,Z3806⟩⟩,⟨⟨Z1088,(R (R Z4957 u14 14) u78 78),(R Z7800 u111 111),Z1088⟩,⟨(R u7 Z1997 7),(R Z5626 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R (R Z6440 u83 83) u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4056 u14 14) u78 78),Z7074,(R (R Z4056 u14 14) u78 78),(R (R Z4056 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38601 ok38601)
