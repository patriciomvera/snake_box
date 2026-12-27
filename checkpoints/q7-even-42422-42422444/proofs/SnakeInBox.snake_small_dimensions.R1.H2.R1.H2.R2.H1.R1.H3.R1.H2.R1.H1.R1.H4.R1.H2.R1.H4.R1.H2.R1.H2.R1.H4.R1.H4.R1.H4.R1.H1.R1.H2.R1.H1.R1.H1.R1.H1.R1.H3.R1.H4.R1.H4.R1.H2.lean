import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s42362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7674755343157132083220) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9150620974244193681436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 729159) (lf 1035927976699265078) (lf 729159) (lf 729159)) (node (lf 843877) (lf 1130493677161185312) (lf 843877) (lf 843877))) (node (node (lf 112160656171140) (lf 3441021) (lf 7453250305681208459296) (lf 112160656171140)) (node (lf 24741897609229) (lf 8855401018067335692328) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827019) (lf 9150621000632472748108) (lf 1827019) (lf 1827019)) (node (lf 132507124990128) (lf 1130512370872401982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256777044239291965446) (lf 1116994970222805003) (lf 7453367404769078444074) (lf 10256777044239291965446)) (node (lf 3557072917) (lf 963864884968865836) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 9150666044325327929434) (lf 119311441649815) (lf 119311441649815)) (node (lf 958525) (lf 7305631303900850290696) (lf 958525) (lf 958525))) (node (node (lf 990879889489035404) (lf 7822194192156302082076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 8855401024664405458996) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1130494775330652172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 7231817308207136849932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7453250300183650320406) (lf 1597603)) (node (lf 3288670247) (lf 7527082322370501181480) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 8265105217603160948794) (lf 58829979623499) (lf 58829979623499)) (node (lf 925737) (lf 1130500274499485732) (lf 925737) (lf 925737))) (node (node (lf 2214731785) (lf 963856087935844363) (lf 7969930276531855818784) (lf 2214731785)) (node (lf 130304007577741) (lf 1116985074618499112) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 1008922871475208276) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 1103496271203270726) (lf 2007267) (lf 2007267))) (node (node (lf 14563942537) (lf 981902372551442443) (lf 7674755358550294872112) (lf 14563942537)) (node (lf 34638307680295) (lf 1035922479141126188) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 1117024657037197412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 7305676339897124077576) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455674384) (lf 9150395794262824747036) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5033730115) (lf 1116991671688265780) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 1130485979774369812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7453223273088327909388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 7231844337501482516506) (lf 10000375941)) (node (lf 92919941079177) (lf 8633895973994342301736) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1080966172667314234) (lf 1679437) (lf 1679437)) (node (lf 9224444022773874507946) (lf 1103486373450989606) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403111059) (lf 963864884028997643) (lf 7969876235535350530084) (lf 10403111059)) (node (lf 1450033) (lf 8855247897879028072492) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8486484176279750525014) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 1103512764549021776) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897410068490) (lf 1080987063388209163) (lf 7969930296323065118788) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 8486322028001467220020) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454570708) (lf 1130484879457419272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 8781541966586139164680) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 8486421093999130017820) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1130491477466808342) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 7969876222341210996748) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106507) (lf 3342703) (lf 7969876230037792391194) (lf 106507)) (node (lf 90068884532266470469812234) (lf 8633995053186144632872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323589) (lf 9150548943038434689100) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 1103490771766001706) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 1035926877187244043) (lf 7305793449980110340134) (lf 99516339626131)) (node (lf 3959873587) (lf 8633913990591875072044) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9150639020528540401750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478020867438799962132) (lf 6346436651858344083484) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584825526706189451290) (lf 8633995059783214399540) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675162) (lf 909801899371872264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 6493920523659648335884) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552483) (lf 8265123215508996046876) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 8265105215404137693238) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7674539170375017906196) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3457357) (lf 8191291198819703324692) (lf 286727)) (node (lf 127004935774371) (lf 6862963506918730334248) (lf 127004935774371) (lf 127004935774371)) (node (lf 663621) (lf 8634112154473037873206) (lf 663621) (lf 663621)) (node (lf 7584145449) (lf 1130507970812559392) (lf 7584145449) (lf 7584145449))) (node (node (lf 139275) (lf 3359103) (lf 7305793446681575456800) (lf 139275)) (node (lf 90671650296583557193433100) (lf 8486484150990983086120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1958111) (lf 8265105231896812109908) (lf 1958111) (lf 1958111)) (node (lf 974965) (lf 1130517868430622782) (lf 974965) (lf 974965))) (node (node (lf 14429905047) (lf 112156897542155) (lf 7969885246033140170794) (lf 14429905047)) (node (lf 134152566751396) (lf 9150548925446248644652) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804116066455) (lf 1117015860944076896) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007277) (lf 7231862342004387381256) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 4228341791) (lf 8486484157588052852788) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1130507969470382092) (lf 6376087639) (lf 6376087639)) (node (lf 3211553) (lf 8191048000041778364428) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 2751782921) (lf 8264952085320225423400) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519691862294538) (lf 9150548933142830039098) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 8191102056431446442020) (lf 5436088337)) (node (lf 1062944631225090188) (lf 8855491090059883266088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1035944469373681748) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1103512763877933126) (lf 2023651) (lf 2023651))) (node (node (lf 118757994446984) (lf 1053959967663112203) (lf 7969930285327948841008) (lf 118757994446984)) (node (lf 105015642841239) (lf 8634112148975479734316) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 9150666053121420951658) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 7453340364479616499720) (lf 3227907) (lf 3227907))) (node (node (lf 1843361) (lf 8043600157037493141532) (lf 1843361) (lf 1843361)) (node (lf 5570650179) (lf 8855491096656953032756) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738332016672) (lf 1130496974890811412) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244331) (lf 7453232280287582666764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 7231862351899992031258) (lf 13221666949)) (node (lf 96768366002340) (lf 7896044225443127574568) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388872717) (lf 9150620990736868098106) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1130512369261789222) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 94564711235595) (lf 7969903257133114802212) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 7896026213243641315372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1008923970986836054) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 131948912345099) (lf 8781623064364780814404) (lf 120409073868947)) (node (lf 171531867422760) (lf 7527109350565335220276) (lf 171531867422760) (lf 171531867422760)) (node (lf 52232909840411) (lf 1103472077786349576) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7969930263337716285448) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 7896161312436369653788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704884293) (lf 8486421108292781178934) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 8781541968785162420236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3359091) (lf 7969903251635556663322) (lf 1155085)) (node (lf 129205167022243) (lf 8043735271623384268840) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 8634058123372137234508) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943847) (lf 1130514568553513002) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295474325) (lf 1116991671687872523) (lf 7453376409769309945894) (lf 14295474325)) (node (lf 12550840499) (lf 918828888695078956) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 8634085152666482901082) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 6272568599774962565128) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 7895963154052764991516) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8043735278220454035508) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 1130517864806744072) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 95119098552453) (lf 8855419025868775440412) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912925767) (lf 8855401025763917086774) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 7674566191972782178324) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7453205264187376533526) (lf 548883)) (node (lf 126455112851618) (lf 8264916056523206393896) (lf 126455112851618) (lf 126455112851618)) (node (lf 565257) (lf 9150639002936354357302) (lf 565257) (lf 565257)) (node (lf 8121098341) (lf 1103492970118201376) (lf 8121098341) (lf 8121098341))) (node (node (lf 385035) (lf 3473791) (lf 8191237162221244547104) (lf 385035)) (node (lf 11068316686594672459788) (lf 1008898682219397160) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965261) (lf 8855401042256591503444) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 1103492972534120516) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 1117004865827602443) (lf 8191264189316566958122) (lf 10134659209)) (node (lf 1499191) (lf 8634058105779951190060) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 8855491120846208843872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986864223) (lf 6494001586253917896712) (lf 7986864223) (lf 7986864223))) (node (node (lf 4228112407) (lf 7527082315773431414812) (lf 4228112407) (lf 4228112407)) (node (lf 12819243169) (lf 1008905279289163828) (lf 12819243169) (lf 12819243169)) (node (lf 15101321435) (lf 909804098395127820) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 6272613637970259607564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7453376400973216923670) (lf 2483134469)) (node (lf 2751766537) (lf 8855247895680004816936) (lf 2751766537) (lf 2751766537)) (node (lf 120410282221763) (lf 8634058113476532584506) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 1103496268921569316) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 774711497837576199) (lf 8191120070829955956772) (lf 1812111379)) (node (lf 4228259887) (lf 7527082324569524437036) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8634112170965712289876) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 1130522267282505802) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 119853479051271) (lf 7453376422963449479230) (lf 32437539397651)) (node (lf 855784546461073558) (lf 9150638997438796218412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 137999716098084) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 7674728314962298044424) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1130512368053829652) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3441003) (lf 7453232287984164061210) (lf 188423)) (node (lf 1400875) (lf 8633913988392851816488) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8043735291414593568844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 1080958476085461003) (lf 8191327236412815376420) (lf 46732801187861)) (node (lf 132503030833321) (lf 8486322023603420708908) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486509076) (lf 1035945568885309526) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983818403986) (lf 1080990361923141643) (lf 7969930297422576746566) (lf 981886983818403986)) (node (lf 33539064422427) (lf 8633913994989921583156) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558297154224209946) (lf 1130496974085505032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8781623031379431981064) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 8855392004271011168284) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 8043735279319965663286) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1130507970141470742) (lf 15504007363) (lf 15504007363)) (node (lf 3227961) (lf 8781559983183671934988) (lf 3227961) (lf 3227961)))) (node (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 8191291202118238208026) (lf 80999653353768227677749252)) (node (lf 128655344107691) (lf 8634031081983163662376) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707800064226900869260) (lf 8486511192379956658252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210993) (lf 1130507971886301232) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 1116992771199516683) (lf 8191264187117543702566) (lf 99516339626117)) (node (lf 12282388643) (lf 8043735273822407524396) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1053962166686482522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 5903651732698609958920) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 8486258964412544385052) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998013082) (lf 8634031088580233429044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 1130534357481406472) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 810742502202319010) (lf 8634085118581622439964) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044291) (lf 8486484158687564480566) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 909811794976522266) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227975) (lf 8191102047635353419796) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 7969732112650693017622) (lf 1335429)) (node (lf 1384489) (lf 8855211866882985787432) (lf 1384489) (lf 1384489)) (node (lf 729097) (lf 8855355991966666555450) (lf 729097) (lf 729097)) (node (lf 8120999977) (lf 1130534359092019232) (lf 8120999977) (lf 8120999977))) (node (node (lf 1140957193) (lf 810733698323546123) (lf 7674755349754201849888) (lf 1140957193)) (node (lf 95119232770189) (lf 9150593959243499175976) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078755344) (lf 8486484175180238897236) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 116554944118795) (lf 8781650071668893925418) (lf 14563860617)) (node (lf 4228309015) (lf 8486511174787770613804) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 1080990361923141732) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652382) (lf 7969741112153366380552) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53328528793629) (lf 8264952078723155656732) (lf 53328528793629) (lf 53328528793629)) (node (lf 12752126112) (lf 9150593965840568942644) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 1130517865075179532) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7674566187574735667212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8781559988681230073878) (lf 9463472261)) (node (lf 401449) (lf 7896026211044618059816) (lf 401449) (lf 401449)) (node (lf 15772246211) (lf 8486511182484352008250) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234498250) (lf 1130525563267301412) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10134659219) (lf 819749693805658123) (lf 7969849213937586257956) (lf 10134659219)) (node (lf 7449468971) (lf 8264952087519248678956) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9150639019429028773972) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130522267685158992) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 7674737355146901635140) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 7896026217641687826484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930389) (lf 138003608412254) (lf 136904298930389) (lf 136904298930389)) (node (lf 3383707) (lf 7453376393276635529224) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 9150422815860589019164) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8633913996089433210934) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 1130517865612050452) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 7453277316283856453644) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2751602697) (lf 3162479) (lf 7453277323980437848090) (lf 2751602697)) (node (lf 58827831861283) (lf 7896125290236420390952) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871749) (lf 8043744298613848326220) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 1130534359494672422) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645083369476) (lf 954862082686615563) (lf 7453277330577507614758) (lf 10182981059645083369476)) (node (lf 1466419) (lf 7896044227642150830124) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 8634112172065223917654) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 6272523563778688778248) (lf 974903) (lf 974903))) (node (node (lf 18143888236557) (lf 1117021358502264839) (lf 8191291228506517274698) (lf 18143888236557)) (node (lf 32439015923739) (lf 8043699249423435006004) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 1103489669972656136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275589) (lf 8486466129995403804700) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 8634031089679745056822) (lf 116561924366530) (lf 116561924366530)) (node (lf 1053968771877191842) (lf 1130517865746268182) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3391803) (lf 7453160227091591118868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112710479093893) (lf 3219847) (lf 7453223284083444187168) (lf 112710479093893)) (node (lf 26941055131685) (lf 8265105207707556298792) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712327) (lf 1053954470105088076) (lf 1712327) (lf 1712327)) (node (lf 132507192107185) (lf 1130517867491098672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832446984211) (lf 1035930175722176523) (lf 7453277332776530870314) (lf 47832446984211)) (node (lf 1482805) (lf 8634031084182186917932) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 8855473103149164445786) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712106200) (lf 7453178234893030866952) (lf 16712106200) (lf 16712106200))) (node (node (lf 720662262378037388) (lf 6641602571436743295004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 8265105214304626065460) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 1130488178260787212) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 5903651734897633214476) (lf 3293467) (lf 3293467))) (node (node (lf 810742502202318980) (lf 1080949679992897564) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 581701) (lf 1008906378800791606) (lf 581701) (lf 581701)) (node (lf 1108016365720617126) (lf 1130522264061280282) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457353) (lf 7453340371076686266388) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 7969903248337021779988) (lf 90117)) (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973270537) (lf 1053942375477182518) (lf 5973270537) (lf 5973270537)) (node (lf 6913040425) (lf 1130494776672829472) (lf 6913040425) (lf 6913040425))) (node (node (lf 112161729912964) (lf 3473789) (lf 7453277327278972731424) (lf 112161729912964)) (node (lf 33538124898317) (lf 9150548923247225389096) (lf 33538124898317) (lf 33538124898317)) (node (lf 1958091) (lf 9150639015030982262860) (lf 1958091) (lf 1958091)) (node (lf 1085498367919390896) (lf 909831586185822270) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546408279781031942) (lf 963882476215304203) (lf 7674728333653995716650) (lf 84023517546408279781031942)) (node (lf 33538661720085) (lf 8486466138791496826924) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1035951066443448416) (lf 135804250415255) (lf 135804250415255)) (node (lf 25502318652) (lf 7453205256490795139080) (lf 25502318652) (lf 25502318652))) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 9150548929844295155764) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338139) (lf 1103475376589717516) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 7305604284502109274124) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106663500726404) (lf 3490135) (lf 7453277321781414592534) (lf 106663500726404)) (node (lf 26940786663433) (lf 7822230227550390878248) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 963872581550260282) (lf 58829979607107) (lf 58829979607107)) (node (lf 991273) (lf 1103486373316771876) (lf 991273) (lf 991273))) (node (node (lf 3288473609) (lf 981870486713761799) (lf 8191291205416773091360) (lf 3288473609)) (node (lf 130303739076749) (lf 8634112146776456478760) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430988) (lf 8486511196778003169364) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007251) (lf 1130517868967493702) (lf 2007251) (lf 2007251))) (node (node (lf 87970997764232) (lf 1008923970718318603) (lf 7969903263730184568880) (lf 87970997764232)) (node (lf 34638307680279) (lf 1053936877919043628) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901719) (lf 8855491124144743727206) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 7527091322972686172188) (lf 1319069) (lf 1319069)) (node (lf 6644342851) (lf 8634112153373526245428) (lf 6644342851) (lf 6644342851)) (node (lf 1585320401457315920) (lf 1130488178797658132) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 7674584201973245181964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7453205266386399789082) (lf 11074117765)) (node (lf 97318121824393) (lf 8855256902879259574312) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 1116994970223149114) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 1130507971215212582) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 981879282806915079) (lf 8191237164420267802660) (lf 12013723795)) (node (lf 62125695672337) (lf 9150395803058917769260) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 8634058128869695373398) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 1130534362313244752) (lf 958549) (lf 958549))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 8191291225207982391364) (lf 102814874558611)) (node (lf 8120606761) (lf 8633895980591412068404) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 1130485978969063432) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7674755336560062316552) (lf 3293449) (lf 3293449))) (node (node (lf 15235080355) (lf 8633995046589074866204) (lf 15235080355) (lf 15235080355)) (node (lf 6778560579) (lf 8043699250522946633782) (lf 6778560579) (lf 6778560579)) (node (lf 1859683) (lf 1103472078725873686) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8191237151226128269324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3375473) (lf 8191237158922709663770) (lf 221195)) (node (lf 90068884532267569981440010) (lf 8855355982071061905448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 8265123241897275113548) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 1130512369530224682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136283283) (lf 1053941275965161483) (lf 7453367402570055188518) (lf 117110136283283)) (node (lf 3691405347) (lf 9150422824656682041388) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834291348) (lf 9150666042126304673878) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130775) (lf 5682272789415183171592) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020867438799962124) (lf 6641584557038233780252) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11584834533905444192282) (lf 8855355988668131672116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029609626) (lf 1103492968507588616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293461) (lf 7010429357724455305228) (lf 3293461) (lf 3293461))) (node (node (lf 99517145063587) (lf 981870487385358364) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366468) (lf 963870382527004726) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449927751) (lf 1130493676758532122) (lf 7449927751) (lf 7449927751)) (node (lf 3211583) (lf 6051252713483388846100) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 8191327227616722354196) (lf 155659)) (node (lf 127005875314855) (lf 7527046293573482151976) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 8855473083357955145782) (lf 5436383241) (lf 5436383241)) (node (lf 991335) (lf 1103489671583268896) (lf 991335) (lf 991335))) (node (node (lf 253969) (lf 3383707) (lf 7453367399271520305184) (lf 253969)) (node (lf 11068316686594672508964) (lf 8634058103580927934504) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1071978771065159878) (lf 963886875201421396) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958563) (lf 1130525565012131902) (lf 958563) (lf 958563))) (node (node (lf 118209782145171) (lf 1035940071326973963) (lf 8781541985277836836906) (lf 118209782145171)) (node (lf 134152566751380) (lf 8265123224305089069100) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571270) (lf 8634112177562782056544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007261) (lf 7453223270889304653832) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 8634058110177997701172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376087583) (lf 1103489670241091596) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 8781343810401557757964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7453367393773962166294) (lf 2483101701)) (node (lf 3288670245) (lf 810740298614734888) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 8265123232001670463546) (lf 13758980291) (lf 13758980291)) (node (lf 58830516477995) (lf 1130512369127571492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 1053928081825431559) (lf 7453250307880231714852) (lf 5436219409)) (node (lf 1062946280693858444) (lf 9150638995239772962856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 1053958868151599188) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 1130534361642156102) (lf 2023635) (lf 2023635))) (node (node (lf 118757994430600) (lf 1080981565829988363) (lf 8191291214212866113584) (lf 118757994430600)) (node (lf 105015642742935) (lf 8855473077860397006892) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 137997837049864) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 7969849198544423469064) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 819740900799725596) (lf 1335331) (lf 1335331)) (node (lf 6644392003) (lf 9150639001836842729524) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401054597152) (lf 1130500273425743892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 7674593209172499939340) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 7453223280784909303834) (lf 13221798021)) (node (lf 92919873962120) (lf 8043618178033072422952) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495239061920104516) (lf 8855491099955487916090) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177901) (lf 909818392046288934) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 1035922479140667399) (lf 8191264186018032074788) (lf 7748434236364146507923)) (node (lf 11216124826914795094032) (lf 8043600165833586163756) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623812) (lf 8634085150467459645526) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007221) (lf 1130534362850115672) (lf 2007221) (lf 2007221))) (node (node (lf 102265051635858) (lf 136347495727111) (lf 8781650085962545086532) (lf 102265051635858)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1130493675550572552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 8191291192222633558024) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 954848889621086236) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 8633995060882726027318) (lf 6778626117) (lf 6778626117)) (node (lf 6913024067) (lf 1130496975025029142) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 7674755338759085572108) (lf 3522869) (lf 3522869)))) (node (node (node (lf 42333143965709) (lf 3391859) (lf 8191264180520473935898) (lf 42333143965709)) (node (lf 102266125508770) (lf 8265096200508301541416) (lf 102266125508770) (lf 102266125508770)) (node (lf 130305886822541) (lf 8855419052257054507084) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 1130517867088445482) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12147925125) (lf 981884780365135883) (lf 8781541983078813581350) (lf 12147925125)) (node (lf 12148170915) (lf 8486421102795223040044) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 8855446081551400173658) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 7305586267904576503816) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 8043537106642709839900) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 8265096207105371308084) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 1103500665089097736) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7674512144379207122956) (lf 3277079) (lf 3277079))) (node (node (lf 99517145063557) (lf 9150566931048665137180) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 9150548930943806783542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 127008828350631) (lf 1130507970409906202) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 7453223277486374420500) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 8191075027137100775446) (lf 548899)) (node (lf 1035927981128999074) (lf 774711501595705384) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 729169) (lf 9150666024534118629430) (lf 729169) (lf 729169)) (node (lf 925797) (lf 1130514567882424352) (lf 925797) (lf 925797))) (node (node (lf 253959) (lf 3506559) (lf 7453376406470775062560) (lf 253959)) (node (lf 97318390292645) (lf 8486511172588747358248) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9150548947436481200212) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 1103496271069052996) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 963886874261880843) (lf 8781559999676346351658) (lf 14563860629)) (node (lf 3691405351) (lf 8855419034664868462636) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061472918) (lf 9150639026026098540640) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986864191) (lf 7305658325498614562824) (lf 7986864191) (lf 7986864191))) (node (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 12752126112) (lf 8486511179185817124916) (lf 12752126112) (lf 12752126112)) (node (lf 15101321431) (lf 1130514566540247052) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 7231844329804901122060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 335909) (lf 9150395800859894513704) (lf 335909) (lf 335909)) (node (lf 129206375243971) (lf 8855419042361449857082) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 1130517866685792292) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 774711497837576203) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8855473099850629562452) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 1035947767908483083) (lf 7674755366246876266558) (lf 50029725442067)) (node (lf 1107989974220161190) (lf 9150666019036560490540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 138000118751274) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 3422904355) (lf 8264979100320919928860) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 1103492969312894996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 7674611223571009454092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457387) (lf 7231889373497756303386) (lf 319495)) (node (lf 32438747504683) (lf 8855274917277769089064) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 8486457149184428113996) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929895) (lf 1103503965637296166) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801122309) (lf 1116987273641295883) (lf 8781623046772594769956) (lf 46732801122309)) (node (lf 16174686381) (lf 8633895976193365557292) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 1053959967663226966) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 5534653800828964536328) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250946194) (lf 1117019159478976523) (lf 8191327255104513048646) (lf 119859250946194)) (node (lf 34638576115755) (lf 9150422829054728552500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558295504352788506) (lf 1103478674856214536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 8781650052977196253192) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021381) (lf 8265096208204882935862) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 1130512368188047382) (lf 15504007331) (lf 15504007331)) (node (lf 3277113) (lf 7969930265536739541004) (lf 3277113) (lf 3277113)))) (node (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8191327230915257237530) (lf 81000833945388945089052676)) (node (lf 1053944578930204834) (lf 8855392010868080934952) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132620) (lf 8634085144969901506636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 1130512369932877872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 954865381221548043) (lf 8781559997477323096102) (lf 117110136348821)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1080983764853358682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991321) (lf 6272586614173472079880) (lf 991321) (lf 991321))) (node (node (lf 88521223348365) (lf 8633832917002489233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126002723126591642) (lf 8855392017465150701620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 1130484879725854732) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7231799293808627335180) (lf 3195163) (lf 3195163))) (node (node (lf 774711505958748292) (lf 9150593952646429409308) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503909063) (lf 8634058111277509328950) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 1103492969715548186) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 7453250299084138692628) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 7305658333195195957270) (lf 1597573)) (node (lf 26940786663461) (lf 9150359772062875484200) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473105837752328) (lf 9150503897146556252218) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 827433) (lf 1103473179177041956) (lf 827433) (lf 827433))) (node (node (lf 2214731789) (lf 837755296490422283) (lf 7969903254934091546656) (lf 2214731789)) (node (lf 130303739125901) (lf 1035920280117870632) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 8634058127770183745620) (lf 15101206733) (lf 15101206733)) (node (lf 13651122103079349665842) (lf 1130534361507938372) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805747849) (lf 1035944469373550603) (lf 7453367408067613327408) (lf 10805747849)) (node (lf 3691307031) (lf 8634085127377715462188) (lf 3691307031) (lf 3691307031)) (node (lf 5973401685) (lf 1117019159478976612) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652350) (lf 8191102041038283653128) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 53328528777233) (lf 810733701544968220) (lf 53328528777233) (lf 53328528777233)) (node (lf 1441952) (lf 1035926877187637300) (lf 1441952) (lf 1441952)) (node (lf 53332690018385) (lf 1130522263121756172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 8191075021639542636556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 7969930271034297679894) (lf 10000343173)) (node (lf 3288670217) (lf 8264961092519480180776) (lf 3288670217) (lf 3288670217)) (node (lf 15772377291) (lf 9150593969139103825978) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234498218) (lf 1130534359360454692) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10403094675) (lf 837764092583575563) (lf 7305793448880598712356) (lf 10403094675)) (node (lf 4228243495) (lf 810742497637990444) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 9150666041026793046100) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 999913474338046032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 123152013983755) (lf 7969885260326791331908) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 8043600170231632674868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 138004682154094) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 7674737322161552801800) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 7896125283639350624284) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8855274924974350483510) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 1103500665894404116) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 7969786150348663422988) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3244399) (lf 7453340374375221149722) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8043699242826365239336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 8265105227498765598796) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960551) (lf 1130500274902138922) (lf 7449960551) (lf 7449960551))) (node (node (lf 10537312403) (lf 963869282075574283) (lf 8191147093527231856678) (lf 10537312403)) (node (lf 3691421747) (lf 8043618180232095678508) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 8855473100950141190230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477275) (lf 1117021358502264843) (lf 8191327260602071187536) (lf 33537319477275)) (node (lf 11584834534455804051498) (lf 8265060178308352278580) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245001371) (lf 1130511267736879112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 8634040082585348653084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 8855392018564662329398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806341) (lf 1103500666028621846) (lf 6778806341) (lf 6778806341)) (node (lf 3440955) (lf 6051225691885624573972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112711552835717) (lf 3375485) (lf 7231871362397781671968) (lf 112711552835717)) (node (lf 33538393350187) (lf 963862685945610280) (lf 33538393350187) (lf 33538393350187)) (node (lf 1827025) (lf 1080976068271964236) (lf 1827025) (lf 1827025)) (node (lf 132507191877809) (lf 1103500667773452336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632915856606773254) (lf 1053944574500093959) (lf 7969786166841337839658) (lf 10256632915856606773254)) (node (lf 3557187605) (lf 9150539918246993887276) (lf 3557187605) (lf 3557187605)) (node (lf 135804653084887) (lf 9150621008329054142554) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056427) (lf 7674539163777948139528) (lf 2056427) (lf 2056427))) (node (node (lf 990879889489084564) (lf 6715389547731715719196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074925) (lf 963869283015376948) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1130491476795719692) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389))) (node (node (lf 56628540153895) (lf 1116978477548732444) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352519) (lf 8634085132875273601078) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 1130525562596212762) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 7453367392674450538516) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 8191264177221939052564) (lf 155653)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581641) (lf 1080963973644058678) (lf 581641) (lf 581641)) (node (lf 8121098343) (lf 1130496975696117792) (lf 8121098343) (lf 8121098343))) (node (node (lf 112161730035853) (lf 3506557) (lf 7453340377673756033056) (lf 112161730035853)) (node (lf 26941055082509) (lf 8265123222106065813544) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 9150666036628746534988) (lf 1827015) (lf 1827015)) (node (lf 132507124760752) (lf 1103492972131467326) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12282159251) (lf 981896874993221643) (lf 7969876238833885413418) (lf 12282159251)) (node (lf 93091568025196665124454420) (lf 8634040091381441675308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1053965465221365856) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 7674566185375712411656) (lf 2056429) (lf 2056429))) (node (node (lf 2214846487) (lf 8264916049926136627228) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 8265123228703135580212) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 1130496974353940492) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 7453178237092054122508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7453340372176197894166) (lf 1089541)) (node (lf 2751782921) (lf 7896017203845363302440) (lf 2751782921) (lf 2751782921)) (node (lf 12175256454401242972170) (lf 8634040099078023069754) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1925227) (lf 1130507971080994852) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 981870486713761803) (lf 7231871364596804927524) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8855473075661373751336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1103500669249847366) (lf 2007219) (lf 2007219))) (node (node (lf 118757994446996) (lf 117654455762955) (lf 8191264192615101841456) (lf 118757994446996)) (node (lf 34638307581975) (lf 1080958476085919788) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 9150639029324633423974) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 7674611221371986198536) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 7822239228152575868956) (lf 15100813469) (lf 15100813469)) (node (lf 5033746499) (lf 8855473082258443518004) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1130491477332590612) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7969732107153134878732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 7674566195271317061658) (lf 13221601413)) (node (lf 97318121808009) (lf 9150404808059149271080) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 8634112156672061128762) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 1103489671985922086) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 8191246171619522560036) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 7527091331768779194412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 8855419057754612645974) (lf 1744981) (lf 1744981)) (node (lf 958517) (lf 1103503968992739416) (lf 958517) (lf 958517))) (node (node (lf 120407060603027) (lf 126450683117579) (lf 8781587035567761784900) (lf 120407060603027)) (node (lf 171527438237736) (lf 8855256909476329340980) (lf 171527438237736) (lf 171527438237736)) (node (lf 52232909905995) (lf 1130488177992351752) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 8191264170624869285896) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 8855355975473992138780) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 8265060179407863906358) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 1130493676490096662) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 7453376395475658784780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 352267) (lf 3457393) (lf 7453376403172240179226) (lf 352267)) (node (lf 102815948431523) (lf 9150503887250951602216) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 981896875664425036) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194347) (lf 909820591069544490) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 1080962874132037643) (lf 7674728331454972461094) (lf 10537312389)) (node (lf 3959840787) (lf 8043699245025388494892) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1008926170010091610) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 5903633718300100444168) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478020865789331144716) (lf 6715371533333206204444) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276715) (lf 9150503893848021368884) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 1130514566271811592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499043) (lf 8486484144393913319452) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 8486466144289054965814) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1130494776270176282) (lf 7449927719) (lf 7449927719)) (node (lf 3244351) (lf 7231844334202947633172) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3539277) (lf 7453178242589612261398) (lf 548875)) (node (lf 127005875298467) (lf 7895981175048344272936) (lf 127005875298467) (lf 127005875298467)) (node (lf 729157) (lf 9150620988537844842550) (lf 729157) (lf 729157)) (node (lf 8121016361) (lf 1130512368859136032) (lf 8121016361) (lf 8121016361))) (node (node (lf 385041) (lf 3408255) (lf 7674728328156437577760) (lf 385041)) (node (lf 11068316686594672508940) (lf 8855419032465845207080) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712209) (lf 8486466160781729382484) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1130534361105285182) (lf 958547) (lf 958547))) (node (node (lf 117659959222418) (lf 1053954470104891403) (lf 7674755355251759988778) (lf 117659959222418)) (node (lf 1098977826827436180) (lf 981879283478380588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 8855473106447699329120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941725) (lf 7674584199774221926408) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 8855419039062914973748) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520478) (lf 1103490769752735756) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3277089) (lf 6051252709085342334988) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7674728322658879438870) (lf 4630585349)) (node (lf 26940786647049) (lf 8486313014205142695976) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698520779) (lf 981886980059775034) (lf 14698520779) (lf 14698520779)) (node (lf 1630363545429098570) (lf 909817292534661156) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 1053928081825431563) (lf 7674611236765148987428) (lf 1204243)) (node (lf 3288719403) (lf 9150666016837537234984) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1080980466318475348) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 936859781019861066) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1117010363385823243) (lf 7453367415764194721854) (lf 1269787)) (node (lf 135802505322663) (lf 9150620983040286703660) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 137998105485324) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1130507970007253012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 7231889365801174908940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 7674584209669826576410) (lf 7231862348606289805445)) (node (lf 96768366002312) (lf 8264979106917989695528) (lf 96768366002312) (lf 96768366002312)) (node (lf 12248998395249496195084) (lf 9150639005135377612858) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906480301) (lf 1103492970520854566) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 7969930278730879074340) (lf 1220629)) (node (lf 11216124826914660876304) (lf 8264961094718503436332) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486623764) (lf 8855446079352376918102) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1071978764957499486) (lf 2023543) (lf 2023543))) (node (node (lf 119857237680274) (lf 136347495727115) (lf 7969903275824812474438) (lf 119857237680274)) (node (lf 34638710399019) (lf 8264979113515059462196) (lf 34638710399019) (lf 34638710399019)) (node (lf 1558297154224275530) (lf 1130494775062216712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 8781587002582412951560) (lf 3293453) (lf 3293453))) (node (node (lf 55528357404707) (lf 8486457122796149047324) (lf 55528357404707) (lf 55528357404707)) (node (lf 6778691653) (lf 9150503894947532996662) (lf 6778691653) (lf 6778691653)) (node (lf 7181459491) (lf 1130500273559961622) (lf 7181459491) (lf 7181459491)) (node (lf 3178809) (lf 7969903243938975268876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 42333143932933) (lf 3424627) (lf 8781559990880253329434) (lf 42333143932933)) (node (lf 1053944578930204834) (lf 954855486690852904) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132676) (lf 9150566957436944203852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1130525563669954602) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 100062269456395) (lf 7674755353052736733222) (lf 14295408773)) (node (lf 12148170899) (lf 8633995055385167888428) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028512710705334) (lf 7453160220494521352200) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86322065875085) (lf 8264898035527627112476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078634) (lf 954862083760619572) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 1130525561388253192) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7969660049559096819724) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499013) (lf 1008892085149630492) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036163) (lf 8265123229802647207990) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 1130511268944838682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7231862349700968775702) (lf 77978150488493595035746308)) (node (lf 126456052383911) (lf 8486276985408123666472) (lf 126456052383911) (lf 126456052383911)) (node (lf 5973352457) (lf 8043699252721969889338) (lf 5973352457) (lf 5973352457)) (node (lf 7584129065) (lf 1130517866417356832) (lf 7584129065) (lf 7584129065))) (node (node (lf 385055) (lf 3539327) (lf 7674737335355692335136) (lf 385055)) (node (lf 97318390292621) (lf 8634085125178692206632) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096337) (lf 8265123246295321624660) (lf 7584096337) (lf 7584096337)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091))) (node (node (lf 10805764233) (lf 981901273039798283) (lf 7969930282029413957674) (lf 10805764233)) (node (lf 3691405335) (lf 9150566939844758159404) (lf 3691405335) (lf 3691405335)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986733119) (lf 7453232278088559411208) (lf 7986733119) (lf 7986733119))) (node (node (lf 6375858207) (lf 7896017197248293535772) (lf 6375858207) (lf 6375858207)) (node (lf 1556656) (lf 8634085131775761973300) (lf 1556656) (lf 1556656)) (node (lf 14967070935) (lf 936825696159399948) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 7305631306099873546252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 7674755344256643710998) (lf 2483200005)) (node (lf 2751766537) (lf 6863008542915004121128) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 9150566947541339553850) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 1103500666968145956) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3422773267) (lf 1053934678895296519) (lf 7969786163542802956324) (lf 3422773267)) (node (lf 3154468903) (lf 7896017206044386557996) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1053962166686400519) (lf 7969903271426765963326) (lf 50031738724379)) (node (lf 1107989974220161174) (lf 6863008549512073887796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 138001460928574) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 8191237149027105013768) (lf 3416479) (lf 3416479))) (node (node (lf 6644129827) (lf 837755299309240348) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 837769592960401462) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1130514567077117972) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 7969759128750899150860) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3506539) (lf 7453250302382673575962) (lf 581639)) (node (lf 58827831877675) (lf 9150422822457658785832) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8634031101774372962380) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211051) (lf 1130525563401519142) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182836931262867980292) (lf 837768490630152203) (lf 7305676356389798494246) (lf 10182836931262867980292)) (node (lf 16174686377) (lf 8855256905078282829868) (lf 16174686377) (lf 16174686377)) (node (lf 121510599237829) (lf 1080981565830103126) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 5682227753418909384712) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 1080992560946429959) (lf 8781623065464292442182) (lf 1286173)) (node (lf 34638576115739) (lf 7822338320538517733428) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765570287405265141786) (lf 1130500272620437512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 55528894308389) (lf 8043744272225569259548) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 954863183272247350) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 1103492969447112726) (lf 15772442819) (lf 15772442819)) (node (lf 3309881) (lf 8191291194421656813580) (lf 3309881) (lf 3309881)))) (node (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 6272631663363885400096) (lf 81000834017446539126980612)) (node (lf 128655344099490) (lf 9150539916047970631720) (lf 128655344099490) (lf 128655344099490)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7583965233) (lf 1130514568956166192) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 981886979388424203) (lf 7969930279830390702118) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 954857685714108460) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1117012562409193562) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712122612) (lf 7231817306008113594376) (lf 16712122612) (lf 16712122612))) (node (node (lf 121506840682637) (lf 8855193845887406506012) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124085) (lf 9150539922645040398388) (lf 4094124085) (lf 4094124085)) (node (lf 15101304989) (lf 1130485979237498892) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7453160222693544607756) (lf 3244315) (lf 3244315))) (node (node (lf 810740302977712260) (lf 1035913683048103964) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126458200121538) (lf 8855419040162426601526) (lf 126458200121538) (lf 126458200121538)) (node (lf 1071983720075411622) (lf 1130514567479771162) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293511) (lf 8191120062033862934548) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 7453232285785140805654) (lf 1335443)) (node (lf 2751782949) (lf 6715425583125804515368) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 991345) (lf 1130494776941264932) (lf 991345) (lf 991345))) (node (node (lf 3288473613) (lf 918820090991050763) (lf 8191264183819008819232) (lf 3288473613)) (node (lf 97318390243469) (lf 1053934678895788072) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 8855419056655101018196) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669))) (node (node (lf 14563942549) (lf 1053958868151468043) (lf 7969876242132420296752) (lf 14563942549)) (node (lf 7986405415) (lf 8855446056262632734764) (lf 7986405415) (lf 7986405415)) (node (lf 66526426882133) (lf 1080992560946430052) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640521278) (lf 8781397851398063046664) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1297054836638056464) (lf 8486313007608072929308) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1597507) (lf 1053941275965554740) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1130525561656688652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 6272631652368769122316) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 8191291199919214952470) (lf 11074084997)) (node (lf 335881) (lf 819747497869492264) (lf 335881) (lf 335881)) (node (lf 129207314768067) (lf 1035930175722520634) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234301610) (lf 1130496976098770982) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 918828887084204043) (lf 7453367401470543560740) (lf 12013707411)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8265123247394833252438) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 1130525566220091472) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 1035951066443415563) (lf 7674755369545411149892) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 8264961099116549947444) (lf 3691421737) (lf 3691421737)) (node (lf 16711885013) (lf 1103458883646619656) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150422830154240180278) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714698912) (lf 1130534358286712852) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11342520453) (lf 3285391) (lf 7453367395972985421850) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 8265060171711282511912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 963882477154910284) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 1130507971483648042) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147925139) (lf 981883680853491723) (lf 7453340380972290916390) (lf 12147925139)) (node (lf 3959857203) (lf 837764095402262572) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 9150621006130030886998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1117024657037197319) (lf 8781623070961850581072) (lf 15944730714125)) (node (lf 11584834534455804051482) (lf 918833286741590068) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120410684874907) (lf 1103490769484300296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 8855401011470265925660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163408068740) (lf 9150539923744552026166) (lf 112163408068740) (lf 112163408068740)) (node (lf 6778560549) (lf 1130525562327777302) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 7231817312605183361044) (lf 3473723) (lf 3473723)))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 7305658338692754096160) (lf 112711552966797)) (node (lf 26941055131661) (lf 8486466136592473571368) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958097) (lf 1117004865827799116) (lf 1958097) (lf 1958097)) (node (lf 132507057660081) (lf 1130525564072607792) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777031044682629126) (lf 1053944574500093963) (lf 7453340383171314171946) (lf 10256777031044682629126)) (node (lf 4094074917) (lf 8043744281021662281772) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 8855491117547673960538) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 6125039683181291503624) (lf 2056411) (lf 2056411))) (node (node (lf 990879889489084556) (lf 6862963500321660567580) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094074909) (lf 8486466143189543338036) (lf 4094074909) (lf 4094074909)) (node (lf 8265136760400524181660) (lf 1103472078054785036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 88858040197222780681601030) (lf 8634112140179386712092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663623) (lf 8855446061760190873654) (lf 663623) (lf 663623)) (node (lf 7584145509) (lf 1130534358689366042) (lf 7584145509) (lf 7584145509)) (node (lf 3244363) (lf 7969876226739257507860) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 7969930269934786052116) (lf 286725)) (node (lf 100616656707747) (lf 6641602578033813061672) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352517) (lf 1116992771199893558) (lf 5973352517) (lf 5973352517)) (node (lf 925799) (lf 1130500274231050272) (lf 925799) (lf 925799))) (node (node (lf 918828892453707908) (lf 3539325) (lf 8191210140623480274976) (lf 918828892453707908)) (node (lf 33538124849165) (lf 981877084455125032) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958087) (lf 8043744303011894837332) (lf 1958087) (lf 1958087)) (node (lf 132506990543024) (lf 1130514569895690302) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14429642899) (lf 1008918473160097803) (lf 7453376411968333201450) (lf 14429642899)) (node (lf 99517816152213) (lf 8855401020266358947884) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1080987063388242016) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 4228128799) (lf 774704904525938716) (lf 4228128799) (lf 4228128799)) (node (lf 4228341807) (lf 981883681524891700) (lf 4228341807) (lf 4228341807)) (node (lf 6510338079) (lf 1130500272888872972) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 7674539165976971395084) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8191210135125922136086) (lf 872488965)) (node (lf 335911) (lf 8043591156435308150824) (lf 335911) (lf 335911)) (node (lf 12175328511995280900106) (lf 8855401027962940342330) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 61030076801099) (lf 1103489671851704356) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 7453232293481722200100) (lf 3288604689)) (node (lf 1062946280693907596) (lf 9150620980841263448104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130525565549002822) (lf 2056439) (lf 2056439))) (node (node (lf 118757323341960) (lf 1035945568885194763) (lf 8781560002974881234992) (lf 118757323341960)) (node (lf 105015642841255) (lf 1116987273641754668) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 9150666050922397696102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 7453277314084833198088) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 7896026204447548293148) (lf 15100813469) (lf 15100813469)) (node (lf 6644359235) (lf 9150620987438333214772) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457250336) (lf 1103475377126588436) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 8191093036038052151308) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 6272631660065350516762) (lf 11074183301)) (node (lf 792726454291169416) (lf 7527109343968265453608) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 8855473085556978401338) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 1103490771497566246) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 7674755351953225105444) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 7822239236948668891180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 9150566962934502342742) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 128649974808587) (lf 8191327254005001420868) (lf 120409073885339)) (node (lf 171531867439144) (lf 9150404814656219037748) (lf 171531867439144) (lf 171531867439144)) (node (lf 52232909905947) (lf 1130491476527284232) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 8781559980984648679432) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 918834386253217846) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 1103473178237517846) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7674737324360576057356) (lf 3473717) (lf 3473717)))) (node (node (node (lf 614411) (lf 3482023) (lf 7674755346455666966554) (lf 614411)) (node (lf 129205167038635) (lf 7896161319033439420456) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 8486484170782192386124) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1103492970789290026) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147990677) (lf 1116991671687872519) (lf 7969876236634862157862) (lf 12147990677)) (node (lf 12282405043) (lf 8265060173910305767468) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 8486511200076538052698) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 6124994647185017716744) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799912972) (lf 7822176177757792567324) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911276699) (lf 7896161325630509187124) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1103496267042521096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 7305577262904345001996) (lf 3211543) (lf 3211543))) (node (node (lf 99517413531813) (lf 8634058096983858167836) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912794691) (lf 8634040096878999814198) (lf 6912794691) (lf 6912794691)) (node (lf 6912794663) (lf 1130496975293464602) (lf 6912794663) (lf 6912794663)) (node (lf 3277119) (lf 7453205263087864905748) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 7231844335302459260950) (lf 286739)) (node (lf 100066833784994) (lf 8043555127638289121320) (lf 100066833784994) (lf 100066833784994)) (node (lf 5973254153) (lf 8855491097756464660534) (lf 5973254153) (lf 5973254153)) (node (lf 843817) (lf 909815093511405600) (lf 843817) (lf 843817))) (node (node (lf 253963) (lf 3441023) (lf 7969876233336327274528) (lf 253963)) (node (lf 11068316684945203691532) (lf 9150566937645734903848) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223437) (lf 8634040113371674230868) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 1103490773510832196) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 1080976068271767563) (lf 7969903260431649685546) (lf 10805764245)) (node (lf 134152566636692) (lf 8486484153190006341676) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571222) (lf 9150621011627589025888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 137455329968348) (lf 6272640657369000624136) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6375596059) (lf 6862999529118679597084) (lf 6375596059) (lf 6375596059)) (node (lf 12819316918) (lf 9150566944242804670516) (lf 12819316918) (lf 12819316918)) (node (lf 123710025195735) (lf 1130512367516958732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293473) (lf 6125039685380314759180) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 8191237156723686408214) (lf 1409392645)) (node (lf 3288670245) (lf 8633886966795087544360) (lf 3288670245) (lf 3288670245)) (node (lf 15772262603) (lf 8486484160886587736122) (lf 15772262603) (lf 15772262603)) (node (lf 1630363545429098538) (lf 1130514568150859812) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 7969759141945038684196) (lf 1543675923)) (node (lf 3288719399) (lf 6862999537914772619308) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1117009263874310228) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1130517869235929162) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 1008926169741606923) (lf 7969876249829001691198) (lf 32437673631771)) (node (lf 135802505322647) (lf 8855491092258906521644) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 137999045009434) (lf 136903762043093) (lf 136903762043093)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 7896044233139708969014) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1103489670777962516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3391851) (lf 7969732114849716273178) (lf 73735)) (node (lf 96768365985928) (lf 837761896379007016) (lf 96768365985928) (lf 96768365985928)) (node (lf 1495239061920104460) (lf 9150666026733141884986) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080994218401956012) (lf 1130514568285077542) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801122323) (lf 1053936877918584843) (lf 8191291207615796346916) (lf 46732801122323)) (node (lf 11879686313) (lf 819749696892747820) (lf 11879686313) (lf 11879686313)) (node (lf 12544308434414017740820) (lf 9150593984532266614870) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 1130534363252768862) (lf 991351) (lf 991351))) (node (node (lf 119859250954395) (lf 1053968763756265483) (lf 8781560015069509140550) (lf 119859250954395)) (node (lf 34638710399003) (lf 837768493448773684) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558297154224275482) (lf 1103475376321282056) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 8634031075386093895708) (lf 55528894275619) (lf 55528894275619)) (node (lf 5704818693) (lf 7896161326730020814902) (lf 5704818693) (lf 5704818693)) (node (lf 15772475619) (lf 1103486372377247766) (lf 15772475619) (lf 15772475619)) (node (lf 3211577) (lf 8191264172823892541452) (lf 3211577) (lf 3211577)))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 7969930273233320935450) (lf 42334217805837)) (node (lf 128654404575394) (lf 8486457129393218813992) (lf 128654404575394) (lf 128654404575394)) (node (lf 8117504253868195217548) (lf 1008918473428697164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211025) (lf 1130534359763107882) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295670933) (lf 1080963973643681803) (lf 7969903258232626429990) (lf 14295670933)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1035947767908565082) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 7674521149379438624776) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 756690506016423964) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 8486457135990288580660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 1103512759717183496) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 6641602578041397330052) (lf 8486511165991677591580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777987) (lf 981884781036519478) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1130512368456482842) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 7453223278585886048278) (lf 1204357)) (node (lf 126456052375714) (lf 8633850937998068514856) (lf 126456052375714) (lf 126456052375714)) (node (lf 663561) (lf 918836585276473402) (lf 663561) (lf 663561)) (node (lf 991333) (lf 1130525562998865952) (lf 991333) (lf 991333))) (node (node (lf 9961448981879765155846) (lf 774704900767711243) (lf 7969885240535582031904) (lf 9961448981879765155846)) (node (lf 130304007577771) (lf 8855446054063609479208) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223377) (lf 981901273710936148) (lf 6510223377) (lf 6510223377)) (node (lf 811059) (lf 1130522266879852612) (lf 811059) (lf 811059))) (node (node (lf 14563942551) (lf 1008922871206674443) (lf 8191291210914331230250) (lf 14563942551)) (node (lf 4228309031) (lf 1008900881242652716) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 1053968763756265572) (lf 1777753) (lf 1777753)) (node (lf 7449862207) (lf 7674593206973476683784) (lf 7449862207) (lf 7449862207))) (node (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 1556640) (lf 8855446060660679245876) (lf 1556640) (lf 1556640)) (node (lf 123160269373654) (lf 1103496267310956556) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309861) (lf 7453205258689818394636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7969903249436533407766) (lf 4630814725)) (node (lf 3288670217) (lf 7822239234749645635624) (lf 3288670217) (lf 3288670217)) (node (lf 14698504387) (lf 1008908577824047162) (lf 14698504387) (lf 14698504387)) (node (lf 131407411765419) (lf 1103503965503078436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570256915) (lf 1116985074618007563) (lf 7453340379872779288612) (lf 5570256915)) (node (lf 4228243499) (lf 8043591158634331406380) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8855491114249139077204) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1103500669920936016) (lf 1859763) (lf 1859763))) (node (node (lf 32437673615379) (lf 1053962166686400523) (lf 8191291221909447508030) (lf 32437673615379)) (node (lf 1107986125593821334) (lf 7822239241346715402292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 138001997799494) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 8633913981795782049820) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8486340043499488362550) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1103496267847827476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 8191120057635816423436) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3539307) (lf 8191120065332397817882) (lf 1122313)) (node (lf 58827831894059) (lf 7822338313941447966760) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 1103512761730449446) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981046450943836164) (lf 918833285130780683) (lf 7453250308979743342630) (lf 10182981046450943836164)) (node (lf 131953275011240) (lf 9150404810258172526636) (lf 131953275011240) (lf 131953275011240)) (node (lf 119311307415701) (lf 1117010363385938006) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 6124949611188743929864) (lf 974935) (lf 974935))) (node (node (lf 18143888236565) (lf 1080992560946429963) (lf 7969930299621600002122) (lf 18143888236565)) (node (lf 34638576050203) (lf 7896125296833490157620) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1130507969201946632) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 963856088875843612) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 8486457137089800208438) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 8191327223218675843084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 7231862355198526914592) (lf 95118293049477)) (node (lf 1417261) (lf 8043744278822639026216) (lf 1417261) (lf 1417261)) (node (lf 1712331) (lf 1035940071327170636) (lf 1712331) (lf 1712331)) (node (lf 1657386792661942320) (lf 1103496269726875696) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 102261292744715) (lf 8191291208715307974694) (lf 1237015)) (node (lf 12550824083) (lf 8486457131592242069548) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8634112174264247173210) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708437720) (lf 7305604282303086018568) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506572181645) (lf 9150341751067296202780) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124077) (lf 8043744285419708792884) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 693631316280950796) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7674521151578461880332) (lf 3277083) (lf 3277083))) (node (node (lf 810742502000967812) (lf 1053928081826021404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436399685) (lf 9150566945342316298294) (lf 5436399685) (lf 5436399685)) (node (lf 1108012517094375590) (lf 1130517866014703642) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342663) (lf 7453277320681902964756) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 8191102048734865047574) (lf 1597587)) (node (lf 22542605918217) (lf 6862999535715749363752) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 8043744288718243676218) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121098281) (lf 1130496975964553252) (lf 8121098281) (lf 8121098281))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 8781559994178788212768) (lf 5435957261)) (node (lf 130304007577765) (lf 1080956277062664232) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079633) (lf 9150566961834990714964) (lf 16175079633) (lf 16175079633)) (node (lf 2056437) (lf 936857581996605510) (lf 2056437) (lf 2056437))) (node (node (lf 14563844233) (lf 1117009263874179083) (lf 7453376415266868084784) (lf 14563844233)) (node (lf 7986405399) (lf 9150593961442522431532) (lf 7986405399) (lf 7986405399)) (node (lf 6510288983) (lf 1117021358502264932) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 7231889363602151653384) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10625756950164884652048) (lf 8633886960198017777692) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 1080962874132430900) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7231862344203410636812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 6051252716781923729434) (lf 13221568645)) (node (lf 97318121824421) (lf 8486322021404397453352) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173263995074) (lf 1053944574500438074) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9224435015574619766954) (lf 1130500274633703462) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161191059) (lf 954857684640038923) (lf 7674728330355460833316) (lf 14161191059)) (node (lf 7449600047) (lf 8633886968994110799916) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 981902373222563926) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 1071971068376105040) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897477251082) (lf 1053965465221333003) (lf 7969903274725300846660) (lf 85232590957989897477251082)) (node (lf 8120623157) (lf 819754094939258932) (lf 8120623157) (lf 8120623157)) (node (lf 16711950553) (lf 1130480481410842632) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 8191246156226359771144) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 918820092602056732) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7822338321638029361206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 1130488178931875862) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260721) (lf 7674728317161321299980) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11275411588) (lf 3309935) (lf 7674728324857902694426) (lf 11275411588)) (node (lf 90068884532267570048622602) (lf 918826689671823400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301381) (lf 8486466156383682871372) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 1103489672254357546) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408787) (lf 98962757812235) (lf 8191210143922015158310) (lf 14295408787)) (node (lf 3557187603) (lf 8486340038001930223660) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 8855491115348650704982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 1117024657037197323) (lf 8781650092559614853200) (lf 18143888187405)) (node (lf 11584834534455803985946) (lf 8486421107193269551156) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224371956933029675210) (lf 1130512367248523272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414891845003001860) (lf 9150548916650155622428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 116561454579844) (lf 8043744286519220420662) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134604253569890156580) (lf 1130534358420930582) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 7453178241490100633620) (lf 3506491) (lf 3506491)))) (node (node (node (lf 94568470126724) (lf 3416479) (lf 7453232291282698944544) (lf 94568470126724)) (node (lf 33538124898341) (lf 8634040089182418419752) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663175) (lf 8634112166567665778764) (lf 1663175) (lf 1663175)) (node (lf 132507124990160) (lf 1130534360165761072) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10256777044238822162438) (lf 1080966172666970123) (lf 7305793452179133595690) (lf 10256777044238822162438)) (node (lf 4094074901) (lf 8265105209906579554348) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 9150639022727563657306) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 7231844327605877866504) (lf 2056379) (lf 2056379))) (node (node (lf 990878240020267148) (lf 7527046286976412385308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 8634040095779488186420) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 9150593966940080570422) (lf 5436399625) (lf 5436399625)) (node (lf 8121016421) (lf 1103472079396962336) (lf 8121016421) (lf 8121016421)) (node (lf 3293515) (lf 7453376399873705295892) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p42362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c0d882b503fa1e643ce87230e561ee43a9923d1cfe1ce4162523d81260e4470c847b012e02a4761521b80ca076404986ff071e0c441958e5900a606c415a81fd0f3a1cac3a980970e720e4470c80a91d8648e46fe84770a923ad239cce7f0736028c08a8d7084db02b4059921a83b31ce47678ddf03f2024c8c986ff0df61acc353838f06220cdc103826d1cde48f46fe80b32486076492084811d6907663b387270e4a1d9439187450166019402881d9004a00540d78e3b008e010c1208dbd1b3e35c404c815d00e1490e02880fa83b301443b287670e461c9c3e68725248607dc1a281d91c76073c00a524385f20d120ecc1f7068a076471d5241874a48fe2428eaaa47b014437f86fd0d661a7c0a98017015a02ec6de830b03ee03ec71d876506021c8c3e683448e73377c02880930dfe1bf4359869f0b121ce42a48dfd02a648dc00b801d015a02ec7378dbd071e0c44081830b0eca07dc3918e3b0f2206bc906c301006a076a56cc7330f411ce62c185890afe464c69d87070dfe1bf437d86b10d4e3ad423f92370a2a39bc57f8ad9160a171c316884d0e7221ec9068dfd029e11dc0d385bca41b0d4438148b3911a213e43f884e83f348344598ddf0df6285c37f8a09246e39bc12b88b101261bf4359869f03f20e6c1c78311247a054c00b801d017607cc6de830b1c760c04503523d9c3205543838dfd02fa05ec059804101f6020c16b8765093a1c8c7618787246b02a40ce520d8dfe282437e8a0f12c2053c90648b38df6285c37f8a09246e39bc12b8259116222cc37e8a0f01261c1c91c8dfd026a48d44b08e1902fa05ec020839b0dfe0e3c04182d706220cac24e8e591d8607f4054923b8f42025c3998756a4731bfc37e922ea46b48dc91a8e6ea46f1bfc37d8270a46b1bf450786ff141204d44b086fb142e095c0fcc8b111661bf450780930722069c73f8a112456160c761847b1d9d024e37f8093012a48e46fe818b1bbe07e491b838f0f720c4419587231cb21e640fe9235035609ac73741f9a462386491c8dfd0316377c8c9810f04321acc34f923b061607c60f8801903f148ee37f86fd0d661a7c71d830d03aa2adc09c8aaea47348c470c808f0116464c37f86fd029e054c0b4815502d6005c00e80ad1b7a367c01780710e8e1d24393872b0f761d7c91b821903e638ec0ea80d4a46f48c470c809501160e441628e7ea4631bfc37e8183030a48c291ac095012648ce0d881fca463377c6fe922f8182054a916c8770e9d48ae0559229858a489e3dc92258e461d3c04b522382aa055c0ac8dbd1b3e4886020807ea43f3aac23f8eb490cb06dc10747378e6e219290ec03f00bd486e6fe92198dfe1bf40a9520d826a37f28c9d2112326483459352178d661a9c19b520d8d5e1a9c90685f30416188c5095193a32614fc90ac6a70d3e1bda8c9c6fd161a2c5c2c191931d9d484e35786a70be5484637f838ea41f06a41cd520d964218343028a13164a482e382920985aa481e34091cd88fa1a1a8c9d1cd23260e3a902c6c90a5e1bda0e1c1c103861aea901c53d23914806364870ea3ff0e6c0cb85a4a3fb0b548fa519387022c5c2bf91f3164e47e44448739106a14ac2bf85a3091a188c30e848f14262c9457482d523261a1a8fdc109066d47e6367871ca3ef039c8e9c6cb23a547d60cb839aa3e71b948f8c6c70de947be39c91ed90f61c0a8f5c49523d347842d151e78db60fa427851d385ce0c2a43ec7030b4e474c43e51e58dca47228f1c5a523c320dc39ac73510fa1c0a8efc1bb0045477636c871ca3b7039c36382e9061547662d191d79026474e43f8836a3a303a40bd51958d9212cc298857901d213723e2c703232a1f128e7c48d0cfd47361c08b170afe0e3456786d90e3a222439c8811239a2c9c8e78595161a47442938af50d920cfc8e98abaa3ab1b248e9c2e901de0c2a8e8c6bf067e2aec36582e9061603340778af5095213328e7cb170d7e2c04290833f15761b2c174830b019a03bc57a84a7099947361c0857f071a2b3c36c871d11121ce441a86ff162e1b1c8e585970df2145c2d1848f092a2ba48c9856d0e1d472e371853723931b1c37b486d90da1a6a8e3c77f102b21d440a4825904a222c3bd51c58d8e1b8437a51c3902247064458824a37f069c2e051bd8a9e46ee34d882910ea21b28dcc4f1236f204440ec88b103946d637f836f06e20bd413751b390ea1f128d8c6af0d4246128d7c6450ada10d423648639112222c43151ad8d86146c25384caa3573f04142911ca35301241f151a786e646960dc826ea1431b2c1845097a34a425c1fe90a0a34b104c2009094a347468c7a483fd1e79468e20984011e754686163919f8f32467643b87b886e71bfc1b9519b90ba1daa8ccc2e90611465e3818845232b21d444041bb837606f435d51938c9219345925191891219fa8c7c57308e5463623d9186a31715cc23a51898c9a1c3a37cc6c70df1144e122805e8a1b144c355850c8b6b16d438751879aca15246b651858af61c3a8c1c421230315348bfc703104a45f6445887aa2f706fc135484390fe210a8bcc28b22ef1c0c3d98867110545d62b9870ea2e71ae4355820b066d45c62108552a2df17b48b3516d911622228b5c0c9029945a625b84b90045459e0df8216a2cb16048b1c4af0a994586248849518e9) (q (ReplayFast.packedGroup 6 0x18a4625813919f94a566fb8df51bde19cc31485e30cc14a3e9478dfb032636fa947c18b031e37728c6c3110e0a1bf437d918d1bd2396c6e680b3251e11fc23c84851cea1a0c73c8e7d0c5215243378cfca51f39cc9478241080a3552947c051036e03ec3b287230f9a0d1417c81f4a31b3b2c0db86af0d4e002405580a3231a3544735824108f217c4108518d81561bf437d918d08fe11e42428eaf1a8237dc75e862904821524545518d81461c1437e928f0482082c6a28d5f1a821a0423b918d0ce2178c67c528f81461bf437d805f1a8a350423b918d1aca18a4545400985660b1491487b90012014402a87231b96374c3d2847f04ba18a46eb4ecb80c601946f34d418156028c6b448c3836e010c359869f25160c2c0fb442b8126000438286ff0d661a7c1528ecb071e0c441958309073649cc3f9928b118610ac94783010d661ac40658dab1b42368c159818b1a814a3e37d8a07157e082c32d8abc9a83018c02880b3245202ac05192890d621abc6a08db9007211dc23c80830046118c1df442b9bc64a3c21548c391864a3c9488279252737a40c58dcca523379c0c58dcaa51f37140c58de291871c14152839b25164a344618de30857018c215528d9bd238846e68dab01664a22945c17324414a260288301250b0d1407d92310f99230e13c8de71b96014405981a300fe009401c88c31aa110ae38282a50d661ac47108dc51bc6387c02880b3250a020c03f844102e6032c011839d085603ec71787670c521c9c943c7fb084d4a1602880250072230c6a5523190ee1d923f9c7f3007248c2941c22b1bd149a602d922d812e48b439d5231a462388411b8d4aa46308ac1188d549d9700643f9c70501260a943c8c07f0e5f068c1cd44578df6285c32d8a1481271bfc37d803680031c1437f86fb012649a48c9800104db0a9401bc1bf04e9000637f838f2506464c1c88e19246249a471d83110656377c028826d01f61d94391873b0002090c6b8802b0142016a000c09304ee00049348e3b052a39bc0d7919325060c441958ddf00a20e4470c923104da03ec3b287230f22115c3b387270e4a01943978ec3006e1fcc015805f1ae11fce37e86fb002a0e7421f8eb507420f7474d4457804a01040ed83011b7900de0d7806508c6115c74d8eb5006e0e8400a472fa3260e4470c92310656377c188805104da03ec3b287230f0e02a49438dfd000249a49428e9b008a1dac39787f30d661a7c18486fd034206742cc85a10b3e05540ab8ecb1d9e36f426b8597090a120407a84e51d563ad400e83a5042217841f55287a45605540ce5285a482102c6b85283a4d238ec0008219046249046b85193a4d238ec72c821d24d238ec72c81ad00a6024c13b86ff2326022c04a92311c320e4473f838f24ff0c448cf5193a4d238ec72c81ad00a6000404986ff232639fc14a8e6f00ca0ad493f838f06224a0691d81fca4ff024c00091931cfe0e4470c80a11ae249f601c927b859e017a8c9d2691c7639640d6809304ee1c1437f86fb05820abc1528275003a48646fe806324f2029c0518e19232635c293cc2af00a648a293ac219041e0c4407d41f983f21e628c9c053022a377c136831b0316464a937c1111b7949a60008093053a39fc9378d71046e00049348e1924e637f4908831124de35c40278093053a39fc14c8e6f055a49d439187650f3248cc72c832b1bbe09b493bc18b01f549d60008093053a39fc9378d7101460a6473782ad04ee1ee4162527382d648aa938c02900b549be37f838f24d2386493786b30d4e045419b526f8002010c936c24100bd467e162919f03f949ae43b8798a4d3065c0008093053a0e6a000c09324ca0e4470c8d9f04ee1bfc1c78311000205540ac922b1bf9000604d923100c206743c387890e461c9c3b2874700e20004002802f004e03ec6de8d710222377a933c8790ee5499638286ff0df60a9c1559263837209d2930c0fb24bf1da492ec72b247b1d4c04b4093812648dc737923d072239fc13e8d9f04f238ec92dc04324b3068c03f525788fe116c22b8eab1d360fdc761525590f21d42929c6ff24970c441c7524780ca0ab40539250a47b386491e92371cde4844923832b1cb20ad40298e19246201949259251833a493e04b924da45a1e1a925d2471c321c1c04d80a11b3e35c401c923900fe4926088817aa48f48441888e1924621acc3538ddf00a20cdc1cd826d01f61d943918787247a067404d80a11b3e35c4922c243248300e402f523d82aa48ac9118dfca4571bfc37e814ea4371c8c39d805aa32703ec0fe8adb8ed621743cf48c381461ce607d805b04b31d940fcc8770e75076643c875c8127024c10c81d903e208cc71d41d98126086437f86b30d4e1a7c184830b008e07cc0db8e59071e0cdc11281111ae1024e37e81d903f248e46fe92371cde1bfc56d86fb1622095c12c88c3012601941c78311065639640fe879b0f3a1c9c39587730ff61d4c04b87390722386404d80a10152488c6cf8d711d8604f401c84770022020c75a8441084907e60ec81f923261bfc37e86b30d4e0e3c19b820b161e486c1cd82d50bfa2c4a90dcddf246e39bc37e86ff03b22b6c37d8b1104ae230c04980650d621a9c1c88e7f24563b0c23d8ecf08f23aac28a84ef15f9076691b8e6f03b2486c76780650dfe0e3c188832b1cb2) (ReplayFast.packedGroup 6 0x195412e4d41a4720acc37f86fd257233e462392491a82381a8d0c29900ca002492986a70d5e17ec91c800108560acc10c847723424b1c72781b10f821e6c39387a704ba195495c92491b554b1e37d86290ce2348a8d0c7050d0136ae7278d650f82028c8d04adf8532019400492530d4e1abc2fd9239000210ac159821924ca36ac963827d013a2b7a963c0651b0235e46bd87c1014e060c91d4dab885636ac051809d022a34fa6d5d2650532002435386af0bf648e4215821900021c1496386831b5609f46c78d791b3219cc1ff92b9249234fa6d5c6fb165219546d552c7a4a648e415986fd0d621a9c34f847b251209f458781170dee142c5968b030b12148c763528980ca36046bc8d9d25121f0256fc2b30dfe1bf437d8b0f15be2ca432a8e06a58b1d3c43b8744a587118c949c04501050a6621592c300120a646a880a30002398c71e9253056608641ff92931cd50a6637f86fb04e20a6493252c3822a0e6a960c09d050a0b1a95fc03900fd4af64c4899d03ae27d295dc6ff0df6195462252b98dfe1bf467c8c47026a27fa924c707022a4922956c72b027248f2949d2391bce3b2c37f838f062211ec1018e6d25131e740c7925c85331bfc37d82710532091a703d2390dfe0e3c18882cb0f721c8c3a78799012e080c70352838dfe1bec6918c4704aa0b1a929c05300aa3922703c1391bc9230e0d582748f8306c40ff442b843200240008e3f08564a4c04488c3255a396c95c87c11cf202a408a8e068f8348e46f492530f361c9c94187c0a4a70af49299288a57338fc9568e5b247237a404482bd04321bfc6aa80a51cf211ec73e92830e4e1e6c9259288a5071fec94152b78882020a461c0091c7e000421592ad1cb606c46e6929301160af4029821907360c6c93981fd1bd21e7c05988c2a56b095462352b3874a13bc1f55293801238fc000842b255a396c0d89293057a014c10c86ff0dfa1bec35986af0d4e0e3c188833703fa48e43ce8de90e561d4c04b818f1cfa121424085fb1ce639d42f48629188a04e467b52ad8dfe1bec35986a704e20a641c783370736045412352938dfe1bec03180651bd2396c90c9291803a09d2944c0530dfe1bec0fe9233035609d472d5217a4e6381a215c6ff071e0024000842b1cf238fc93292371cb606c415e821900a60c440fe879d0e561d4c6c380610d661a9c90b80970136381c9448336a51b39d423f8e72a513361c0308097013204546aa528388ee11e473a8e730c520e942a48428a42f485c91c8de9031e1f0623d8e7c885738fc93292371cb606c415e821900a60c440fe879d0e561d4c6c38061013e025c90b92391bd2063c73e80610f361c9c3fd8481090a39d47398629088a0e94213400980021bfc215926514324a44004838f0656082c1cd87c125424a4a3e0c39b01160ae403282190f8209f416287b90f761c8c39387a50e8e4a0c23d928f245605a423b815500e2001c017825d0c5236d2941c7050d0619c46d5c6fb1656196c59747c187364a0c6ba400980024a4415c8065143208642159265246e1bfc1cd838f06220cac6d580091aea1f0413c8d7f04824ac469f47c19aea014415c80650df61ac435387c11b3211ec6ce847708f2364c6c785150c5213bc5824dab9b0e373415c806504324ab46aa8241251a388490c922b02d202b49448daaa55b0144013809924d14a3610c824102364a32004c06504fa0274004529f88fe3a9a948ca190856499491b80011cb63614948809d00c20acc10c86ff071e0c441958dcb00124ac41428d510482387a948c42b24ca48dc37f838f06564a441cd4a198856499491b80010dfe286472d8d850566018404e839b071e0c441958dcb253e4a64948d2a125214a7e05680b32432379a50cc39b253e000415c80650856499438286ff0df60e3c188832b143235d495682791afe4acc3418d990ce64aa469f82371552095452952b388f636740c992b1255234fa958c051014608dc04b874f0ea61c8c395873b0ed24abe02d800501f54ab602882b900ca4a0c3e08d9904721bec50b862908ee364a3e0c0ab0f810b261648096a507062c9508d7894331c1437d827d25062864955d29504563714954c03d00bd4a0e13e9283013a0ae403280b303164a660289260a5074a849548237250635146f1803d25314aa638286fb1433285c32a868114314a9e03882c5254b1d1c43c87baa53f000421586ff1b0e0e6c1c7831106564a7c6e680510572019423d8e79013e4a846f49293254702cc930529f9b9a0ae40328e7d253e37a4950c1a324554a7e0c9805101664a843b4929f0e5605743a98dab012e026408d8d54a543064c921529f8ece1da4393872b0ee61d4c09e80970a92027c73a929d88ee39e25ddc6ff0df62eec56a8255181d4a6e4398768a52f1da48c6c8730ea5230e8cd80fa885710ac0db80430126000437f838f07360c441959273118609dc765918d0432084494b92992536396c6e682b900a202cc02f8d5501f61da4395875300b2025a94dc2190d5e1a9c2f8847900be4a540288237056635046b487c1812e19cc164c75705921cce39987c0a53308646f4823700be351294bc2192526017c94a818b046e351294ac2371a85463638286ff0dfa1bec8c6808b012a4a4494982c50f721c8c42c928f08f612142408683252a062c6ec8dd70ce6))) (q (ReplayFast.packedGroup 6 0x1dae35986a70dfe0e3c1cd824302220cda120c2771bd6355c3ea8d892472374495f816b1c1206149778dad00a203ec3b2876b10ee21743ad879f25ea48cc01a8e43048238923eac28104fa38941228e708ebb1f546f592f71c1249cc6c480990eb94bde050875da5e2013c02d873b0e7a21dc43c87990eba48cc72192f51b120a0413e8e25047e39c297ac6fd0dfe4bbc6d680d502aa053a977c6fd0dfe4bba978c6fd0dfe009c0148d891b5a4bbe05d816d02a11f568c3804f25de0e446f080a1068a1f543e9883110ba1d0c3cf805b246600ac6f2823f1bc54bbe13b87919bd209f413c8d791bc6010c3c851878e0e1bf437f92e7029e4aac8c3806925d7068c0c05187a4724b9c34f86b30d4e1bec37f918705aa0e3c185833704162ea43358ba3256f195c0005187a30e361a955d2390d661a9c37d86ff05820a641c792eb066d47be170838506b9461e939839a942b0b743f9c35d08af47bc3eb42c985821abc35392ed0592000400487f308ad28366f386291be91fce16082c900124bb4110822b046e38749548d4c85930b0435986a70dfe0e3c1cd82c9066e1fcc1108237256d22c68c38d448fe748dc35386b30dfe0e3c164833724723b2c97892ed0dfa282450788b1090611f4244858b245202ac75e8eaf0a9237da2c5c1390b1637ea164c6ff071e4bb491b83810dfa1a9c37d86b106564bbc33582110cda121c23e8489003a06dc28a92191d964a3c1648a0f141a28542c483e91d4d0b2637f838f06560b0495587f300a208ac70f8d7f1c660ab404f82c8a5df194434f86a70bda1bd4244823914361afc367871b111a21fc413886b0df6285c37e8a0f0dfe2824160839b0d4e1ac428a8a0d0b1239b497792a11bf54bbe257813506b2258434d81a70c56459450852ed8dfe0e3c97682c10d661a9c19b92ef07354bce08a824ca5e30ab41578e3ca5df0454160824ca5db0b0414c86fb0dfe0e3c975c20b25d3482c33552e7817648626b9d2e725d235cc0ab8d78a5d3057c0ac8da2a5cf36946f0815d1af54b9670981851bad4b269648dbf0306370296cce05030606146f392391b954a1e12e9255812e49543d34e9990ee1e923e0d2d9250e3612395ce6908fe398a391c0530566025c3a9872b0f3a1d3c39187b91d321f02971c1b10bd20812970c0532466080c2f48e62a5bf025c2c39232a5bb21cc3ce52db81f6372a22bc5f308ad4b66142827d1c3d4b5e3c592d590e61cfa969c053044649c2081c051012e4a5c08152d191161f5a967c33724214b362778cd8a5970c6c60452c9830a062c6f0528784f235fa6a0c6fb181e195c604429985320024393c6ff0d661a9c19b838e8533002437f86fb1a820a62215ce4f0bd23a7214cc299001210ac94387271c9d4b1e43c8746a497489c16347278012000423f92c6885748e414c8009000210ac2f28de48857000492582990856002494392391d9618a43938e55090a4b1e2f18e488e4f0acc38286fd0df6063c2a4865719fa1a0c393893588f23922393c6fd0df624d41d284290ff61c9c3a88097014e028c70192b7822a35328bec69b0e0645f443452b591121c72956c6bf23f22226381917d11114a2675184851d794a1e14c85e5000122064408702a49748e47658299000210ac1598219001238f46f380530bd2398c24292871cda063c04b874f0e461ee474cc65705950e86021807e853348e4000842b05660864004829908fe0e8474c8e3d1bce39a4033928700a61214736818f249648a2943c0a70146381408a8d50a4971214736818f00ce014c91c82772496025c051809d1aa2361493cd249257d492e02986ff0ea61cac3ce924b04053a6637f86fb1a8309c413a81e104910e8614c84852472000421582b3043200241d08d410c5246846f28e991ca94686032805303621f0412e879b231b21e43d34e998002002410c842b05320e846a086290dfa1bec35786a70a9217cc67b4d4180ca121423f92391bea393c759818f24f2029c0518e1310b704546b243a180ca121423f92390566086413b827904fa216c33982c3074237d47278eb3031e348e029923b0f81161e8c6879c8743086437e86fb0c520e842c380531a8224d22c3c2190c520e8403292890b0e1cac3ce87c108f239424aac1a70735161e37e86fb0ea6025c0c785870312162c6f18ce91bc2010c0d3807e874301946ce8e391caa3af4021805301061f0422084630f363a6439383a1250d216e24292390566086469186290cc2216c395879d12aa3954703c0530f81255610c87050d021bf437d895519fa1f046a0c5491bc9348e032848508fe48e41598df51c9e3acc02987c1031e1e743958753012e02ac56fc4791d5d0a6691c80010856002438286af0d4e17ec14c8adf1a82381c3408d229c0f09e413b806524a60acc10c86fd0df619cc95d82c304aa33dc70384772342025c09c858b250711ec6fd51a180ca494c3a887530e4e1cac3fd879d0f8239247278e1d074a109c02192b69c0f01949298e511bee1f04956879c9a471bfc37d92b51a45350614c80650012494c35386af0bf648e4000842b056608643828d411bca06c43e087990f361c8c39387b90f4e09743148df508ee1a0c6fb80ab0ce64a0a6a0c7050532019400492530d4e1abc2fd800108560acc10c91a10d0635043398e5103621f043cd87270f4e) (q (ReplayFast.packedGroup 6 0x9c23bcc38b02761fa44188778a58b4b1404b531390f24c463a88096a61f1bec37f829304e54b5e96b819ca61b1abc3538790a6174b543a45309816603ea983c4af0b02153a982ccef084231da981c06504b54c0633386af0d4e1c142f892ff88f219fa97cd23925ce048a97bc88d0fb321fc3ec52f5809e02840c2819d01f64bb694d878a8def21743d542418dee368c120821925da4bbe01d805ea5db2d446a252e987fe37da950c4e50b2e37ea5a8c23d04811d763d688310e991bde3ae824116a20d0c37b92a107361c1c06682410eba2d441a186f7254205ec1808de30dfa1bec97485370a7e165c6fd92b71ae6279c2c189f0a5d31c1c0bd86fb140635cc95bc29d07414a8635986a70242045c6a28335046e4a161c88de88def0334383869f0d4e1bec35884dd0dee32e40688a03233b068c0bd4b51819a1acc34f830b16a1461e0d485c096a31bec1208b510c462eaa5a8c6fd0df62e2c34f86a70dee14dc29f8b7f0b2e16246fd476b832e0e5a398c7ad002a20c4398475d8eba2d441c2876a9bf3145408b850a8ebb1bf437d86ff17e637e43ae81a30352053c5fd85831b8b37ec23d8485168737dc1ff8dee8ebb2d0c37e86ff0eba35125a1c6fb1b8a1c1c34f86fd0d661bfc35881a3024226b40a7830b09ba368c5a180d117b137e6570876a9b8b1dac37e86ff1b8a02ec0a8816915c137163b583811b8a35141208219044a08c46f188651bc9371608d839696a31dac1c08dc51bf236fc5a8810f072d37e69738b518dfe1bec34f86b31bf20c2c5a84df98df61bfc5dc833d0481371637d86ff17720c643b5d2110dfa1bfc3b58dea987f0e4434f86b325ce4864939830b003a005c93281ee94ff153c50cc88d104f21fc41347a58ca217ca172d29b0f51090637f87a5187e37ac1c787a5187e37ac12082e507221a9c3598a7f01ee0cdc50c86fd0df62a2c0d48a950b0612246fd4c3fa5420b923d2ca7f01ee1bec37f824114a21acc3538381070a1e9253fc6fb048229fc51786b30d3e0c2c0668c3f05c936863ab8096987f043c5974bbb9bd648e46e84a7f85ca1bfc37e8a7f0eba36fa53fd23905ca0904383869f0d4e1bec3588117021e1bdc6fc84dd155629c419f851d1482042453f42e585ca2b861c0839685cb1bec37f824114a21a7c35982e51bc24b9c570830b111a28bc43f837505ba1f641ae42e5872e1bec12082e50dfe294434f86b315c24844446887f0fb2209c5dd80cd061621ec5174bbb8dfa1bec1208a8b165e042453f84af0b12153a597cdbf25ce368245ac823107e224a409c87f10250b960c286fb0dfe0904528869f0d662b84446887f0fb20b941bc837512e628bc073830a85cb1bec37f824114a222d48f7835d05ca0b749424ae18dfa1bec545870715c22aac8fc857f0b06162454a8a7f0a6a16ea570c6fb0d3e1a9c37b85370a7e29fc97e8a9490f70dd416e835c8f4b0cd452042898f4a4674162424184820e54120828925da37a2120c2410d661a9c37d887b15c248e49088337059e0b541058b2f0cd64adc5944ae1848221ec37f838f048221ec34f86a70df60b3c16a9237165e379c570820b0dea2ca43028b3095c31bec6f282b52342178432b866b232521ee167887a91f7082c199487b8faa37ac43d86b30d4e1bec1c28ad305aa2cbc199820b165217f4591487b8df61bfc1678ae08f2317cc24385f684831acc35386fb0dfe09043c88bbb10f648e4908833705aa082c6258c450cd64ada43dcbbb04ee48dc3c886ff0df6090447e88fb1bce21ec6f282b50362098c1c787a9062221cc3ce923290f71a7c35986fb0dfe08fc6f1830910f62d425ddc79104821f546f586fb0dfe09dc34f86b304e2379c5dd92f51bc60c241408b5125ee35e25ddc6fb04ee1bfc1388de70d661a9c5dc92f9047e0cca43dc1d7187d1f5e0d383988f2309dc91b82890f22379a144c6ff0dfa1cbc0a742418d661a9c37d82410fae222c3d78bbb10f648e4908833704160a24974829885131bf437f814f02aa484410592ab25ce48e438386fb072208fc12182d5030219ac0348001230e0a240eb8d170cae3472144c3771b8a0a247008d4b00a2061403282530142494243dc2410fae222c43d837725dd4bf636b85850e394bbe697870297772eec6f5921917764bbc6f592391ba2014413b92371cba094c97e8e4324661e84418876d04821f843f68895015a03ec07f81930dae1c7297ed2390d661a9c19a83950d3e1acc37d823f1c4a0c245a181d718054bbe5dd831125de48e49088dd10622484413b86fb0dfe0c6c1cb83951c8608fc93982711c4a36241408e5ca5df0c445dd86ff071e37aa5ddcbbb07021bf437f876b25dd09061bb824107022eec1b082e105ba4bbc91c869f0dfa1acc35386fb0dfe0cd45a1830b25f702ec0a952ef84ee1bec37f82711bcd2eee1c092ef070a4be413b83950d3e1acc35386fb047e0ccc37a8c1105aa2eec3088c02a5f309dc34f86b30d4e1bec6f182811af20c2497c833304161bd497b8b9d174617fc5d552f784ee4bda97cc6fb16864bde1cb83012516368a97ac381072a08fc18b8de4a5df0e043eac6fd0dfe1dae1cb875d8346053a120c37706ba0d7c17282e105ba094c3ae8241230e351413b876b072237a413e8d7903464afa3b5c7070d3e1acc37d876b02f60c2c95f8d73133d) (ReplayFast.packedGroup 6 0x49761ff847b1cd548fe11a8489247e0ffc23d8ec2a4af1d3c43b873b1cde024c72c9327264538ee11183250e7138e615882bb1c7d34e69848ddc893309dc0f94235846a126423f8ea707fe11dc75e4499a6d208d476786af0d4e1bec37f8eb3093202840518099014a385c73e8d9d1d7a0e4474587e91cda18a41ab84791d4e17c42f18c4494a3395476786af0d4e1bec37f8ea70e4717ec2c5c5e9188912669b482351d9e3acc031812d009e1bfc24c8e8b0f3239b415c86290b1639541c7831106564a3c951935a8b174da411a8ecf0f3239b415c8063025a1bec37f8d391cfa0a6411187230b16294269cc063009e1bfc1c8838f1c2e0c440c192808f33018c02786fb0dfe024c91b8e5504ea0e3c13b82bd035606e41888e39043e07f43d08799106221dc3ab87b9012e0b140c18e7d0722385a24cd369046a3b3c031804f031a0afc04b875110f21dcc3d38499012639b431483571a721cae131800f027512669b482351d9e018c0c6804f057e025c3a888790f4e395424c8e6d0c520d5c0d88262893308d472a93691d9e018c0c6804f057e025c24c8e7d04461cac3398e3b1d79486e313917c9c7739f4111804f0df61bfc13a81ab08f248ec2f48ea68e570afc99844998ea221e4392874f10ee1d1411a8063009e1bec37f87e904e209d46ce82770356009c20fd37300e2107c099c133002908d69b4921b0e56126411a80a1014a4cdc6128008846b4da490d872b093208d4004935507fe4cda11ad36900c6063c11a921b0e56126474682b9009e025c3a988730ed21d3c43b87870dfe11dc71d8e89071e0c44195880fa6123762395d21b0e56203c05080a3014a4cdc94e8c2588ee0e4470a480f846a4da43958e8d0572486c23f818f00c6013c04b875310e6309492b879d07fe11dc40752579d1a39249bc8e72984b4da4031818f046a1cac74682b9009e025c3a988730f3a1d3c43b8787243611fc23b8c251c7711fc2c183ff1d020e440d08e0c984b3a8c407c2b9009e1bfc7288e89036217a41c7831104091cae9b4921b09331c5c23f8eab07fe4d9211ac6fb243611fc9b4818f00c61a9c37f86b11c763a3411a80930e5639741c7800926c60c4419583911b96145470280b309de4bd408181350cba309211ad25d26d238ec746921b025a1c1c37d86ff26c609c413a81b908ee126499782b3057a38fc70e8e51059e1fa41c88d810b7a05f411a8e0289331bf437d86ff04ea008421f844108ee09c413b86a708fe1abc2fd818f00c6013c38280970e9e21dc3a2880f26e6495c3f4807d0d06160c9bb92b9093239442f48ea2a6ef1bec32a8657257604d44fe4e8d80023a3292ece3b243611fc9b4818f00c6013c7378e3d1cba0af49b1925d262f1e7415e86ff071e0c4411292e09c77486c9b493631c76024c98b536381460264052936308ee39e43f48d989c774da41c0932f2436063c031804f012e1d3c43b87450e2e38ea9b9c02700e9495e6cc83ff1b1d38ee03186fd0df61bfc737827104ea09dc01081b9087e38ec2209257005601d46cf536d8142028c9b68e12a4374da42a48eb5243639a415c818f00c6013c9b980970142028c7098e7507224dda9b9d3690a923ad490d8e690572063c02786ff0ea621cc3b4879d26824dcc743521b8a92486c05180991cea1fa46c9537984461c8a9bbc7171d0d4dce1c7831126ee4dcc7275377809e08949195375862e393a90dd3690a923ad40c78063009e1bec37f809304ea393c0dc82bd1c5e025c10f802b24354da623e93691d7a121c1ff8ea6a6e70cac984935a9b0f028c04c8d86a6e30ffc744536f844648ea9b6c3911ce94dae23e8ebca50306c41129280a6d315249b48483090e3a729b4c47d0a92120c1ff8eaea6cf3b3c2778ddea6cb11dc7615349a6923ad299bce8b1d12152499b53639cda39ac2a484771cd14d86027802b035e1cc4131535f9c323a34911835704ee0504007825aa6bb1d6404b53498e2e3aca69cc3570c5215242a5825f04c634e4389837f26914d6e6ee85491bad4d667678549243d4d5e75587171d4d4d4e98d9352a6ab3a04745847f0a923a1a395c72b0a9239b29a9ce5d05723a329a8c4ef01f94d3e08e8eb8a69b4cfc737534b9c0a055c6d45349836a06cc8be534796a24d165068dfca68718a421453418e2e3ad299fc7171cd94c6e15b931aa67b0dfc8be4013856e0d5c00880130282108c131533b8e2e39f299cc4ef02054cde23b8e86a66b10147405333a63e0ac472e5331812e1d3c43b87b90595486e90d874e846b08d40ac859f12d94cbe99782bd057e390a997ce5905763a3294fd29f1d654cb61ff8e8087530d441ac871107514cae3148c30a47748ec0ff43a987520eac8be486b90fe21ac34d532990e61da49845327809e087c015805aa64b0d5c1c553239cde4c3c71d53218e0e1a9c358806500ce3814734872b08fe11dc27785150b7a39ac2cf8922a63f0adc1568e70a63b167c2778c20a6370afc73752af8632397239cc04f255e20c43d081fd001e001c39c52af809e1d0c3b692aea633161c10153178e2e39ba3f3c85d0fcd3806702930f1c01493604b924d0341498e059818b00ca0d5c192813b26124a6c3ba47ad90621eb2710c6fb0dfe38849318e5aa61f06e49874779831a018c3bc531583720a9a3fbc7eb0fed1fa637d86ff052a)))) (q (q (ReplayFast.packedGroup 6 0x13c69c43a980c6013c69a82b9012e1d3c3a9887710e61e1c3b49309075134d6027925d1b964ca43c54c33809e12242438ea71ba638342cf930925da06823fdc3a526850ea692b8dc0816b1bf437f8c2b0b0a307a009c3ff0026063449a84851d01004e1ff8235012602d49a9813300c6013c37e86fb0dfe025c3a888790ff6004c69a8e5d1d023a3423f84851d0e3a2c3148e9b075230c2009c235012602d49a98063009e025c1ff848d02661bf438286fb0dfe004c38b80b706ae30c432a867f186502de9408e6c816b08d4049813300c6013c37e86fb0dfe12242418487126a0ffc7408d371cc63a9c74e8357056e30c404b862b0e2a1d4443c87730f4e04fc0a0800f016e02d499e825a926b06340c78e8a846b08d41c8924f126a060c9bb9334926b493c11a93410002018c6c08e1d126a394270ec6ff071e0c449bf4d81a49e08d49a080010dfe0e44099812d0e0e1bf437d934b1ca2380c23b8e4f074a4dec15c8e3d261e1fa41388e1d1b0205f4167823102b225aa9a5d341046a4d2c000524f846a0e441ff924f03064cd42428e0ca49f0ffc2468235268200041c8813300c6013c38386fd0df64e047248e03090a16f472a859f19d2068432e924ea7031bfc1c7831100c64dfe02782bd26fb025c3a7875310ee21cc39d879d044a016c00381fc8f331e647364e018dfe0e3c1888391009e08940fe9233035a38029bdc2350722380c9a080010266018c027809724a21d440ac88791b021fec3f493431c794d2e11a86ff071e0c44031804f057a17a41129318a68308d437f838f06220e440998063025a013c38386fd0df6122423e8487266a4d047288e151d4608942f39319056a48fc735806902b209c40be82cf12d54c6698c8096a68308d41c8848908fa1c1c2de84870dfe04cc37e86fb07fe3a9c7248e0d0b3e08946158ce9150a0b3c1388b0b04aa398a99ac18f0306385a94ec2b52465497670292578b3e0682461d3691d1508d620b82351d1211e499a4235882e08d409986fd0d5e1a9c37d86ff08f61214244848124ba4cdc7288eaf0bf617a467b86290caa4a7467c82d304e108d620b8235265e230c9ab84791a773af438b8ec291871abc35383e50bf64d2c0c68063009e025c3a988730f3a04cc37e86fb0dfe34ec2f48c2f06ae0e1438b8e6d1186081269dc18d00c6013c04b875110f21e9c3b981330dfa1bec37f8ecf1a763b0c92b847726820d5c0d88c31027e050412d8eb98c561c5405b80b5267908d60c684170266018c027848308fa121c7578ebd1ca23a8c1d282bb012e1d443a9887910e61dcc3f885e725660fac6ec840309ca08d475c537990f21fea74dd343084a397422287e91b1108d608b823480271d4443c87a70ee60634031921f24ae004c74d534b9caa1c5c72c4e9b8ea221e43fd8773031a04cc031921f24ae10941ab84410886111409f8e9b1b3e05540228080a64738f43f48d80883f36243f48e5c846b1acc35382350666043211ac18d00c61bec37f801d015a02e413a8141027a0d5c9a54133846a107c09980a1014602949b4932307224dde23d8e14a6df025c94b80fca6d311ec74452e1825a1bfc0c192c91c120cac1c752bb8a6a1702551c47b07223a22099c41f046a1abc35387050df611ec24284891d1a2a8c7409337026639cc3418009053219cc72485fb04464a8e552865b155104ce37f841f046a12145518e81071e0c442448e8d00c6013c1c88e0d030604cc049832b1cc64a8c6e94133846a1214551841f1d020e4470681830dfe0e3c18884891d1a1204031804f1c920af41128133012e161c9704aa3883e08d42448e8d090a11ec35786a70e0a1bec1ff8e89257639e43418009053239442fd85e904462a8c32a8aa4a5771bfc20f823508f60ffc744838f062212247468063009e0e4470a81832576024c1958e6b1bb24a8e15c92a2a5770ffc11a847b083e3a241c88e1503061224746848100c6013c72882bd0bd20894099923b036239aa625cc470cae312a623c6ff2576311a9b2c2b3057a38fa20fc235083e02949b1c405266f11ec2428ea28e473abc76186290e454c8e23d8e78a57311ec91fcd990fd239aa715ce6f0fd2367a696c7730f4e1fec696472387ca1abc35386fb0dfe1c8c728441f846a120420f82b7031a08d4031804f012e1d4443c87730f4e1fec202923f1a5a38aa698c48509123aaa696c357056e0634031854b002618a4213826304be110400781af036a06cc13b8713027605541bf806f22fa34b46988043010d497623d84891d85107e11a8481083d35fe9858074883f08d420f80932502024c92e441fa47e0afc0c68235253a04cc20f8d7e9c57121474e4d7f846a06340318d7f090a39226bfc2bf009e025c37d86ff04e209dc242874f10ee1ee415f8e7304460b1220fc2bf031a018c0278097083e38fc116c74f10ee1cec02786fb0dfe09d40dc8e1d005608b402d441f809e1bec37f85e907fe11ec13a8e7903564dba099c063009e025c11a86fb0dfe4c3c3f4827104ea09dc0d58133090a3a743a888790e4a1d3c43b874500c6013c7158d8f0056107a099c063009e025c3a888790e4a1d3c43b87451afe00ac7178e4f1b020e940994e2f809e17a410f923a9aff1d4443c87250e9e21dc3a28063009e38bc6bf83a5004e04ce0998070a53b4974940c4851cc5) (q (ReplayFast.packedGroup 6 0x45f22d7c5af0a212a2e05080a3242e361a3fdc1030026013c37e86fb0dfe11f4244848708460164545923902a6007405680bb04ea2b7c2028e731d3a374c6d880670052025c3a7875310ee21cc39d876925a6016c07d87fb1c912b7e98f93331cb52a2e009875788fa121c5a1410380262d4408187571d1a2a2c3148e8708fe3a0423b937095171d5c099422d890a08b2506c013268d1d5e0098b51082e1d5c0498a0d1b0234e43148dab15be3a72506c1030126283491c86fd0dfe054c00e8a8b0d5e1a9c1f285f09b27372c97a8e04941b004c5a88df71bfa11dc50647578026105c9b1805902062d4437e86fb0dfe4cbc3ab8d811b2648e40a9801d015a09d469c86291b3e36ae23f84771d45367e525842308f23a726c9cdf708f237ba3abc103082e1d5c23b8d3a8eaf004c02c8103265e2d4437e86fb0dfe367c91c8153003a02b413a8a4b014202649a687570c52384c9398d929b3f004c5a886fb0dfe37f46f28df5141a019c98787e904ea378c6bc81ab013238ba69ac717253d292e0098b51009e34d403280970ea621cc3b48d9f0c52393c5258dd69b3f013c6ef8a4b1cb134d602781951c7a372c0338325012e4a5c96d4cfd8322377c6eb8c1f8c52372a525c32501f51d5e70c92731b3d1bd673785e91c790e1e0098dfd045b1c5c6fd410388fa1d5c116847d0846004c37e86a70dfe1ac42418489090e016437a83ff1bee0ea4757923902a6019c6ec8515015a13bc60f838702051bd6009848900b2121c23e8423009e1bf437f86f51bde019415b923902a6025c6e980ad0e9e1d4c43b88730e761da407d8a4b064a3922081c38502052a2e35986a7066a085a544c2bb1c7908b623e822d0eaf3a24243932c845b11f411684238026028404c80a51c2a36649398df6845b004c2448059090e08b415b806508fa013c37e86ff012e1d3c3a9887710e61cec3b4842314960ffc6fb83a92472054c3ab8dd89497004c02786fd0dfe37bc91c81531ba6007405680bb1b6200a4407d27500b51fee10c8311041d1d5e0569350884708b403282b70026122402c804f012e1d4443c8725090e120c23e842307fe39443ab8eae884701940098b51009e1bf437f8def1c923a740a981b1084602b405d8015005236c23f8c325267108b623e822d012639ac24383ff0de904ce00986fd0df61bfc6f581331cb908b63f8801309061224243822d0dea065402c82bb0ead1fc604c80a5247d1d5e0338013009e025c3a988730fe20ffc6fb83a90bce48e49598dd88deb004c37e86fb0dfe37bc0998e62845b004c37e86fb0dfe37940998e3c832b004c37e86fb0dfe37d47348133a522054a02cc191032a377491c8dfa802704cc00980a3014a01641168e7908fa3882116c0590026029404c80a1011602340998063009e1bfc1c88c25071e38547098d7b06221fa4702847908fa383400087fb0ffa21cc3b4879d1c02380c19593091b8101663ab81330026028c04c80a500b208b437e86af0d4e1bec23b86f51d1a3a1c23c8e1d0c5217c42f18cf68deb1d5c1ab81330026028c04c80a500b208b437f86fd08f21a7c35786a70be21bd46168c2f0bfe30d23d0ce431d1a1bf435786a70df617ec74087998bd233da3abc0130146029402c8cfd0026026420f80130132029495c81330026028c04c80a500b208b423c840526ad08b637e86fb0dfe39e47448ec3247e0d5c38b8c311d7a18a42408eae80b311f400980a50132028c05081330d3e1bf435986a70dfe39e47448e15247e0d5c1168059149608fc71983090dea2d2c61a83010de64d3c6dc405980b2004a116ce890dfa1acc35386ff1ca20ccc18b8bb08027004c0998e3f24ae1d5c00080090532203c1168237009e015c37e86af0d4e1bec37f8a4b1516196c12a86290caa2a246d5823588fe17ea116c4171c7e495c8cf80130eae0024407800100c6013c23d822d012e063c3cc422da4ae1bfc1c78311082e38fc8cf847900261d5c004880f00021d4c43987a1045a013c11182348f434c5c71e4757a4ae38fc20b86ff071e4974156875708fa0c440318e510656376469a83a90166062c99c47579c7e497415692570dfe0e3c188841700c6013c11192330f4220c43ab8097031e0ea292ed2571c7e105c23e919f8dfe0e3c188804f0df639ac049923704ea394413b81ab04460abc8cf525780260e52927c04700fd09ce1398277249538fe20b8013026639e492b924f1c4349740048e3f053239fc37e86af0d4e1bec1f285e90bf633dc544821f1c4218a423b8e74a4bb11e473952578026493c20b8cfd9cf211ec67e524f8026105c23e8e789a6f0d5c1928bb099fb39c499d8e7e95471bf437d8cfd0cb633e2407d32f26ca464a11ac6fb0dfe09d413881ab04ee467a009c2350026203c0c692e107222a8c49a480f802608d404986ff080a493c1c783110656018c0278d391b020ae404b875310e61da440784791a6d203e027880ea49f10140098235012604cc74dd3371a6a360470e8717016d387674484791d01360669a8ec308f23aaa69cce6b08f2398a69ac47d090e3a8a619c09726f21d421d4c48926d502de37e86fb0dfe3a9c7368ecf08fe0d5c9958eb2802708d40498063009e1bfc009838107220e3c970831106560ffc6198001075202dc15c80970ea621cc3b48d35090a34de9848dd29a6b) (ReplayFast.packedGroup 6 0xd5c38b8c2f0bce39623a3c0130dfa1abc35386fb0dfe35346ab8d651ae20d5c3148c31116212142fd858b1abd02561cb8013012a04546a2409589120e5c0098747012a04546b647478026216a04ac48724a60e5c0ca80ad1d96025443c8751012e04542a4848908fa004c38386fd0dfe355c6b48357092e30ac08b85b8812b122408a87a70ee615240098d4d1aae34ac0d8835704c602540a08eb9027d1c9e75780a91c25108e08c850a84e7004c6a380a91ad106560098d51020704541cb40ad815a0adc15a8e42815b2a2472e409584b6003c0d881411c9e152472a4091a61a19aa009c6ff02060244009838f06220cac04a819507224b2424080ac832b02540098423020502560818013012602540ca839b24e6499413982c9255630fc3e042738026040c0ca80090dfe0e3c244832b012237340c98e7c832b025408180130dfe0e3c195831101260e440ca80ad0267122400040958206004c37f838f0656024c048928f09122832009c1030266004c04a847f1bde11dc974409584e60252329c85d0ec10656048801316a24b6431492e4826748e439340ad8dfa1bfc0a980ad2456055491c809102664bd40c98e16826737040c48ddc812b04cc048808b012a040c009804f0df61bfc6f28de90446065491b827504ee0e3c0d5927e832b004c3ab8a0c8267024408180130d661a9c37f8391071e0cdc91c8de103123712048c10301220654099842389060022099c103012204cc0ca86ff071e0cac18880930dfa0e44211922b02a61d1c0aa80ad0906364c15c80008847024423b847f00262d0a099c103014202940998c2515150656048847f0206004c35986a70dfe0e3c23b833724722d0a048c10300262d4437e86ff0122024c1c7831106560654211936d026648ac0a98a8b02aa02b41c8847d1b2618a400041958206024437f838f0656024c0ca865324561cbc329810300ae0e4497c46538206004c5a88a0d1bce0ab412b8de9072211f46fb8de11b7e1c1c35386ff0d6212242438dfb0a2a16f498e8dee832b024437f804f0dfa194c0a980ad0e8e1d3c04b806500ce06523a7c1030dfe0e3c188804f0e9e1d4c43b88730e761da407d81030dfe0e3c1958013009e015c5978dcd252a49c23a3c6fd0dfe054c056801d2456055408192e7071e0cac1888093009e0e446c9806524a2025c6e08da50052203a329c10301221bfc1c7832b0622024c0098a0d1d9636fc32992b11bd1194e08186ff071e0c44009804f0dfa0e4423e8de11bee025c3a7875310ee21cc3c38769034204042cc859f2541024608186b30d4e02440998387a4724b3a099c0a30142040c00992851bc1024608186b30d4e1bfc099838f012248e419b40918122004c6fa8de5055e0ad415e8de91bce37f498787e9246e11f46f18d7904ee37dc0159327088a35fa139d2390e4e040a099c1030026013c35986a70dfe0e3c1888337247237d46f2806726f9040e009804f0dfa1bec37f810304e637ac5dd923902a62a2c00e80ad070e3a1c23f8e81090611dc240813304ea4d4c7458065032633f404b4387802609cc5dd8deb0dfa1bfc0a980ad003a040c54592f116a2019c1c38e430126397456f86291d1a194c0c984891d15194e0278a4a870f019c0098273177637ac37e86ff02a602ec6d6922b02aa040c54592f11ce24b4c39e88790e8e0e1c0c981851d1638249b492731b1211140394387820609cc73880131bd61bf437f8153017636b454592d30e7621dc3a782af00ce013c04b42738206004c139865301262b7c24187fb083a0e1c90f84811a690e1e37e804f0dfe311c1c38153151602b423b848119fa025c03280611b9639b46c29273264133f6027875310e61da41ff8dd926a23af2623d239070d194e13980130ca61fee24080588ca7040c71c827308fe10740098653251a37bc72480a324723602329c27309060ffc23b84811a750e1e240838684e7004c5a887fb04e6024c506923919fa1fec1398093141a1bf437f8153017602b400e8103151648e498d804f0ca6375c6da8e6900520194525c097101f013c3a7875310ee21cc39d8769101d194e3fd82730126283437e86ff02a602ec056801d02062a2c91c801316a2367c98d804f00ce025c0098b510126013c3a7875310ee21cc39d87690ca618a46d492db00520c4402d8219041d194e3a788770e76013c6de80290476016a139cc470ff6040c009932f04e648e4329819100b212146e946538ff64cbc0818c47149609ce0098dfd141a37a46fa8def1bca019c139848500b109ce11180a300262d4402786fb0dfe025c3a7875310ee21cc39d879d1b0e36fc192931903fa194c0d582729b0f088c05180131b0e02e49698da29b0f004c027932700b6378c012802d0372008c1d68dec988f1fec081801316a2311c0498a0d24722a2c67e931b1b0e283437e86ff02a602b491c801316a2013c6d58067012e1d4c4398769183e36c4314936701f936c602793511cd9307e60f8dde9b57013c7348dd71d660194277936e9b3f39d472d86291cfd311e0098c4700b2361e1ff9362988f040c3fd932f188e292e37e86ff02a602b400e923915161bec37f82751495311e1f286a70d5e17ec00987051bfa37d46f285e91b0e016423d86830712311a6c3c5e900ce004c6f482230146013c18b93189b0338ec6e94d398a8a))) (q (ReplayFast.packedGroup 6 0x121433f85f118950c261cb80590126004c34f86fd0d661a9c37f8d5106aa387c08a8dcb0236014405992af26120c2419a8da90eca00d41808877166a2cec3ad813501a9108e12186b30d4e045419a930104290d4e02c839706a6107e922824301261c141aa82a905ae107c00c93010421107e121805e875300841f0435584861acc3538865022a0cd21a9c4870026357c23e83fd1ad10cee0db81f2813f0cec70a809f1af50cee054809b1b3108b608a850e82731b648be41038a9645f205bc013016d02d63aa809680b301641ca40ad862e4c9204ac05324c5016602c80ad1bd637f41168095015a01646fe8de51bea37ac3f487070d661abc35387050bf637bc2f480b5067636fc192842308e61c5c94140b58d4e016435785fb015a37f46f28df51bd602543f487070d661c141d4847b066611cc18b842a815b016438280ad1d1a02d41f2848508f2484c9aa8e1d0cfe19bc55140b5812a0944056841f261e38940188e4300a601647468e8700c64cbc37f86fb04ea06ac74083a50bd202d46e880b30316005439288790ea21fbc04b92b3013e230a05ace4300b23a3474085e90d4e1abc2fd80131aae0254128841f1d0e1bfc37d82750fd21c1c38280b508f611cc7448111022a11140bf8d73138102b603180590dfe025437d827104ee1fa498782510d661a9c0c6835507ca121423c80ad02060cec90981391a6a3ad209cc7050cfe1c1c239813909da162c1a98325154619bc728458b8846196c6a044ed9cb20c9437e8ec31c564d642228bc2815b004c6b280131a9a014c056442b8fd2094437d842309da4c8c2158e5088471bf437d842317e113b637d85e91d46363c215c4450cb62f2a211cc0908422f221aac6ff012a1bec13a930f0fd209c413b805900c606341aa801924f50d5692980131aca02b423d83548753016437f80950df609d405a8355802635c405bc7171ad9016637f80950df609d43f480130e0e1acc35387050d6211f42398489090e01646fd8def1bd637d46a28de51bee35e405a8445067636fc28a832509de2f0202cc095090e122438287070fd211f423986ff0df609d412880130dfa1a9c35880591aae3a1c744841f1d163a0405a84450a92374428a84ef18b10166031805908fa1bec04a86ff04e209dc3f4930f24a602dc12dc6ff0df609d400c927b04e104e6382870708e61bf437f935b1bb235d42228c15070a2f0a05bc013015a359205ac01d0d661a9c358833308460432056c0131a9a35a46a58d3f057600c4222809f258a01d204ac6af0d4e1bec37f809500b204fc0c689351d0e390c72e8e8d090a18a42fd8e810f4217a409c8c4480b302b46f5848900b102b62448934812b1acc3538095067602b409f80b5016e096c7438e431d1a3744314831b07ca1bf437d8bf3090a4d521a6c21900bd096e12d8eb50e2e1214759425b8d661a9c19d83e504b60c5c1a643538a924d6c1928e5484b70d5c37e86fb0dfe2ec45dc85490c5234c476740b7816a02b435986a7012a0cec35786fb0bf602dc7438e431d023a346e885e90c524b2a05bc6a7015a1abc2fd80b5027e1acc04a833b0dfe0d5c05b8e4f1bae3ad42158325176d02de05a80ad027e1acc353809506760d5c05b86a70d5e17ec12d834d8632372212dc6fb0dfe0c946e98ddf183e162a05bc6a70d5e17ec37d86ff17722edc3148e590bce3aaa05ac0ad027e1acc3538095067639747348e3d1b9639bc19280b5090a4cfa05ace6f1a661bf435786a70df61bfc73185fb0dea2edc5f88c0906aa0d3c2a58713243502b635986a7012a0cec0568deb1bea379c2438de51b7e0c94120862b1a5e1bf435386ff0d6212246f785151bf613bc5d78bdf0e2a0d341a98d38815b025405b84870d661a9c19d80ad1d961bf435884890a2a096c05a8e871c863a047458dd109de152418d8bde816b1ac435384890a2a11f437f8357075202d49ad84ed1c9e3a74759832509de2eba05ac1a9016913b635886a70a2a1bfc9ad85491caa3a9c1928baf09da048476343a98d621a9c28a92530e0e16f405a935b075202cc7278e9d1d661c9c3f840b58dfa1bfc5d880b51caa0c946ee43a98a924d6c72a8e17075202cc19280a924c1096e35986a70676004c37e86ff1a9a350c6ab88b11a6d02de35986a7067639747348e3d1b960c942438dcb0dfa1a9c35884891cc6145473684ef0a922f7a04ac095016e04fa0cac59f19d104fe9a28240816f02540ca8747022a065404a80ad1d9602dc242847b24a604fc7438e4f1d3a1c9c75a80970ea621cc3ce937525c504fe35380950d5e3b2c0ca8747016e12142fd847b0afe02b437d86ff027e390c7408e8d0bd218a43d08c45026a49244fe413fa4a61bf437d86ff06ae1c8c12d8c310c52386405480970ea221e43b987a726be04fa391c7232511096e1ab86a70d5e17ec92986fb0dfe096c3148d2d188a21e43a880970152380c2f48e0c84b7396470c81b10152025c3a888790ee61e9c12d8277244604ec058926e816f1d3c1f284790eae1c1c2de80ad0ec23a2c72a8ecf1c2e3af405b805301524c4c69647618dfa1bec2a48e9b0ec23824746859f0c5233a23b0c6fd0dfe0d5c38b8c2b0b3e38623a7c48b091a1d3c3abd3491d0d1d3e3a78e8b1d9e0d5c3148a508e9f1a9c35785fb0a923a6c3a787a10c523a323a7c6fd0dfe) (q (ReplayFast.packedGroup 6 0x40743b080ab21da21ce232870e90e306bc180825d03b61e543d4486f91121c62436c15d067121a641e85a28deb0abc02986f490cf112c430c80b0fe1217e96e87d487170e2c131433981620902198c3310d5a0ce21c5c7ab0fce0e2a144c2ad051109ce00d827290bb0184953485b80a648ea42cc06526c1090615b824085630ac416540fb830a03ea429c06126e5213615a91a080b7013c02d45df8d82177a09dc063027507f602981fc80eb018403a426180ca098212ec06504b904f6031813c8283018c0a0407180c201c2213c067084d0fae02a83ea8403014c10041ff80a607fa101c053040503f602880fc81ff014407f410180a20402212c067084901ce0308072908f124c22543058d8a0c12268c6c309a1133e36184ce899b1b0c266426380ca098a214c0670851132e36184ca84bf019412f484590ea21b2410c875104120fe43a8844900b21fc402477d90fe1df2394c8730e511f4643987d08f2b21cc3ca475f90e61d7a390c8770e411fb643b88588fc31fb43f047cb8fda1f2a3dbc7ed0f6d1e163f68784907b20fc41e482d907e20b2411c83f1045206641f8818901720fc4054783907e1e0a419c86710a5202643388088ff3219c3fc483190ce211a396c88b0e59203e445884c8fd71fac43048018fd620ca3fdc83110bd1e5e41887968fa721743e9478d90ba1e32392c8790e491e4e43c87928e07221c38147f1910a1c0a3f7c8830e051a6e438869a8fd321bc34d472d90d21a6a00ac72d00291ca639480148e4b1c9400a47218e4200523a3c0a1009e1d1a3f2c357031a0adc1c547d580a64a723e0c0b300a249da395c1830e551ece3719204861b1b2c186463b8df618ea1b7c6ff06dd137636484dc8ac31bf42b0463f8df618fa2b1c6fd0ac5159637e85648abf1bf42af44e38d92138a26fc6c909bd136e36484da89c31b24270463d8df618f2320c6fb0c8118e637d863886171b2c185430f8d960c3a1b8c6ff06e10db637f836c8acf1bf42b34001883a00023d3c6e123911e8636591988f3b004c6b44799802635923bbc0131ab51dce0098d548ee3004c6a84769802634fa3b2c4670e1d1d860c5805121b20ab4032922885130a2412e472383061c8a3acc2770eaf4afc3aac0830af605ea3a9c07f02aa1d4606b874f895645f23a3d2d700b51cfe3d488730e7e1a7a39ccee102ba3b72395c0630162055c09d47278baa008a391c0a302ae4b5c9694715821e1bd47f947138c8a1c3a37bc8670f651bd691692d28d3f028c96940ad80c606c41ab82630f4e21e43f1818d0159162e32682a48b0f161c0ac81571ed1161e7cb815d1fcd027e18b809e848301940c68357048204ea289c5130339152e2cf90f08a2701943c6878910ba21e43d587730e5513b60c6835325da0672215c11b1fdd108e326846c883f01943c587a9033a09741d0c15504ee4afa1c3d28b1fbd0d4e0c68053064a4c22139c02103ed096e032826304be06bc13b83a1214d090613181958dee1dda04fc2bb00a60634992809f2465025e1108096827f062c18d8738813f1e7443987e4812f08947934093862e0c6480e400180b21acc353838700b21bfc000838e8123161457e40018126096c04980590d4e1acc19b83910702024400080970afe1c1c0be869f0d661bec37f8111061635cc4db899f06ea4ab4501811923c9025e1c88241266a1c1c0be80670dfa1bec0888d7313ce22ac2a48e551c2e39b46ce82b50329024635386b3066e49f493c400180b21a9c1c887070dfa1abc382817d0122121424485fb000204fc3148e3d1c0a361473181590bd2279423d842108e62702048c70700b20e440be80930d4e1acc19b8705012237846fd813f1af211f42398df70b7a167c22289bd022235ca048c05907224cd403380911c06385c7028d7b00a60ad42a48629232611f4243809f1c2a383404b8445074a1d6421282578fd62002048c05907224cd435386af04e6095c16a80910be6000432a8aa284af016435386b3066e024c383839102fa019c37e86ff06a618a48c9847d090e027c92981111ae626c412b925086a71bf471e8d8502b2089c4b5427387224cd403385491caa39b46ce8053056a05640cac09b24a1024e02c839100261c1c37e8d451a8e3534049930f0fd248dc6a5817d1a7e107c16782d3043a05644b58975116219542448d708127004c6a680531a8a01641c88d4703060c440338d51056a0d4c0498001032a11ec24282731abe025c2c392e2832b016400080131a9a0e4437e86af0d4e1bec458819508f2357c2fd8798832b004c6b68d470e0e1bf437d8d690b7a065220fc0590722004c6a38d450e0e1c1437d817d1a7e107c0ac88b108f635a4239844513850d4e0098d451a8e060c1a9441f8026351c12087070dfa1bec0be8d3f02b2279a1aac8770ee10d4e0098d4d1aa20ad431480931ae10c260aa925081f702bc07d4205803e005c1ef40598faa0162048c6fb012102de01e85128127019c02980130df61bfc23e8273012e1d4c439879d012608140d581b104ea3542049c013090e179c6af4059816e0164049813f090e37bc23e83fd1bed02de02c8397016e0e54009841f1aad02de1ca8059072e0d4c049818d061202dc12183550e0a108c92082a88847090c21182d6816f0d5c00986af0d4e1c1437d86ff1aca35c405b862908f6) (ReplayFast.packedGroup 6 0x60c05381b100ca30941448277126b010449a4c258446220c0c180a703620194029872305123fac13b804300fe307e0aa9246982b029c11087611e16010c0d88065051209dc0c18935926a2f0256fcadf0fa9100e11b81b30806060c5e0c053248d100e11b81b302aa4afc13b822108052eee94d8bb986361f020dac28103692ede16e835a9763179c7e241b3a0a206cc86b4baf856a06c40298025005a446c231808316a309dc9434a51880a11e488f496b82ee119404047bf84ee1efa458c3ad07b521fe01083dc8ea706ec0f947518d8e1c3a39fc59d09d6067c97680fc8d3717942f39127090e447a329c7e10d35103e13b88748807029c4b540158ca6005211bc1b3044208da189c277010508de0d981b1055a08dc05184030626103c7cb4313880608dc05181b303620ab4189810f1546103e13e802710fd0c4e2018237014606cc0d88053055a0194273840f04f609f46c88f69016200a434f873b0e7a4b549358e990e4207640fe8e0704c6172c18e8313247a04bc3a8440f83620ab412e87a925aa1cfa201c40f046e06cc3a984e7202202e444190790086044c84d840304ee01fc0bb888320f2010c2739011080609dc0418e11002610543b290988807028c0d88053055a019412e87a90f5a4b746d081fd031e100c188909d2126141c0864195827606541314753881e08dc44190790086383c0d981b100a60ab40328fe701621a7c014873b0e7a49ac74c872103b207f4703825d04c6172c36e827704f60d643a948758eaa01fa207c237081e06ca3a7c1bb03ed103e051840f251609dc458440f881e010c0d882ad0e9e1e6c56c918d0e86097434f8a5104ee020c27384631fb2400408b88748e9f103c02181b100a60ab403281fd1c0e1b7427383130e7e1cec39e8e9903b2097413b827b00fe020c0aa817516a202c401480d50e42035c362874e96a3004c6d98fd9022e400c20a876520011cfe34f873f022e3f6259ac46320011cfe34f9003082a100c80084791ffd103e44181b100a60ab403284e7202e045c08790c90e7e3fac13b827b01621a7c014873b0e7a1c8493581d903fa381c36e83130b962cd4022840f21792cd6716875294a3028c34f805b005a3fea3a7c5cb0e9d21d620a90028e7f028c0d882ad0eba097439f8fea8547217c3d44237836608dc04e82a31f2e3b74161c11515450a8e11b80ab03660ab4151909910ea213470382c30f461fac330847d213d21d62f3887388f2424a151c1b314a221d40558f430346010c6b1879900fe0204151887290eb21d45258ee090eb21d47854a51823600e405581b314a204545458b3502ea28341518b4388ce020a506c4e714192cd608a8a8b00720204597c46509ce1eea545c4e72069294608a84e7202e21d47ec474d8c8e0a9211bc1b303620ab411b8a8b1f2e3c0c13e825d0f5a1d345448f970b0e29447f34a8b8362014c156806515163b7413e825d0f5a1d34597810f1dda062c6d04b2f9dba1ce45288ee09517046c5454adf8f3e1f4c1a24a8b822a2a8c13e8a8a9547139c7ba4a8b83620ab412e87ad0e9a139c7ec8f75005e05740384a51805e01c211bc1b3046e29447818a898222279a528c11b1497043c2738eec846f06cc11b8f0300721d5c0d88053055a019413b884d04ba1eb46d0818f213a12142f3909293cf139c8084237836608dc77088751e1625ac13b925a92d706c40328288846f06cc01c823704ee4afc0418175022a0484273896b206e1bcc4f38a0d9baa375c38749e78c8a192437c8d28936f465c2ef496b8cea19c481a847d2071230e00e80c3061607da3ddcdd71baa1d9481a44e786360b1e3ea8adb0f8108de0d981b1055a213412e87a9231a4b743dd81fd058e0c6c33a85e7022a40d423c9030845704547ec41b3836608ac11b4315a4621f02115c21904564aa485341b3862a41fc05381b31e2a139c05381830ec2429c02188b104ee230c49ac15500fd230e027924691630ab403282c505121ef40038878910b060c0ab80290e8d21761d683de8f7f1eb412e475d835e00ac43f41b3862a41fc05381b309cf3ea40ac827d055a019442e800705110c7e32382a6836b00c40d780710eba09720d9d07f0306392c45880cd023e0444877901d036609dc95f8155110906ce05980a70ec2060c1568065058a0a243de87bb0f7e06cc0da929b0fa246343c6924301fa097c0d0831f09ce0d44290872d06921f0c18248b1a0fe00e40538183055a3fbc0ab819d0f1e1ccc3ac82c4910b0144923476180ca09e40d78288862b1d847d4827d013a0c5411b811b1fde0574058802f00e21d243af929b022a40743e0833d01a90c567d4809d04fa0ab418a8fef02ba00bc42e43159f52027413e8e4b055a046c78a8027021e047402d901d21de1cec0c580b3110a48c474c8315063e03f412f825d09ce0d440da917c846f08dc78a48ab91161c3a1d9c3b307621aea445c043054611ac041488580b609643e047618ec23c5411b87611e2a028c44190a70086222c7f781730102221408e805b21de00b420a90e308c643b2445d0a7014600a402d81a31109221e235870e910b1d0c3998043055a01fc13b82c49107028c156802b04f206bc43fc25d0f5221e696a805a8ec308e40d1876090ef13042b24875855a09e401a88708ec3393c7268039257e020413b81150c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c02d874125aa1e340cf923d057243cc23e84890a9643b212dc5770e1d00160ee873b00b60014003824083bb0d5c15b83551d32103c007826282630284027806302aa055c95b8fef214e01040d7802b00fe020402d82770e761cf474c879304c2077409a81310e420a847278e4d059e1c3c2bb856d08d229a41e390e283bf025c12990d720a20f0c12d8f1503be05cc7f780b10052090420781af0eea429c96a8043053a016c04180a521da118c20890e2881f0d5c0c6813a8787025c12990d720a205540ef825b872243720efcf15256e429c0158e4f1c9a0adc1ab825b0f524b5402d80a521da077c7f7928b008225ac150870e83bf096c3d48795005606bc058830110e221640ef8277078601fc02290e284a7025c1298233081d163615b835708290e8614f863f0d6e06f418581f484a7414486b83a120fe094c7d48097081e026c0ac818300620a04289c0710e9613ae3c6819c84a7025c82890d7074241fc0c18e4f1c9a00e43c490a7035e094c04680a921da11ec87885130222047c4b5901d21de02cc27580fd0ece463412e82770eca020a289ce4d1c9e1e2485380391fde00d43ac887084a739347278789214e060c2c68513057243cc1298fef0222047c80e90ef01661cfc3b74253835e02c401a830104461d6c3b183550f2e1cac12981da8f1300e412292b70d3f0a7416b80830c924612289c58d0d3e3fbc088851320391a7e0d780390306392c05880350602088c0ca88710eb61d8c0ec835104ee48c41aa87970f12020c09e81df033e47b48e091650bba03f4871901d08c6046487685a121dd16360c1806302aa055c95f92b71fde09dc8538111023e06bc80e90ef0d3e0ae4879858d0edf1224878458d8166060c275859d01fa1d9c3b7918d1002098409a858c8d3f014494345138306018c028925088571eac08887e701261f9220ac1830a250e8604b839107410b1601782c4881f02dc85343a1a1ae414404b90dd06ae0e847d4840f214e091408a833101260dc451a440f835e21b421543a1a0a243740c690d706ae025c08a811b203a024c7f780b324860e843b390a724ce4adc0aa813a874306bc15b80b1006a09041d08870836719bc70386610fd61e8a04bc1b320b2018c87c90d9056a014c2078f27012e139c811869f2106060c05084151f721ef60139268882b02840c18063056a014c20a911f244a1cec02d8baf07fe448220ac0a10306018c15a8053082a44845d79268882b02840c18063056a014c4428ff71b4202e456c87d506221054086850122451d8605c810c8d3f43e427390230d3e029452891208d3f06c403182b500a61a7c7dc802700b61cec39e8e99258e076412e8281021e42cc7fb80b102ba1c8406b8073073a131422083c522361c8e02583da8d3f06c415a80530d3e1c8c8928489090a449c2f4911e8e47018c0c79311244a463439d825d00b609dc014928b1fed1a7e15a884d1c0e09dc56c928b0e863fdc34dc02900b5103e0d990d9044e06cc34f908321b243e482c84e720461c8c04d8fb9022200e487c869b081e2132391d0d920b2139c81190830306018c0888ff702ae0ad438ac05324a11bd60cf8073258e1e2234fc1b321b21a7c10c821d255242ca34fc1b321f2436482c84e7022a408a162c28110e1088e01a830101a908861d983de836706cc111822120aa1a7c84081830dea3c8c1628fb10627009c0ac8746858b0abc11080a7030604fc81087231fe60c4c886885f05890c4e20a8113221d0b16053871502aa06743a3878f005a1ccc88082c508c60c4a38ac07f010209dc23182c522021ef401688788deb420437a905488af115c1ad46f5855e088437a8bb92042060c053806300a604447f9815724a11bd60c180a70eda48c43998787058a067413b815502b24afc7d8469f8366088c1109055055e1a7c0518f2305121d842f285e72226121c883469f844606cc157905504421bd4791813f20421c540c791110912444c0878ff30d3e1cec3f682af10ea1984339847b221921d62f48485220d217e0318053004a0104021804500b63fcc85591010e7a02c40d6830103b21e4c39280d9078e077a38ac2af044204fc810806300a61c523a4c07101aa1d7c3a4476186361f0456d82028deb06cc1119055055e1bd43b0818b05111d8608d8ff30162018c029923d2536490c14446f586360a2608a9020844706cc0d8822304fa027403282210511088e0d9822304423e140d8806510be065c05387610512412c13b80430dea061480688831df221d46f98df500fe020c0bb89350eca419a49ac113184921d611081b1014e019414482770ec2412c021819710e9220e0888065051209dc95f87612096010c3aa46f5814e08840d88065051209dc4418ef90dea24d47ef46f5814e1bd2441c2210362029c032828904ee014c60f92be90bf06cc11182211f0a06c4157904311064a2c13b810f04ba40343d4831b10bd220e1118f85208606cc1108bc11df2220c825804303620abc7ef869f0e7649ac74c87d504ba0c6c13b900d00fe020c60a9067022e309620a9068982b05d46f98df50ec92f0611b8221007206c4157831b0faa1e6c8c6825d04ee496211bc1152019088e0d98237044608845518bc11dba1c8c7b4811308323f325e0c2211546060c0cb8bc1080704442c34223846e06cc2018c150446) (q (ReplayFast.packedGroup 6 0x416c15a81b1044a0c5c3ea879b15b246343a1825d00b609dc0148386800b024c05a8225012602d415a81b100ca014c04b8005013e063411881b51f7a009c02d873b0e7a3a6496381d904c6097409781370502043c0398721216e3fe4220839d01ae13141e28723225906d60c68e8304620ad40d8806500a60b0403481b525163fe4058802900b61cec39e926b1d321c840ec87d51c0e098c12e85cb0dba0d641a8812f01ae12ac39687af04460a420bac1750e1d027e04b80b50126027c00241b38c8a18fa06cc02924d1027e06c81b3013e3ef4189908483670ad41299085110a3fe40da81b284a70ad40d8806500a60ada06cc2b500ca014c06c809f0f7a3ef206cc2b50362014c129838b013e036485b928b04ee1d721c5c1a3256d0366187809f1ff242dc058802906024c9c39e8741022e06a40ec87d3226a28a406c85270691094e03282cf2516368491e87ad25aa098c02d835700523fe2002c2b503620e2c8128357000a098c0aa87a925aa4c9c02d9017004e094a1c5c2b5027d094e95b8f74836b09dc14e875d216d06ce7428013008201fc041815502ee1d1c387802d08d644b2049c0b5012e024c0da8ef908060e2c80682530722410c0c4906b056a122423d906d20ce17940d94253856a06c40298391208604447ef841f02aa057c1298f8487170e2c201c21d016e412a1c5c38b030a0e44821438b856a0194029831b25bd06d60da83911e06060c1c58edd02b2107a1c5c183056a06c40328053083e2d440ee4309844e139a0dac2b5061201a41c8838b080606d4113869f20f2060c234469f848a00f4088817912e60e8416b86430cca18f2234c41f20f1100e034840287170e4415a838b036a089c05b841589ce405a1c5c06902b2161c808803b08d10c261c8838b07220c247cb81830806107a184c2b50362019402984150e72060c1848252882b0ad420a8183031e4274244847b090a427c84c90930bd206ca20ac039056a06c4032805304a636840aa87ad083e097413b80830af62a240bd438b87162a8c10e80b71f410e2e1c584150d3e37546eb87890a951ce67088e130f121c5610e90788d3f0ad40328053177648f22a5c21d202d10561c5841509ce404420fc2b500ca1c5220ac38b056a06c4029815504a50e2e0c1818b2021094e0328b51257d024e05a809320b63be41299043030e10547c2841f201a152c18b819d07161e2a2a5c15f02223f7a20fc2532086061c15a806500a60c9420f8fdf24be03ea20fc32504a6410c0c3811f20d2089c3ea879f23361e343e98101034214841a3441584a6410c0c382b503620c5c20f838ba5ba0e2a0c8c237062e05cc7ef8191015e490c3b68ad90717089c3ea4253846e0c940c8825304c3046c7ef4253856a019402980af24c1025615a81b1256e4afc8258277043a097418b82a2812702d415a81b100ca014c04b809304a608c41308415056a06d404a80b7216d02560d8886d012a0e2a130c069056a06c40ac85871e0642141ab82630f524a6c1a981112021094e0d8858d04a63ca4436809504c1094e15a81b504a642dc01e854a84a706c4436809504a5163603482b5036205742758f290e720d5c13187a925360d4c0878eec89d713ac08d8ff889d70ad40d8835704c61ea494d835304a7045408d8fd8812702d415a81b100ca014c1298093046210542758fbd0b1a3e5a275c0b50e7e0444118869f210a00e415a81b109d61d6412e44eb89d61eaa39fc69f007211a4812469f8362090404a80b107170e2c088858d1fcd0e2e2c690108127094c05a81b101263ca4120809501620986776810f1dc1024e12980b501263ef404a82608127094c05a809302e608ac1c58499056a0194029818b2479152e2348499822a4092234c34d09cd0e2e94d811504bd08ae0d88241012a02c41154253816a0ad40d8806500a60e2c1188253082b3ca415bc357056d094e15a81b104a6055415a81b1257e09dc12e87a92536105484281571ff2044412f441582aa4afc13b803900be06c415a825d0f524b7410c840f862e1f521c5c155016a0ad40d8806500a6024c7948357031a0ade92a8262812702d415a81b1012e024c7de835704c61ea494d835304c304547ba4093856a06c495b92bf04ee09743d4929b25ba045412f83530126405c10e87d484bf2ee481242539f7a161c1ab82630f524a6c1a981111ee908c60c68183210907760aa92bf00fe3c0c02081571dc104c61ab818d062e0e2a05ac09720a2094c78a81311f5202d4118907f03060774013823d0e8d08c604b83910169077e33e870e83bb05641c8907e816b094c78a81311f52026486b905121ba0adc1ab8231016a105483f40b584a63c5486b90dd056e04c47d48099046206d4853802720a2077400282190e8a01cc038827704be3fbc0c6804f00c602d43f381de84bf07743ad80b110da035406b81ab05f20f240f7804b21c508c682890d704a63c540988fa90132009c130805b0462429c8288fa902ba3fbc023821902b241fc86b90dd06ae0adc0ef87e3231a098c12f81ab0931098686e818d056e026402780632459077e3f2810f012504c61298f151c9e393404b8131043208c485392b700861a7a098c09704a63c548288e4f21ae39340ef907f02620984015802d0052429c8718fef256e0f0e44581770e1d09860508183009e) (ReplayFast.packedGroup 6 0x3c05a8225000a003c0528013011a02d404b8093012a00a40fc80d9008642dc43882770346027a06cce85011a07740ba92b700fe04ec85b409f9d0a004c04284650ec902560d8813f1ff1024e0d8813f2265003e002808b016a025c0078ef901263e1404d9043044e09840c8831b046d024e6f98df50072024c08d9043015209048334093812a416c01c8391069a37d46f9878920963f7c01a808d10e209dc049409581b202547c2809b0236410a04ac0d9013e410c0549067012a05dc6f98df5007608aa0c8c7d50f3e466c08a900d015e490a06ccfdf016e412c18b8301043a2b7a04fc1910129003e00280b5012e003c113809f0446036476e809b14963c0a06cc2270236044406c425d8966136a111c09f0446089c6b187990082139c776810f1e0602a47a1824192d608ae0ee870e844701041a68111072201044f380a9151625ac50681dd85422d0a04fc09f03ba3b7404d83911e0507760d880890116023402983910b0e08ac058819506b20d4411380d90d3e077404d8d911f4200d40da875b06aa49ac390813d0faa381c25886dd0b9645f20eecf97058a41e206ccaa30136279a04fc1b10116023404f8d611dc202c41c880d91e060654054835906a23d0c113847d08f611e47a38f451e7217a4703879b0f46499c3fb813d0b12151c38883eb074e45f2098c845015b20a42a6409f872249f4049c0390ead003e00280b5001e024c056825d013e3b7404d8f02815b003c05a81b1000a023405681311e5102b6020809f069a139c0889024813f06c404683570856098a049c00f016a0014046811b021e027a007c0b503620014044808d012e003c04981dd048202b47fc9085016202a489980b7216e087401c81b100a600d4438822304ee1d6c041872108c644b423c839f2261090611580b1048209767de809b210908ae7f3809b1ed1077605a81b1012e0014046800f03ba024a0fcc1b1027d0776115822709ce1262049cf2906723b82007c155001e024c2c392b703ba055c38a41dd843a3faa049c00f02aa163404981dd022a3b720eed2b7022a087478540938362027c04981b1256e4afc13b825d0f524a6c12f83530a95024e7de80931ee9027e0d88f291dda024e1ab835305ca098a007c15503ba024c2c6800f256e0b0a049c1b1027e027a007c1dd02aa16340078115012507760d88f29027f0d5c18b82a304c5024e20a8093154600d495f813b84ee21c206ccee102ae3c0a04fcff902ae4212049cf291dda0c94163400f89d63b82002c005012e02d4049800f013e3fcc82a822501b23ec4013805b0e7648c45dc9021021e42040c1831281b304ec04f8ff3044a41547348e6701b205cc0bb9081027e4c9c02d90ab005a22ac880413f8306018c029874125aa1e340cf923d057a444c23e8489221a167c888413b813e3fcc112905502aa03647d8802702b2016c840873b2462043c1c340d9813e3fcc11290551cd2399c42f92b700fe02048558277054206b401593270e761cf491887931772076c81082f90172096c07a409fa0aa08941c888852101003e049800520aa02d404b90fd0576089418b809f027e40840c68e65058203647f981dd1f62009c02d873b0e7a0d5493592c703fa003c0fc807102760d3c8bc41f982b2043c84041dd8576089418b809f21560a7495b928b02aa42043a3819d000e1e2c96e81fc81b30aec112818d00c6014c06c409f835a4c9c0fc81fc8127001405a80971e46024c04f8f2303ba0e0a1c3cbb920410e0e82a8fb1072242040c18159033a1e2c3af929b17724084088869f1fe606d485541dd83ba4904791425385ce42820eecf23007241541c882cf2102077495f8083030606742bd878b02f64a6c5dc81112041024e04b80051e4602d4049809f843a094a049c005012e3c8c05a809f01250ade01e8245022a046c19883a11481024e04b8005016a415487e8093215609147d88317056e42040ac84ed0d3e408215bc1a3022a046c1988ff302ba259204fc09f1e45094e05b90aa836b02c4111409fa1fa415404990ab07160e5a049c317057606b40fe879f23361f4c1a9834520420c040888ff2800b02d404b8093000a027c0da8f85044a009c6f88381056a06c402d873b24d63a643ea826304ba0ddc17087f2836b089404f8df3002606d4129873b264e016c825802d00524adc82e83c31fbd094e15a926b1c0e0e44821818920d61224242906d0bd241920dac1370e764c9c02d904b004a00b414e808320ba118c20b9066826f0ad40da409f813e0e440c78183213a11ec242909907fe424a04fc225013e04da118c7c5060904de15a81370e7606d60298065244904de02d8027025f101420b8fc508f23f2a04fc391056a014c032922d044a4c9c009805b004a00b4014809f025e4adc14e808305ae15ec324870f0d9607c2097c2b5036201940299079083e05546d087bf00fd027e04f92b7053a0554041857b025e106420b8137083e044c84d4137856a04fc3dd412f9ff6105c59a409fa0f2107c0aa82cf00fd00160498005012e02d404f905b044a3e14013805b0e7649ac207409fa0b6027c1128187208604bc39d932700b6412c01492b702e63f7a097c2b5036249ac74c87d50706098a04fd05b013e410c11282b503620c5c3ea879b0f3e2b648c6878d0e8609740ce805b04ee0554012807e813f))) (q (ReplayFast.packedGroup 6 0x1b0c3df91ad099e249c25487bd12651c461f181f908b2246c388837f01ce22a23c4c7bf0f511c461e0841512a61c4428d879a8e230f8c06685cb8d86172a318c6c30a4a172e3df84d088b301241e080cd09b20f54388894508b22384071802305d61dbc3d78631101e1bec2e5476f80c2019414781cb214118c620a89530d8e1ebc407863088b3018403281d7051e1ec48d9883f060a1a5c2ef444d892211320fcc3e31216116426c83c1082a254c363806700c21144401880d101e1e143db894504c6253c37d81f909330334031806100ca1c440b2828f1152075c24c476380920f72388c37f06f622a424cc0f311c111668d483e38ede116424c87110c9a0f661ec801b07c51c4624c876f12361eac49e8525064a10544a986c700c21c443dd87e28e231dbc48d87ab127a1494192871089331dbc48d87890ede246c3d5893d08b21494192841512a61b1c03080651d2e3f04882829b0e1d11663b7891b0f5624f42928325082a254c363806700c201944a283cd08b23a5c89f8fc1220a1c3c033806108ba18d4485894f091e1136226849904c511663b7891b0f5624f4292806700c21d8c3ee804b07c611642358fcc8ec725143b7891b0f5624f446685250fca075c3b147e580ce01847d287bb21911f763b7891b0f5624f42928325082a254c363806100961f74388845b0fc7366c3874711882a254c36380670e211f763b7891b0f5624f4292806700c20f6c1d780831f991eee022845b075e0f6a3d5c76f12360c9420a89530d8e018c03387ab03de24cc37e87bb0e1d1efe40c87f08f7b10b404b47bb8ede246c192806700c61eac0f789330d86018415b890b079211444038815235a249c2c7809708ee16e215bc64d056e233441987ad8e861fba3d5c76f12361e563c48829102a10543d48952864b10544a98795127a0c942b98829121620541e487a88f2b10544a9806300ce01843ca81ef126615b4485848f0792113440388150f5346b43cdc9270f2f1b8c8e4479580ce018441588090f2a24cc2b6890b091e0f2422647959052205429284a909961e261e689448edf018c03380610eca24cc3b785770ae2242c49e8781891e103c415877b9012113a3b7c4dd0d5610548e489528edb160c2d247658ad612d426e4763861e23823aec91b07a211422aac5890aa91d6e25a84e08eb324cc3abc6fd0e1d1d2e37d870e8e8b0ba4186474386f60ddc47088f90e7f0ba4185473982121bac28a472b8dd60cd2394c2d50d011c8e25984de8e431fbc38ac8330c651c46758870e8d3f12cc26e4653901e1eba318c2b70e1d172e131894e8b1b1bac084833487170dfc1bd838a8a971b2c387454784ce0dca276c6550c6113ae0d3839689cf15b421a855e896315bc20f4499901e200a234c8130b0a119641b85a288571bac08485310a1d107e0a38560882b185c4a2440f8b0615421abc06300ce129425a8356880712a41f3c829078b205426643c385aa0e6a1d3c7850e050e7e0f38252871722a407388e0870f203c8f64383896a157a111c22308a10d66351870e86af154c499435581d213721a9c6f70fb90d460688164869f1edc147434d80ce0184248844e864b018c03385690ae20c9219cc2d307350c9649981ef12350c76169839886274b443bd42e584ce18ea163d1ed05ba4b441b042c584ce0db2161c2d30d050aee16e8360856f1914151c94f04c62512144c06700c2097a131c06700ca0872130c2cf0729097e249844e84830b040cb8398846f16049838827045720dc3b585a484470f444a2421f80ce01943218945129e08762e3863283fb075c47041f9919a191c38741ef8952154a0eec369071d076e404878083b3019c91241b58ada15920d8c18b031e06348134191805e014404d819101f6065691887448323057c03841758b9e18e209fc575030104ee09d8f0301323e5a09dc0a101363b72097c039010103662ca84bb0abd02d6060814a813f031c174814a812f12ec2b4858f0abd024e08684fd025502360a5814f0192157a045c5d70e4d00a62bb9200802715e4387400f87720edc35d4005800a003c0098f23014a443423c8405220d004e00780050112022c04680b5012e004c84080290152443404d8fb11cce00e40ee8e69012500a684090551cca014c7f980b70162055c85581ad006a06d4180875b0ec60d5493587210f2e1cac09e84b1043a06b40fe81ff0b96076c1708377062e0c74329835a8027046c05a8227012e0e44007905500263ec47f9815d005e001404680b5012e0a2487e80b1064a0d4c3b3876d03b22b6406a81fd05f206ac0d690ab048a00f415b81ee8027046c04b80b5001e089c82a8e691cce3fcc3c490ab006a0c040098155036a1d6c9188bb90511004e0d68115257e408413b8bb903b61e5c3b6400f800a003c05280130052419a049c96b0e1d00a623c840520c9004e002800f013204bc002800f014a028400980b5012e00a40208225012638441209098812701040b9810f01022cbc5454029800a003c05a80970126089405280a103620224046805307223f9c84c80b1005211f423c909f212617a4703884d0f3609dc392839f2586422a04ac3b307b5024e002800f014a028405a81b10112022c0468053012e024c8428fe721320d5c058802904c606543d4815525ba1ca495b9079043e381c1f388728127) (q (ReplayFast.packedGroup 6 0x10042068f2c9b83104420c913a91071bac441485b8c961c3a10dc21b10b536fe00087989b7b3d0c2238ede9b73105c20c91509b6b0fe47984db38d6a1aa428845f98bf21aa42fa4db18aee1a7a6d6c6cf0e3136ae21a86389b5315b42a54da5832e478a6d1c4a70995367e38e886990d2224a6cec56f028e05ea6cdc56f0e1d366625391e70b46207441a4d938032083a42dc2af10b53646177836e9b1f15bc0c04d89835a361e15e81fe9b0b19a42e785f09b0306fc14b826f0c860b5a6bfc18724a104f6058815d027915662ac81529af7070c10747ff884e19843fd87fe828315240a04d79852a35d60df826e9ae715b421680d895132a243304d718d9646226b6c17d25f604fa6b4c7ef106618b26b2c8331055358620e862c9abf0b8409a91bc9ab71bfc3874d5582121bac6aa4d578aea16f26aac4bb0abe11fc28a4d4d8b06353434a86911aa318b445987189a9b160c3f18d3a898f1a5426385de9a870dfc6a14d4b8e1a351e0be817b0082020a6a2c80b1091350e0378d418fde20242294d3f8dd6142a69dc5830a9934e629d87649a6f01140434d3586fe1cd2699c11b073534c636e85c922f934be36182e1183d34b60e9901506364292695c5c50d8245f267eccfd1eee110c7b94cfd888a111c8164c4ba04e0c6c86f4c47892647a2622c48f0b4530fe29f91c88a6714cc3cb4c3185aa483a617c1a9072d30ae8b6871a984b1afc60fc385126930563f48bc19032132a5ddc8190fd12ebe210916496a30b543434b438ca21c6a59ac6630d012cbe1e684ca92670de409a89330e052b6e41887c6954703340bf4a8b8ae214b434f4a898ff63682528cfe302b23d6a525c7030f0a059251ac1a702f92836210854c93cf12a4266496ba36e13324a9c7cb10352546013805a929f15fc2a74945870e18ba49ec8890e3524d61bb845692671f848f74927816e0e6a48dc5830a9d242e0d1839691f3211444748e1858219da1e2c3c511011efe3df84ca919b06fc10848ab847e0cea454c1b7047e0842445ca6d0796295a442c68f0d2a13c2441c109096621e628784850a21115e12a8456838b07140e386ba90ef1aec0e383728b4303ac187459b90ee166c2d0909090ef451c2cf908e90eb0a5404148738daa1c6a20fc4bb083d21c62e385de90db11142218f6480e34c2c038485f8c8a18ea42cc0c702a521360258022835f06bc14093029003174437486ba8fe719cc16547ed818204323f5c36904d5076e1bf806f08a6076c0b247e78c5e1f961c0825106d91f8e4168893105620cc32a862d0fbb1a3c38c47bd8542020a3ddc38d05de0db23d6c57b00fa06023d5c7ab0f5a28cc3d7c61517411eb630f861114551eae5d68a310c322e7a3d4c1a30f370e3c1cb476b87021daa3cac53d0df11e260d487818ae211623aec47b0b811d662c291e68457105428c85850e860e04409822a8e87129c28c84cc8e2314fc37c4415894e105229cc51909b3161497e84998b4a113641e8892882b146497e84cd07c72054447438b81ce0c2a1abc0ef06150c96356830a856f15c438742a38ae2136a10fc4bb0ac107e605d814a81c303840fc885481c303840fcc1f9107a208c40c841512a6145c151893d0a7a14dc10f891a8547105429f895284470e0497e421f924e161425391ad043e168a070c22301c20adc3f840e181c20a8a15bc6c11289038607088a906fe0df41bc88cd11c223e41748267061642841b9804703ca02ec011814d0baa10f431f422381c222a44a286c104c6253c3f8864706fe2332070c0e103f1087e28b821e81c30384499841512a6088c29f893c8447145c20a895300c6019c2c1840f1052209c40a8821106e168c29e85371236249c25491ad043f1b5c1fb84f081c310544a986c70dfa15bc387894504462544033806501c2191c326894f121613b40b9c85510160d32070c21f0ade23340b9837b06ee238447c80e101e2051c17487a106e606e48d3863510ee008a0b9c6c122ee233410f806300c20194147828d0396075c16088e121420e6c3d082eb02e605a41358f7e8447087c2b786fd0649087e2b786fd082a254c363822312a21c3c325821f119a251441987430d821fba111c56f0dfa10544a986c70e1e0d5c111893d0512251448586c1056d088e1ab841512a6019c030838b12361b0c15b822312150e2e29c876486af019c03288031012203c276894f128a191c36087ad11990c9620a89530d8e019c030870f0c96087c32488cd128a215c42a890b0f0a1edc40584990eb907f6321870e83f3018c033806106ae24f40fc8325123615dc2b5890b0f0224ca0fcc1f9082a254c26c8357127a07f446681f9082a254c36387110a4a24cc37e870f0c9a192c48584a3128a25441e58491228107f60fe838b07c50d5e3ac844d119a0d5c1bf88a90edf069c22cc5c108f616ea226c9450eb210544a986c700ce018422c870f0c9a192c323890b12a2253c1e5844c86af1d640fec1f9082a254c4a286c103fa246c1e6878883fb018403284db0d720d5c41586f70ede07f414747598ae20c9448d44d99236136c35591c888b3105490a895283f307e43ac891b07c6136422c88cd0c9a10544a986c7242a1c3a3acc1f908b223343268325082a254c36387590e23018c033879503dd11661f180cd078207e422c891b0e2223841bd8631127a) (ReplayFast.packedGroup 6 0x136a0cfc1f1048a1a12047c8e302e617d414d8d75090611fc03380650bf2038448780898b9218ca001c8e302e60d3c3eb829b0f2e194c220808300820214949870d00c6019c001837b1c96232441d8263118a2154416855303de129427088be800711040418043007202140aa86c50112000c047806300ce01840328929222241548558f2302d6225c840805b0e821e340cf859f0ef520ee0a385628faf238c0b9834f0ca6110438685f52526021404180190036010c3eb843f08ee09bc4868e4b107524363868147115b158435c83729077194c386806300ca20ec4569047216242b40b585bd20ea167c49d83d1122d22b645683c9123122b60eb8e48912f07540e888c89077018c033806100ca11448298803101a051c96887b7057638fa2fac7970537194c033806100ca0a6c1bd85f48577018c03282ba8faf006c020875b087d0d3e0b988e30ca6019c030806510760d3c14d85f5921a251a1a7c8e302e620ec362806100ca12042fa889703961c0c1a787d6912f019403390ab00c23ec43628653112e110449f8087008222b249fc06700ca018c82a80611f6205b4456c3011fe517d647186c502e620ec44b8481115a24fc4ab806100ce35d46e886791fa209bc2f281c701c212142fa4957891211ec342493f8ca624a622089258106247600c826e919f172439048bb8bd217ec07048ad8d8a194c41d88970882193a44bc64b12920e1c131483b86f60a6c3ebc65300ce01843cb8e1711911e5e329806700c2192c1a6ce1712910a6e4ab864b119d05ce47186530e1a018c033806502e624942bf834d0f2e154449b88ad100620248b6883b11760dec44b8e43119e051c3eb893f0926169c0cb817d0536120482a47d78afe1c342c781a7125205f436b82a10e3a0e043eb48bb9c5e22b245cc4930b4522b60b9806300ce194c362870d00c20a24227893f091a24742e08197034e225c45687030f0a058a3cbc1730ca61c34031806700c220ac41788090f0a0a24227893f091a24742e08197034e225c0b188ac869b2494471834d0c8e15fc0b9870d00c6019c1ba837b112e22ec6f38803101245b48e0883b0aa223140a38797117e12d42b286350f760dc445c88c1870247723cbc1731c5a194c2208e2b1c9a24fc24985a30a32149c460879711a539360d38d4a9bcf05cc71686470ca6019c03084511bce39261e888be869b238c362886111c60d343294de780ce0184329844f091a11441e08173051224fc323870d00c6019429d85c109c60a8c94584b51bce3e1431a8f7e9c8720247264e2f9012392248ec1730ca614ec717891c9c4314ec2dc492591c605cc3298925127e0a244038803101220548b691c11c8639347288e211c9e1c340a3841f0ac2158c35c836f06e60e0431a92fd12513886386806300ce191c710891d07a207bc49b8147083e158449484a50a32132a728c1730ca60a244048e4d1c86200c8e0870d00c6019c70c8e4f0c8e103c49b4e4f9c9e0dec7244e4f80c6019c20788c49c9b393c726864711f9393e36283750fdd39367248e4b86ea0dec45d4e498d8a1fba721c1730d8a225c3f74e3f80c2019447b8e25117538f61608398912f0df41bd88ad0c8e225a71dc37d06f6225a492c8e30e1a249471cc1a90b7538ce1bd8e2583ae0a3a492c1730ca614ec7128e2b124938be033806109220f242278807102a46b429a8928924b019c03084910792113c4038815235a14d44924e2d9c422322715c5170ca61b14033806107a211444038809107e205426884cb098e0c0c3f74e258ca61c34031806700c2019448e8647117e24641bd81d7051e1ed43c1880b089e12342de8197034e058c44f4e218c8e251a49fc65300ce0184032893f0c8e231c49d8e1f86f624360eb828f1c2a1ed20b9c90d02e6194a70ec1a71aad38660a38dec921f1b141c3477b8ef61fba484d1770519194e32986c5121219343248645119225244a3837b070e2436033806509d9194e03080650c26386432986490c8a255c46888bd84c6075c1bd834f10ad194e70c806100ca243c45e864303ae0dec486828f0ca6098a70cc64b0c9a243a709c2ef066523960cb82c10735238e03380611c262394321864911c6235c46f8e1784c6215470ac80b07961142709c8df0bfa184407091c511d1084e0db82129c231adc2fb45a9832e16a2707c2e906dd383611f88649c131d84095496b808e03d227ac4a709ea14744b54e0787a221c227ac51d094e13d2702c37d06fe2b0a701c6131be9380637586e907e937f630986070c3a346a6dccdb9234537ee1b98293234d36e62028db89bef034420a4df58c4218745504df1996a0f446404071804e01c22acc0c90ab137be0dc81f29bdb12d42b04deb8ba6008a6f4c373071d01c604c807100b5379e0b4916a92c7028402d44338c8a1754219863892c325844b1897903aa261a4b1c1d103a6266a4b0c96112de075c4b1485b8aea216a6f2c1b7042d378e022807e9bc30b6c8be4d878bd2361a6efc57b030137762bb84e09bb31a8c34e85149baf12a4265421b835a086a6ead1e10b55374e2d8870e8a27026c2894dd180c2019c7d44193832613bc07e4dcd8822105c89c4dcb88223a3a15ac2bd056a442a3bac15f013601ca06bc02f02ba035a3afc75f0ee937266da8f2d08123cea6dac3fd1b6901d614280749b8b)))) (q (q (ReplayFast.packedGroup 6 0x3f663248a2105aa3f62880c2db0dba1cb24d2cba10c022e9a4b3c33f0686269487c896695ef2bd47f38af6a1fb14ac65050f9871a43c616a839495e714ac5794e51907a208c40c86d71ca143be2c292b49ca3129c2c28e50a1db1aac8f850e38dd20cda86fc31909e51efe36187bea1bb1b0c86cc7ef1062245a86bc381256942f63dd838d215542de19f8c02a16701a40b350b1894216f2856c65b174d42ae6ba8e12a14f196c5c9509f85821a026a2c4511a8a177a801c06f200542760eb8ac89c2b38543f8509b8f76231284cc37f20b9424e8e28ca8a117113c148848d2115423e19f8bd4a1170b0434249db86f6075c1e889db14061b0c3f88881103220fc2ef86950b8a132c4fe85170f4d276e36187f11102206441f85ff0bbe27f434a89db0995421616d8138a107194439450818d5a47c283cc3d10d861fc444088bb101620fc22882811c0d41d619f8ad2a0db129c26650038d860f4480150698d862bb45918b3107a21fc440c84d1099e145c25284a71d162c1269fc0d106fa1b0c5768b2307a21fc419f881915a6134426785170a3a129469f8b04a0cf412c5965065990241763f788332095416e19e8c3114352036068837d08a2201c40688150f0a133c1a884a5025a158282ccc7d238a31da82ad1c51641414e28e8527199141460eb9015860a1a6480a504b8b92196c316504780de1142821c7f110160f242284b43911a2d0c33f5039924a051c0d1817ca06f1b1c6ad5031907e381a4bdc33f12f5409e3e58304a04b0b6c182502385de0e341b75021871a40763748e12a02f075c70350158a521332808cabf06fe1b0c55f8b9d16c20f44806c06f20071fc44058450a0032dd430b8b6c95b72b6c1824fff9092212c3e588191fef3fdc1824ffb854e3fe602180809fef1a642674ff38ca2473a7f7ce071a8a11427f5cb5d16be3f9e32d8d689fbf130c0a4856093b7145c28e8fdf13b5268e19f89a29fbf12ec7464fd98cb621cc7e8c38107293f3625383c49f97342428c8cd69f8b123c6ea4995932226547dec3d11b453ee637385f09f5f11dc3434fa18dfe0bbc4004a2f973a18645174f9d8b0a478a7cbc56f028e15843518d5a9f2346ec72a4f8b8b064ad26b4c5c71ad13e1616986869f071b842fd4f7d8c46182c54d4f738dce17ea794c6c91ab53c9e19f834314853c2e2c4854c9dc320fc4384ed98dae162495a4ecf8b0a32fa763c3af1d8d3b2e19f8c049d8f14f426d4ec38d7e1b045d0483b834e20ea232c82708c93af6419821c9d73187475ac61719e53ace25388449d6333d4757c6131a013aae35a85f09d4f043c2864ea3897a008a74ec4d109960c042634e9b834e11dc6ab4e99894219fa38acba10e2a2e6274bc379132d3a36373850a9d171b8c2854e89867e2fca743c4831d0b11dc33f4e8390322122740c4a90a4e395473c88289cff0cd473ec0c1029939e640a82ff099939d67378cfe87cf3954254852707cd1c5638a8e549ce704b41b743a7874e059a738c4951ba939be8bf8e549cdb0b641b74e6b8daa195c38c4e69972618045c84e659cca32da733c6e10be1399632b8cb09cc716142794e5d8caa196c6864e5b8caa196c6594e598caa196c5d24e55895234ea728c4cb09e20fdc2d14e4f897e1aea725c4a91c9607ba726cb8b172a2eac25485271a76392e8e184ca9c93012c1ef4e439a26160c67f4e3fa38220d271dc9a11c5f185c4cd4e2d879a3a5238ac5c70e2a20aa715c49d09061a0a163c6c5058d382670481289c3f03443a14e19879a46b270bc5c710d5379e36280d10789374627686551b8320cc448871a9b6b28140688cba9adb06a42de4d4d8d7e1b0c5ba4a4b8cae21ca4abc37506fa26ca4a4c60b1a05251e19f8bf8927f344c494c33f17f524665ce86171755245e1e68870921f1b0445d48d1867e26aa464c05f0245231e1698394918b0cfc5ec48c38c26281245fd2f70e351c8636085c706f21c82163c375058d22ee2e38720912f1b0c1be80d11495220e5a783791335214e293851917050e1e1c384ec907715d46b647f38172230a27ac6d109e91f5e05587f28f2f14c444140d78162035a03ac03100e91dd62028db48ca710146e045f58caa35320a0c18f0281155625785548563029c158441f8ade20ea1a7c56b1c310d360178774857715bc20f40fb80a203ea14dc09910a5067e1ba82ba82e7192c3218649124a0214041890d003610fa001c0030c8605cc4a488e30ca6018403380650c8e387c468408f808607da001c17311c60a6c001806100ce0d3432940038006018c0308067011e3e140328fb1069e3f3c3258d751ba209c41b48fbd033e019c0308667090e2ec4070419f8e2e3f42047c8e302e6194c22085f50c9e238c0b9834f0bea000c32984410e1a0184032808f0f2e11dc241847f1f663ebc3eb8f9d033e0ffc76c47d780c201947d980631efe3edc1808f5f02d23e442de859f118e075c49d479780c601846ba848308fe09bc1388021038e10fc0a385611efa3e2c7c186ab1175023e47181730bea38ec47186530d8a019c030808f0f2e12343bd479791c6000c03080651f661e5c23f8faf07fe3b6401e803b1f3a0c047af4797800601840328fb311c605cc2fa80631efe194c220870d090611fc7d783ff1db2067c7ce83011ebe02ec08f814d01ea157421b855387ba) (q (ReplayFast.packedGroup 6 0x232c3008c6691970224361897f134631c217dcc6f1c2a12a40448b211a060dec1e485250f7d0a0e465868505aa0a0c044861b14590a0e3008b8882e701b474386490c9610740b982fb050639d42ed8d1285072e7472683d116c105ce20e806d1d0e192c0b9864908ee120c21f83af003600840fb826f05061b0c48687bb137a273c2548af7123a39541bd907918e9273e6368991162926f62e386c30d9e273c25489bd13b60dec83c8bc5a2fa0b6c5e249cf939e0dec83c833f1785270e35685f0921b270c48642838f763fbc1418b9916ca2b0c5c787150b060f4483c827f21850a0e7f99003137a2d6c1e89079050e087413f82831f3d400e30c868505aa289a7f9cab9137a2ada7f7cba1039e26ea7f5cb9d174718045d14cf799e2180467b45db8c2e34121f3c7191fe6168a17dc6c316222e2c6788cff19d20dec0eb86cf0a4e0f9c3f887ef103220c417d8e9d098e176c8be4e758d8625ec598837b1ce92cbe2928b2e9fcf1bfc8c2497f95ca2bac044c4a90d86172432d86d520960224428888d108a25fc38d4e1599ca38546774c6f98ca31bc63b85830daa02244468e6e91972e445ae8b871736160c247865b22bd02262e484a90d86209c427886b03de232c0444e81912639be32d86d50e31385632d83c9091e451269fc4a90f7d2bde2e3882b105a20cc3f8821d06f609443dd8ad705b61b643f4490d964e0dec48649db867e2b324e7c33f1595270e36189c312f62c5c1bd91ed238207bc09689cba046251a4e1c6c3161a0dec8f6880f067e0d0c8258bef150e33bc4e0c38d137f082c80e49bd8952171c36786c31caa160c414882b105a2114419889305b208743f291f8937728ac1a08b3e93470dec737499585f645f24bdc6c312f526461bd907892ff0e0416c836c92f73a0473743e78d860f9c0eb88812366205480a43e796220f9c58d48cb84a2232a4b3c12d06e1247658a8e55163d24363618d091cde33d2468c69d0d4217c2465c12d101b0b641b9406d80da3a1c324864b0e1a243440688cb18aa273c57c806f1956075c1bd86c50fde1fc437b8783051e0a4412882c1115a04b48fa816291972034743864b0c92243403688cb1396192c4c0837b083a259c4e986c51ad247c432d86e11399233e37b880910660a44227862d0582123432886849197232c406837d0d8a3a1c036841d11a224740eb88cf06fa192462b86c51ad247c432d86e118a524761be86c50c96107457d91c515ed23461be86c5195e47b4407904b2125232e406806d11963a1a467c06f0fde35a437b88090ca2422a465c7090c961c347ef861706fa1b1420e91ed101e412c654855d211d2036743864b0c9224340368ab316aa264c1bf806f16da1b043248b55083a38522cec2510439086e16d8bcc80db3a1c324847f0c961074486806d043627dc4cf898b13b6270a10dc6490c961c34361821b202203441be859d03ae20343f88881103246cc1828699099a145c37986f9190520361be90028b3b0df40688d3f20d1086e3618c79173a2c8c03780d106fa225c3f787f1025a20243c18819043e113c0b38cd3091a065c3a185bd1a0901b620e899100da0dec2ce90791d0e192c324890d04362644036837b0d861c34384841d0fde20cc82589f5101a47144fd480d883a0dec36187ef1066412c4fa8fdf051b1574468421b8b3a26440368e870c961924486817300061c3403780d106f61b0c7ef841d0fde1fc444b86f710121e0c096844f02ce22b40c180a904a235d448e88cf051a0a3c07a821b1eb9167603689911d0e192c324890d0b3a1c347ef87090c9619244df837b0d86107440688cb138e1e9c29b85170a7e26ec4de8e510fe1232e20e837b137e20342ae89a2901b1b0c7f389c08b3b26440368e870c9619243868709083a20340eb80d106f61b0c45d87f1110209443c18819236622b48288305025a1a6416c869302c213341b681970a2e0e0437c85bb256a167463a480d86f61b0c7ef841d0fde20cc8259059067e31dc2ae8bc68e6303447ff8870835f09443dd406d93223a1c3258649121a01b40d78e870c961cc48e2898c8e633a1c32587090e1a3f7c2ae897a835f06bc3988991083a03441be83d10d861fbc3f888091032112c20984d08e633a1c3258649121a2644036870d0e123f7c2ae8ac5067e471457741af9d0e192c324890d132201b438687091fbe1574567833f238a2c9a036c0030c9610744ca897f00da18044c4406d87a2192c386834b083a03441be880d00da06ba0e7c2d50d0906be1e886c31ad21fbc45d87f10cba196c41888191196381c26781cf035e12ac25687309fb30bbc3dd838d0dca35d4199497f8d8619243258aeb12fe196c1be8d68932b1b0c325898716420df482e49919d0e192c324890d083a44144ca899107a241e4143821d050609fc7f7428787a2214442a883f1016381c1438450932310744c886490c2e47145b2499596ba266c1bf806f0d86410a4c8c64921322644883899d2096214442a8833102a202c4488fd923e21b8c37c851713292646361864913220dfc7f550998d862e6c84c899aa20f0dfc83c455d8dd21bfc81187bb0aba24740e28fa100454416743864b220a441c743864b0c2e2aea883d1c5158544163258abb0c022af281cc5850e312436386903912193f663018fd907a211442ff806f1341) (ReplayFast.packedGroup 6 0xeee241847705861b141a78ac7087e0ebc1de83bb00360084241847708fe086c036841d010607dc3b1880b0ff614bc7338cf71252459441687f106f6232c591492999a6180466c480b99d2344c58d8d050a5e399c0eb8ccb1a1616241f490c48ff733fc5988d1f1906075c3fd85831346433a3b1cac704360d3c21f802104de007c03687bb125226440a691b50702202c36286cf256a160c744434f80da1d8c1a7455d8c921d421a7c06d0ad612d42b0812d069e086c364841d158e356c325855d133e2d8455f8ec306fe2c622aec6c90ad6356c325834f0aba202e1be837b13151576362856b096a15843648d5b0c9604b41a7841d0aba320c5018b19166115762b586c91ab6192c7ef834f101627dc2ff833f13fa15744d6480b8ad612d42b0812d1fbe1b14364856b1ab6192c25a841d17920cfc3f8878310160d0c4de8a1721f22b4a5e4c6c918f20cfc2ff8bcb0aba31fa467c64b1ab5086e23b84831c2a233c036821b10ce10fc1dd8ec6977f0dec0eb8a709423160c76748cf80da086c3b1c8cf0a7a1d8a467c06d0ad62f223f2c1d703aa2842297c52f1d15086e0368ad104362b1c21f83bd0776120c658847f00da1b2420e88cf171e2e642c1897f174e3e842f88ba1168e1ab43738b8322ca20ac4168833112608743f291dc919f120c23b82c304362b1c03688cf132310fc1dd83af18e1233e10d8ac719623a1421f801f029a00841de848308fe10748da89c3070226444678bbe9d0b0df462ac37b1319233e36287350fde419462a888d1066419c4678a010b0639ba73ad0ab06d92efe5df8cfa932333d468489911a35393637485d30d7538862c48583199d32c610d8ac7087e0ebc1dd8477196201b47108c71087e0084241847705860ef400f847f083a05348da89c307022efc55e899d17262e241bf8583255931be35a86ab18dd270e4e18e2e82db05b42704e2f84de0dca658c21b196201b2710c5711ad932c6433843f075e0eec638886708ee120c161843f004209bc1d783bd0776007c23f814d20460dcc35685f108ee120c6588e158e1a19fa4c3c37d06f6261a658c4e109b604741cd82d518e617fc19f8343147d31ce19f8343147931c62bc80e909c131be10685fa979319247944af787020dc2568c57115ed2b1e03688678d9219242bb8d5a88a31624664428d8d6e0db210dc06d0d92107425a856b069e15840968d5b0c961924146821b1d8626845b28ac31c0a2c6210dc28d00da12d42b586c91ab6192c1a7841d0d8a086c4c689fb06f6075c2e38881121e1dec12882db0f7626ba10dc28d00da15ac7ef845104361b242b58d5b0c961924577837d0d8a10741e58ac70aba2b5c82d8b1f091e219a563c6011659086e036828d0ad63f7c3648d5b0c961924228837d0d8a10740eb88cf0b8e1b142b584b50d92107444090650ef6157410d4a7191021dee8d9883f060a29c42ef445186fa1b142b586c91ab619243258b2718fa01bc63e841d0ec614ec684848f0ef50a36036834f051a38bc146841d00da12d42b58561025a1b246ad864b0c92185c22849bd86fe2b1a228c6bf157626f45ae837f08a10a360368ad10d9215ac6ad864b1fbe0d3c30b86bf0d9210744c3837b0fde20cc825828d13e92b46036837d0d7e1b242b58d5b0c92192c25a8561025a3f7c20e87ef0e0620243c2833f15a2157430b8acf158e2f1a568c6c91ab60cfc35f837d0fde20cc82587030f0a2024324864b18de243c12887bb1792233c5684bc9867e2f22637cc77158e2c82467c37d0fde171c03781d7119d11463f7870310121e1422847638ad612d43b147898a761e2262ad05d1a1d2f5e23f85f897831b9c35d476389b61d941d7876296331fc403787831016114257bc4771c412b1e037845188a20594538c3c1019a13824decb5d00de2aea0fdc53119ad0226025804709c101b65638089137a315458c8af916e201b421f83af077a0eec00d8021090611fc65581f703ae2f0465c8af71cce2f64658821717ae29c41e581fa978326f40448b1916e201b421f802104de426a58cc48308ee0b0a4decac7137a0224036847f087e120c1de8e6717822c625ebc2d504912f0623f843f09060ef473384770586107434282d5178232a430d8a6e97831b1482588330fde0dec3008af483f707ec8524bbf8cb6412c459887296332db43008b6e95ef1b1c37f82ef0dca1aea4dec9bd158f120c3248e84939f192433f49bd811201b423f841d087e11dc2418021003e006c1de83af058609bc3dd9001137a32bc1618afb06f61b146b4865b196a1a142fc82d5041d26f623b84830f7640044de8e1d029a0dcc35685f1067e2f542ff8bd6937b11dc24187bb20020b0c04181f7067e2f545df8bd117a62b1c0eb8583219e430c4d1c4491f4d26462c1897e8587192c161497fa09622cc737490d9782212217dc575029a0dca141c171055105ce1bd87f081133a1c23b870d1ada3a1c325806d0c9210fc010801b03ee0ebc1de848308ee11fc20e81731cce02247f5828305f60f443fd88cb8c022ca23fdc1d721760ff485f47f58ff61fd217dc6c315da31cc4d18c6885071b0c6788b2313463412044c06d1d0e192421f83bd090611fc0b98e670c96008413783af08ee107414186c305f6171c7ec88cb13222434254808915a22c6416d86d91f2124363008b0e9197))) (q (q (ReplayFast.packedGroup 6 0x2234409882712fe0dec5918b01159e12bc16d886b0b9241524bfcb7b173a4c1c8b2812d08422d742bd817b019a03a43a18b6c90872e1c1bd8b0c85fb43b48c640918e023f6458185970122476c560858305fa068c1cb8381141e2234409882712fe0dec5768b0515a61b5c25782db10d6171459486e12406472457c8517108525fe5bf8b6115aa15e45b8851910870f446eb42fd92fe0bf44bf837b0346160c7ec884300da0f0c0f890cb08422b1419e8a0a92ff068c1cb83810b063f648d1871d111a209c4278af112fe0f0c5108ab5175e2ac2510c1d304fe2884210821c95e3160c0d1884300da0f0c0f891f121961b842108b5f0c062882572c3c305aa065c1ca86f90702145c24cc4990e392b0604891db0e023f642bd8ac10b06068c1cb8381141e22344138ad506f62c1456986d7095e0b6c43585c5238a2ca256acb7f260e04b48e88e5895831bfc2bd855d0122476c2c181a3072e0e0442182fd12ff184c560827f238a2caa421c1a3072e0e042c185c70e023f64421837b0c262c1c56a897f0dae12bc16d88f89087068c1cb83810b063f648d1871d111a224c421883d10e21be428b84090b452b2e47c90ba941f4bf48ee8be692ff4bf48ee8be881232c0c3808fd90dfe476c0488b110b8e184c5899213141e15e44bf837b15fa2b2c36b82db238a2c3c737888d233e21aa4bfcab716b247145c48e6f12fe196c44688931086213c41e8603232e289c13f83c310e2065c22185a6941f02440d1839707860e0490a888d1086204c90b837b15ca2bc450781d51c0d485e5bb8b6916b23ef628c8fbca42b4bf48ee8bdea42715ec2ae4b1197160dec5884991a1762642589cb8d06f62c4a048c09106f63b3a581c6c7028e15bc8c68d5b094a1ad435c84b506e60dbc58192058346352a581c3811aea09440a3911f0ade1c047ec86ff0aba10b420f857f091212147c18b2b1cb20dec5828ad316062ca436b82db111a17144354e5996fe2dc44fbc53913ee1052595ce6d0caa196c72c837b165539b68cb88b30e3d1f763ee862e820747b48e08735111a1b5c97e930702060e040968e6ca403011c19d51e78b060db41b98381025a4ad4348854ea3c31cd441b91d98a3e168a4b3c5830d861cd44b3888d0fb9473e360873523da22348e0880f19b3160c2e386550e3e336438c49678b061cd48f6888d2382203c38f891b0c5e0e044b3519f894a467a4c8d1cf19862f7c32a899107021c7a8e7c6d725fa1c641c0865513222fca8e1c37b22fd46f62c18585198945fe8bf9306a36f195460251b58dae1b645f151a98dae42aa048c5830121468e36b86d9167146860eb89fca33f03a429e84dca33301a40be4dc19b82465e2e3862e96074bf45838a4b1605464e2ca82baa2b3456474248778dfe21dc717518d8ade46260a384b122d712042b2515981ca01e40bf5151828e10b40da445d88ba05f28a2c525079a375a88dc147223514be29784f29acb07bc6b2862ca20f441c832513b8842112a89ac3cd06f634fa818d0311101167621083d11bae392c40b812d106616741b951338792450489f84451f8144c636f84f2a25b051c88f5127882a2c22891c2e907150f9e41b888d07cd448625e86baa21f160c25482e90a4e443c414888f123647e409683811c1d443e40a910f0999447e174911ba34e1e82889d17f20c944468e0854e88d3149423491aca21f0334185510d8792123c292910ba3b2375a883c829102a375a1f3c6d70b0a0f9a882cbd1067a29a25e1cbc3067a296a740c82d1d0143161c0890aa177195436c8718a157195443750a58e6a223438f509b819a05ea84cc3c923590b8e2bf841e81ab15fc2d1401585c6005406a480d84a22032849c1a30785422e2c184651a7541a64048816a0cf32e47638c56a0cb12a42a7505d810605fa82dc0190751246e254891aa0b31b6438d504b8a4a2ffa821cbdd067a29d280ec343067e28da80ad015173214945ba50158a5614a45b550118a522f4a801d2fd23ba2faa1a7c481069d3fae25387be9fbf3fac292852b1fbd3fbe742836c9fd73fbc2948fea9fe705ec3f681249fdf32242918ca69fd7146c6674fdf8a3e324a7c8c57901d21fee29e87fb09b938fe2d18e3f0aa13ca617480f381e60c2a785c42119613b3e2c2858316ed2c662108b189d8f108457b4e8b8fda048a744ce8506dd3a1e58a930716113a1617a82f7004539d68f691c122e1399e21085f49c27160423291649b23465466347e78b92196c3f388729a17161436b886e99ef1b849014cd98d220e04317854f12cf09444b34cb1891e456263fd0230f7604b46ba93071c261bac3748cd891f703a497548e18dd223ea1ccc8e1073131e61c68e1297971b949014bc9871a242a57bd1ed23821fbc4198583081e34ec09686950d2218cc95a825115ed2c6625785890fc61532568c4af1e152b1e1778e74957f1954316868f0e352a8e1c687bb0dd642aa4fec6c511021fbc8d986f7060a0a3c0348aa293ef03344dec19702f526b62fe91c51a15268e2c285a2933f0e046c8499185de1b9473a498b8dd242f2494c38d072d232e08e8396901734a43098d1e8ff71aac901476389e214be41088288777187430b8d1c839f05a40a6406d80da2b4410d83bb069e2b1c21f83bd090611fc0e78bab1cce3faa0e7c3bb0436120c23b81cf145d) (ReplayFast.packedGroup 6 0xdbc5d08c070702464c1bd86d921de335a00ac091002a2c7c8918b9903ae0dec68990dd069d00568918091069e1b0400a8ac31662171c17186b90d4a0bbc56b918d162a12a4191882910a2223c48e8cd908422ccc16f8aee85c7024459882e3162a12a42c18321025a246c414882b105a20cc44987e7165a0c8c4c58ad686470b6c36c88448643408c1b78ad707020b6c36c88f923b90b8e04881470ade0dbc1c09193224e2c2406689bd0a7100561a79123002a0bbc35282d90d72024436082e306f61cd44468323064233fc6088583218a4772191c1d706f61b0438187cb060a03340a3856f23390b8e04886c117562d1c2e386d9231a2e3c2548583108a20a4428888f0a9a33642108bad05be2d9200ac34f2246024436082e3002a2eac67f837b0b061cd48f6888d2382246c096902306de230460840158122171c00a87bb1aea0c84811812d0f7609445c7891b105620cc31790212159005600a832183ae1b041bd90d8802b171c04886c102aa2d1c5c786d90952160c3bc812d123600544568829105620b41c088451066224c1b6832106461f9c85d871904a235d45d38bad0ca21c542108b6505be1a846e38e530a0e3dca3bcc58306de0e048ee888d10264512171c6c1028e408c1b7838105c62eac60881d70ef10b8e0a3837304a20dbc1c0856f0d82171c492837b0e6a468445d888d0d261074171871c924b051c1b9856f13fa068c492817c93fb051c8118b4706e609442b7842d0aca107c351857f05be1c045d649ad8d724632486c6eb23f522ce25e8800915b160c48d8a1923b90d3e3608091194e2bec8918b7506f622b45ee9023069e2a8c64948ad86f632e436086d9115a327c2c19067239e1cd465d888d0c921c64328833d0e5229d2456c2db03ae0dec36081470ade22b41b88251234122b61c087788ef7223c97e47798ade051c36c82db06f627f495a82510afe22b2380c65521761976459862e8abb0cfc5bd43d397fa0cfc5cb43c783d60c32143c2b3249503e636080f90b8e2cc48e18cfe81f303e41bd8e870aba2b5a07cc8810fe22b04416930717ed00563608b83171e23a44738bab168e214c2538581260e171c36f9107050e20a41e383d301f2205442280150e851576560882885fb0bf42b2452f8d8240c21a7c12d028e45fc64f42df8c923f9a143c52f0a9d05a67418870815b24347034091812202b40b48f91194105a60b482df050d05a636180ad01223f645fc8d05162e3394254816917220dec16d8d31238a340a0b4c0ad0122339417491cb223e3324185812d02d22b8456842df812202b437f857b0aba341c7ec8bf91a0a051c88f8b910db2195416d91cb028e1b0c6828cc922a2129c35586b50d720dbc1b983811aea1c6c216888d083e21ac24284890b9217ec68140ad812202b48ed8b951fb22fec4d68d11067a068c1e18a94850f1b1c2b78d5b1596193a13fc38115a1040e5dd84ce815b472c08185c70d8202447ec82df23b60d3c056827f15fe2f845bc8c5b03ae1b6416d8421110245f483c84a5191215e43bd427f8b8e1b0436b84af0b12460c5e28b5a815b02b457f837b16f102b67ec85c70d8212bc2c480ad1f2209fa056c4af06f62b9c5668421158202b213fcab916b62dac21083d10a9a0a1c414821d107e09fc438434f8b8e1b045c28b0b197a2fb456a81d70dae0b6c576857915ca45f216fc09102063f642bd86ff0aba476c3808af1069605542e386c123da45b416f8be116f2333436c82db0caa42ec8be85451ad10b7e8f691c122da1b5c25785891db245f41a787190a9e0b7c16d865d0ef12bc62e38b85161632f45f681d70dae2bb616d86c1110245f45058ae5894e3252380c5c70d822b54572837b15fe2b343808b1c95cb2e5c8e285fd17252b565c2837b16152b4e1bd888095a31b5c257858914fe1c72562c42115a11c0636b84af0b121c02507c8270a9d210e03c8dde869f2cf485d8b9685fb15bc0a3843122b1040e2b7814701221b1c6ad8acb231a193c35a86b906de0dcc1c082511aea10b420f857f091212147c18e5d1cd902468e58fd90122040c8ed82fd069e46d450886c510850d3e8da8a1103463e441cb8b6d07021b0c95a410381220d3c562810294170b6c3608ac1132312943bd41039f22040c3608fd90e6a207c44689910b064314507499199862fcc64d86d70b0a4bf428c84a721bd040e3608fd90dfe171c39a888d1322484c50585831d8e2bdc7378103238a317a505c6c10fde20c45058afd190e405c62c4a0b8dae16145728bc3220a0f4428c8fea93231b0439a888d1102171c7ec8991239e2bdc0818c9117d212a484249918b8e1b047ec8991198a47142fe8cc0932316144c88c9d14162fd2565c1470d8e15bc6ad86ff24264812562c147231a1ae41b9825106de0e042b7834f0d8202447ec8735111a4bf45628b0517ce075c16d89fc958b051c1b783810d821cd444692fd23da203c1b98251121e1f9c20e841f0afe47748e28be495830b6c36f884494170b6c36f8eb2869f02448ed834f1d9e282a510d1c51711282e7ec91a30d82210e86292b4869f3f648ed91a30d8202440a3918d0d720dbc1c08a0b069e210a505c3810d8e15bc6ad86c10c9e10b4421c41f0afe4ad2048d1cb01211c0616d8aca81231c047ec809123b646d417e8a111086068c1cb83810e3a)) (q (ReplayFast.packedGroup 6 0x33c40488d1f0d7e16044e1427b9e5203ce07c8015064203cc5518c0281e7024407c80151a3e32ac079809101f2005413d4321812203e400a8d1f19561afc5918cd30b0a0d3c177850719e2443c1908b9c8a0f0d3c1e9c14720450d3e04880f9002a347c6558c03069e03ce678910f01e50d3e00a80f91806024413dcd1f231a1ae488d80f3867e2e7200ac27b232a03cc17782e905b2005407c85070d9e1afc1aa834f0952068c3bd83d28a0f464c13dc0f305de0ba435c801501f2463428385790d7e0d542ae8a1101d2068c13d817b0fce04b48bf450781f203cc35c918d002a0bbc1748a110d9e0d5416c86bf069e1574253827b07a72cfc3f3850712f509ee0d1833f07a503ce5e4827b232a03cc13d8539002a03e435f83550aba16044e187e706820cfc51581a30de11f9e567837b167d15762ae8be281e703cc13dc27b154609ec8c9801501f20e2c1aa834f03461dec5678b3f06860dec51e8967078646da3bdc33f06821de651586f1878618745cf434fa11e2db213dcbc901f209ec00a838b14221afc1aa834f03462cfc1e9c34114560f0c5cf90bb111a204c413897e86ab2fbc19f8b86869f0cfc5678be306430dec4e1427b81f2005413d81470ade46341b79023094a0e048968321069e0dec57a8b011cf21dea1a7d2ad067e16145f1432196da27dc5bd427ba0a608de2908c8a843701a40c0401581f20244593821b17420dec3628015046e1ae41778c07231a33d42c18ec70e6a31f444688672176348211bc0f901222c9c10d8ba106f61b1400a853919ea160c76387350fde47b463e888d1066470443391e71a42094432a87dc84370ba445d40f9812203e417482ef046e086c49f8b948437086c190827b0af208dc07c82ef05b21ae449289da84370c8413d823701f20ba455c88c504350c86048823701f20ba45cc86b904f615e458f82d9124909ee4c88015046e03e417782d904f6276c2e386c103ae0dec19f87f10fde47b44408bd30de22064418872d2366131c828427b802a171c11b80f905de0ba435282d90d822cf45b586d304f62e142548611182a0f4c1e882df16b509ee00a823701f20ba41778b3d0da6171c17a86b70d72051c2b784b10aca15fc20e8d510ca20c84853423781f21ae43bc8579046e145c1aa423781f209ec3bc8237069e211417787e6908b15e435c9188869f08dc3bc857904f603e417782d90d721b040488c1116620dec36c88c519fe160c95a884511020c6434a882109e60d3a11bc77904f603e4462919505d22e2c2bc8b7f01d2068c0bd812d06ce08da462c9ad01f11de613d80f905de0ba400a87790a4e23145b8477981f20bbc00a827b0ef229043f3d075067e1f9c5f94a4181f209ec00a87790d7212c42bf82ef20ea1b3c360837b067e18643088a41181e2b2e95a8a9585aa3f423bcc0f905d209ec3bc8014945f075c1bd8adb10e109ee30b827a924b171c422c6c1177d09ee00a9195002a15e42e380f905de0b6435c86c1012246344928ad716122c5436f84af108a20a413d8e86924b024436080f905b20ba417785c7002a1ae48c689250af22efa492c579168e2e0c36f8b8f095e2114414930704f704b4074919c81f309ec8ca892501f228bc13d86c119962c6c1bd853919d229c62c489c2945f185c13d9195124a03e40488b1f06f609ec29c8ced199e12bc5388bff0dbe28ba538c0f9012209ec29c8ced199e12bc4928b1f06f61b043dd90231aea04b473a8c7918ea1ba44338d0f0bfa3452517c5c70d82378250cc6131a29282e37386bb13fb17446f549c3895e1fc476c882d137b0e04739854e93231bcc00a454d8ba608242fb427b8c2e005210dd1950c3228a45c286c116f2165c25785890c222e5c43382d504362d6c8c184210a9a4494415827b1d79249630b892493170f54270492581f2024445d8b98923b00840f948b5916a13ca45dc0f3002922b634c854e8fcf160c360837b067e4ab43f891e3068617fc3088381105a065c63f8a410786303a3bcc1a30c2228bc1e18ba88cbb094442791968c671dac2d240f98c2e00548ca865d0a8600542bc809107161b0407c87bb204635d40968c790d561ba42c186330ef220b4743854f03ae0dec34a869914e11de644987f106f62cc47378b2c8c67160c5d58b83174e3a0498340f98cba00542bc809107161b043bc812d0c6603e46708beb1612171c16d86d903ae0dec440899122f918ce2c18b8315a24c1c1c0882b06da20cc12886328ef3160c360836f06e60e041289003111a223c42787350c660dec5988ad71612171c25783228c672eac5a385c70c661c042108779175903e62a184af01f11de64338b648e2b184c5d6465d802a024432e919309ca364232ec01501220e2c29c8b1519fe331c2e38b8f03ae0dec2c2871517ee1eec1288d7518f21ba467d865b0cba39ba38ac5c70af21b0450588808a7312d48c6434fa32a3382171c1e303d6008a00ac091002a34245938caf1a3e1b0c17186b905b21adc17482f505de2e84603837b0db21cd4446834f19ea12a457b8507a436259a1a7cc070db2347c0a3856f096215942bf8e6f0e32346c328832188fe270a171c091002a32bc3618d1f164e34241718cf509520e2c5d0837b23da220457b89672382189c48d8323025a408c60342e3802a02446848caf0d862c9c0a3912d2046) (ReplayFast.packedGroup 6 0x3625fdce8b02f12fd635b86a906692fce0d3813e97cf12a42674b2b8dd217da4e5cb2b13952ea685c8ba921a512e625a84b902a52b367108acd19d92f2601181431d112f1625e83be820f041c0654bc38dd644825dfc48f177716148f44bb7926a33823b9c1b712191da612a828a85931dcc1648768975f1bfc4224bab8cc618ea5c9d17b17ad09f65c9912e84f309e487d8fbb050242d213cc27d04f20a147da427d9f4a09f48574ba98e2e43425cbc47b0ac52e562bf821e9727451c38b914897171aac3c84967828a259a164d237059209f43b84b7f84aa45e20d7ccc7035e33825b8c3af004503f605780fc96c30b4c1554b59890e14525a1c49d0d052cf61ba8bb6965714ac80849c38e3a47744e14b298d8a3532591c4a101052c76108890c9637145c2868fde96270ddc8f74b1187f23cf2587c479161b121c3424b0b8dfa366a582c47d0d012c0e53a852515312bfe54c848f14c92bf63748ad50d752be661d858518512bde1d6802295eb0eb45724af185ba24d2576c0c50d752b9e3758e4e95cb0bac176802295ab0bc456a4503963e149457d44f98a0613e435d4adb820e048a4bfc4bb12fd2b561798022959b16146634aa382d6030409148738e3e21cc67d85831a1d29fe08f817894e304241984a4181ce0c3a4fbc6b90665276e39c85409397412c5ee49c38daa30324d6c10d024d264611e8239044e3c4205ec0bd017e1aea378c6cf0de105fe0be811d02fd25fe2b7855e92f702ec0be494f891e253a4b3c4c30ac1253e1e4852522811d2e323874a928f15bc6ad493f8c8e1bec4224507815a00542ba8517034e141a3f3c61117011976240918e896314a42918c8e815b1bfc00a8575015a1b24387865d0c9e12c400a81a70aea1bfc2e081df0735197632e8015034e1f9a492c7ed02f523160a38564911f1bfc00a88458aea1c3a3f3c5750a0d197629d80148b3b2cb40eb8ba68a8b075c0ea8a1a8a731ab48e444b1802a14ec056445d875a0fd217ec5c70c59086e3008d26835f10846304169870238f209cc6cf168502b630b80ac81f31ba42f940f385c64282056c015015a1ae416c86a505d20bbc07c80f305be069c0d78139043605a4608833d07862aaa0b4c1a70d82171c17e84a9079a05a460a81d70db22b5a17ecbf7067a0f0c547421b8d822d945d58b47171e0f442e384a90db230520d7c015034e15d457d8cb918ae2dd40eb85c70272327c21083cb145e3514066821a8273164425840f3815a03e435280150aea1bfc3f382ef05d20b6400a80f3118a04e438a81af166244d467f41af802a231444741398d822bec65c8b7517ba32ec64f837b0b8e04e432a86c10e6a35a44468545217503ce17782e90d4a0b6435c80150aea1bfc0d3870f0e2a06bc17e845d166233841bd81d7094e0f34079445d802a069c36085750b8e1bc475780910e5a1fa4408882d099a03346ef817b08ce04b44a78e1c85fb051c22e8564835f00541748575192632e417e8c9f012216240d742fd8d72051c17e40f9802a1ab461f40ad8d8200542ba86ff015a14e407c88c50cba16746418cff07a2375c40a8925093e2112492cb310c9e152c440837b1755167632e80ad0a7203e4492859d15de0f340b481cb03ae42845b249258cba14e405680f9002a23142ba86ff127e127c327854b124924fe42280ac924b2c546368b8f06f6075c29747e78c9e1c3a32ec0ad0a7203e400a88c515f632e462b8c9f08421f9c24683cb0896201c41f865d10e123162c782ba8a7302b407c9193224614e465c8b3119fe44d45d54539a246464c00a8539108a1284447ceaf079a184c0b488759666075c5d64539802a14e4422c0150fcf164c70e416982d2375a3bdc613166514e625084cb8c2632ea1a7c4171a9108768d590c081f314cc00a40ad81f20d3c10e8539015a33846418cff094e0f442c484cb102247042a7812d0ef502b600a81a70d8215d42e3838b0fce16741e88b15198e02b45c747e798da31845b280910b121b5c4478929179914e600a80f9034e15d40a38538843b03e41a786c1192632e462b85c70ef604b40a38c9f012210848b88829105620cc10e82510f762f74560838b16e91dee00a81a70aea14e6717837302fa006443a839a869f00542ba86ff0ea2193c0d385750a7e127c2e040ad894e075c05640f98a7203e400a84a10c9215d40d3877a81f303e4360834f1662338467f8a7106f61f9a1a7c845069e184c67148bba22247b2447cac105b620a43f4854f103204b484d84cc869f1b5c360838b14e20d3c32a8b3306f62eb20d7c6d70b8e1b0465d8b750caa1c64446888f109e2b048cb81af17b9211607c8eae8fcf0e2c5d5477ba32216f2378c6d70db22faa32ec1cb03ae42845ba455d8c02471467c4539802a069c2ba853f0a0f126c2e0434f8b120c8438c812d111a19741b943218dae16242578a7f0e3103e600a842d0b22107a079c6c10fde20c43df88711971024625484af1925005607c80150122342407982e905de09ee4a38b9081e703e400a80911a1203cc664838b17220cfc5518bf881e703e400a80f319ca02446848b170d7e16244e1837b07162e42079c0f9012200546848147225a272c5c84015812203e400a8d1f04f62e7407982ef216d03ce07c801501e60c848ca8cd2864303e400a8b2304f62e741bd80f30a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc34d833721891a6e350869d0d46383451488a90e72096624485f081ff35247188dc3047a029434d80af04b203fa862c6c7180e18043098c0d218a304a514c3f311511cee2c990b91ad6048485c8343067e164c6e78d6b06024374896823f1a9238c4052869b0e7648c451481171b8544b634e86a50c2e18748fd912785aa301286ec6a50c2e28f41c8858c9ad70c0475b8e35016e105c6b550b9a1ba1c2436591250c2e187485c8b9ea24b1b2c30b860b1735437636386cb21ba44865d686c70d96184c5d050dd9b9e43746e787090cfe122434e86a3022e2d62821c61b1741407608b83349b9f373c36586c71c832e0c30b8b7a9b9f2f3c6e383010b261b244d383910d3a1a9419a8333022e08fc71a4dc7a23603445e78343034625a25e7c1a321f5269e19f8bcf01a2068c4d34317862e390418d8dce962f0f445b2431786320c5c6e34a238d8e1b243658a2320862dd2511c6c9203a1b243658b370682288a55cc52b14d528a605780fe83a728a45c881d315711f963f28b1703a22a4288fc29d03e1446e36386c90d96299c649834316cd444619e833f14e9443e365803d03ea06e40f88709248202dc15345bb834e16ea883c04b21dd44160688b64a1fb1b1c3658ba101a227ea87dc6c70d9643ea85bc6cb216e2dea87dcb830d8e1b2464980d113bd43ce4f980d1194d380e65785251a111dbe29490fc8b27380c2c9876ea1bb1c2433f869d0d464644243850a8b27164c20084130832103486e86c91d26359c75090df807e217286ed0dd08f2437a877c6c910b9437e28b869d0d46144408a83c2a1bb11e46ae4593a1ba436428b870b0d8e1b2c29290df17423424068859313f5437e86c870b0d8e1b2c3098bad1a2a03445028593834a164c2dd50d98d8e1b2486c50dd8d9214a430b861d195943662658caea1971b2486586050c2232a2865c6c9195a17fc659476f8d8e1b2436586f31706324c06889df0d8e145c38586c90ede3f7a85bc0d113ad380e70184c92159380e85685291c061b1c28b90ad0d9628cc0688977019a149454c81a5216d380e30d8e02a18b1c2485cc6670cfd42de3858181248204aa701c517215a033438586c70d921b2c29485250832380c5d08d091a4203444fd81a5027e170492084a107b23562857c33d180d42b636386c9215a186c3118caea15b1b1c36490a794da185c53a47d78d921b2c4ec8b7d01a23232055c0ab0fad426e16e825506c1423e133826903e5421620e817480271b24009420f90ca083c0e090a0817b02f4011476986ee1da2132c26506e521fe00c887e95cf2b9c011441f886a107a809c489090205d20c7c18b0306063c809404f809e014402a8eeaa103062c0c18ee4a0eb1c340be49ef93de14ac36789ef0702420483a871d112620f48ff50818e1a481c30e89fea0eb15fc2c2858313b235544f250698dd604242884d058d921bf468248b58dae22d438e50678ad215d40a650558e1a0a9a01cc039010510ae259842aa0a3012426d504b9b4640c625391b8a0430e14170835a975712bc506462f8caa18ba55fc5cf175527de2bc84e09123198c0ba46e18e1605ea345c6ab13ed1a2614084470dc118b634488330c5a2afc34588888d1322443f786890e3509261058248a03f15dc27150178d861cd27f2cfe521d2178c8794fe58bce17948a74f819f0205740ab8f929f033e040af90409fbb3f740ac8fe4a023187c7f55003954228cc0eb8a1a953707440e98ba08c3f187c8018a9f0c0a2a6a801c5ff0c222a9230fc60d0c32187c68c4feb9fd62a843098aac9fd7188430d8d209fb31b2415b4fd1838a09aa7ddc36901190316062810c9f6b052c79ec0171e793ebe170835c9f072b849564f7386560e4a3ebc2b3244e1f5a79ec01f07b93ca64fc861714090ab615682ca910f011496180830f3a221a788c1bf041d3b1e0f8833b0feb0b9c023830a8cc3178c1f587f50cc13b0e32582a49d7b10d40da4eb3821204a2757c5810b490ea602583a903ed3a2e58e8ad512192bae02581f695d3199c2f946e19d062bbc57491f10dc218045754e89a1024282743cae5004603741854b1d8ba20fc42fb477385ce1dcc58e4e838c2e2ba2740c6b51cf345ac2b048f991f21c7273ac20b066139ce2e785f29cbb3ebc33286389cb30e046654e5393da180430b89ef238a27ca727d167049136a637e8da89c7b012c5b84ded906e22342d1866f0e310d3628c884720d2368a060ce890182008a0e3c47b08f2142a0cac27104d6071c31c40fb869a065407d4deb892621f26f0c56b1bd9096e324825a9b37173c1724d91883a18e26a8c135260d353625384f09a0b15ac3874cf986320c5c80f4cf181a21342674c64b05a61a0266cc0810555332e1608394998b0b94133828c85cb191c1724c3fa3a607d23ebc2b30fad2eae3218baa918b15bc4624075813a01d24b3c56f12cd11c63628ec288df1b9461f43a185260e820ffc4710e1a11ba07ec18501f9001e3cf874100b6001c0ff4cc38d821cd2660c1e721410f6e02483da99570434176830a993b079c3d04c958a7638e2647c58323b917ee31d917b0bf52c463298b111e65042e08588789913454c2028f4e95cf2b545734c87820a0cda63fc3f30cce3ee2083ce850046036c0a184bf020d317e374820b0f21316e0908180982b069c1e14c0f8ade) (q (ReplayFast.packedGroup 6 0x4642098f6c8597028c16544e9835a38dc7ac8185055e014c33a80a304324cc403384e88f4721347ab40c7818e03242f4c5eb0bde1aea274c47f1ed10fee20b8e2c87d711f42438f6b035b0ff47b34193857a3dc42438f67207e0af4847400d85e231bc726400b9eba06b47b38d870f3e1e8c56c919b0fee00342748f5d1ece06b46c3879f23364b7415e80531c6e3d6423d8f6b218a00447b681191fc63d5491e831b001500461fd8f66801b0af42f480531c6e3d641f5800d0022064c7b7847b1ed643141fd8da11fc63db20c9c1931c8e3d52865c2430bf1431605280a9218918de0dc829304dd07160e28274814f173c31b85f28147029c05190c59eb238dc76850b7856642da85cc29305ad42de33882caa11f11f47b847d7814a1f5a81fc3fd1ed5002e00592429fb712147b74e379fb63d9c0908e369fb711e47b584131fb52bb6195810d01862bb2426c31106561f047aa43b3876621327f1c18502323d52274cf6f09de13a47aa81191ed93f6e0908f6c9e0f0fe47b24ea98486364e6c9805e9ce7062423d8f6e9caf019c23b8f689c8f046471bc4011ed938b623c8f6a8b5f16bc28a48738e361b3c439445786ee0b8422b40ff8c960b4407f44ff89fe13dc35d472b95aa1caa711c6eb0a1d386e2bd846c9c2b1b2c0db81f4815f02bc94c4101830a0402708c04101e937fe6ff85e50bce3aa26ffce570bc6391a6fcc04521dd37361fe84171ab9371e1d783de9b87198c7394cf9846608f47834c4b99f2312a6b5c3851b3d35a6063814a98f311ec63c4c8b8d8a350a1f1c3e31bad31e632186650cfd309e29f85370b2d2f5600c8bcf80420f7a5e0c4b317812c5e16a824e960f0dec03780d102cd29461be918294531b0c4374a238d8235a250ac64d2309269e35686b70be125a6105824c8fcf10146e647ad94a23f6a3bccf8d207e05747f14775895e153a370c5e71e8118163568e10864b1be408f832523e1159e78786291e39140625d8566836b007c260814b03690a6e0d180e90f5904e6326849b085a463a040c26701020aa207fc1e7054903ee3d0873f008e423a069ce150b71023e06686c901fe1de4180808f067e034c07d81390a0228a414d83c317b50a6e3648a290c222f5209cc6c92236322c1e18611192103ee2c980ff0ef20c04047833f0686034c06880fb02720f0c14d8be30c222fa214dc0d3027203fc1e185930ef20c04047833f0686034407d829b13ba184485b429b81fe0e5c1c680d302720b3c1e183810b261de417f8301011e0cfc1a180d101f60b04066870b03021b84034812d05361a8462f86110c0a334214dcb070536309a09cc0ff072e0e042c987790602023c19f834301a6034407d80cd0e161c2451c8969071a06043708a491bf204b443d86cf1c621f843ec889502721c6c3378a8081f703343858b170eea03ec4b289a714751dd651486170c3a449a069c0ff0735023e07f839b0ef20c0407f86c70d92023c64980d30a0303ec51140d387864362047c2c10ef20c0417f80ff019a1c2c34e86c701a2371c069823f048a048c04790fb03021b841cb82cf00d204b43f68381161231e4614829b85220d4c43d408f819a0914091812b047e1c2c350869d0d921b2c28085f70536060414e8043011e00841ef86c70eea0f0c6fe8d208eeb0f343f387751e590a6e36390fd0c022802069cdc70ef2034418080ff019a1c2c3638e3101a601a40c090fb162e0f0c14d8a0481a71de418085931c6a371c10c80d101a60bfc07f80cd0e1628540bd90fb1ad62f3a50ac6c70d7a04b46e18a29072e0e341c08a151851370e3638bcf17d61fb46e14bcf9bfe08645e78dc3023213f46a48e371b9f06243a34dc38246370c121831b1c352f3e3638bcf180d371e3bc80d1060203fc2c980cd0e161b1c6e38dcf162e388c19e89af134e2ffa711cb170e161b1c4bb8a99134f06046fc8dff1c6a38c42cf8e372482269a6fcc6cb223d373e541833d17d5371e3bc830101fe164c066870b0d8e1b2c07d90fb03021b841cb838d025a0e04614887b0fb6205488f8e350d8e335c38586c90a820f342de85911bae331a07dc311019a0424091910f00be49046ff8e311b8600fc6be8e27089203ea6b5c0cd0d8e43ec5148976979f1b1c35e82c10c26304c1688ad716b345dc14847798ef203fc36386cb1742184c5d683c313dd2c5e38592ba94531a7435291fb0212090c09149ef8c3628ca34dc1190d351de607f86cb0c2e188c3bc49a789fa048a3ebc59f0312068214dc6c70d9212548794259a6160a6a07fc25901fe2f3a18bcb1716e903fe07f82590b261c24343831706021a7436386a321b21f5c09081151d6e39ec2888e350cea00f469090ef1c591f5e18087090d0e1f5c20b8e310fcf104420b84051d26441c75047d7a1b21b1c6b38d531a9219d469083cd07fa35648838d5c862f1b1c365912084b30c5c07f83950e1206a40d187d70d0e182c12c9125219603444f747d7862e0964892833f0fad0966350869d07e6096439d47d78c16185c600473b8d3a1a8c6fc469b8d3a1a8c2448b58862f03fc38486870d3a1a9436483171b8e068c4d3869b04164bcc19b469b8fae432c2ff90b6862f1b2c3f38b7a81ff164c85c8d6b060203fc08b831107220c5c7068dc30632388a07fc73b0b26373c85c8d6b06021a7435281170242) (ReplayFast.packedGroup 6 0x1b5c278881f1a121b0470b41b188fe11e424281af090e145c36b83e50b0206c435c862b0d8211c463e87f515c918ae2c084af05b21ae41f281b10c5613c413a881f1d0a21ac3fa85c718f906be1c186b9199e06bc56687f519ae3a1456a8ae50d8230a45f586f117060dd47c2462b895e1604278881f104e21ac8b286270c5644623b1c61718b90eae30b8cd286cb1afc36884af0b0213c440f88231042209c4358893107245942d183ab0e3a2f0415f866f091e1ffa0d7c1af18c22b3465841b1895e1d8c5d5418388fe12141c1853d0a76060c67683830c2e33920c1c5310a7a11e424383f5090a43f481c86b70d5a0d940c1915f0812105c8a58f530be61a14121921c830714c423f84850a7a11e424390fd20720fd41b289cf0706224487e86b70d5a1ae436484c518d609d463488591d7240140d88fb701ae060c1938790a00b0e0c4488c690d9231ac42c8eb90d7213141c7818301ae3edc0d8c2c31f9d060e0c681830362045c8434fcfa52631c40424c69a0123fd463490049f6f3f3c7ea8c691f6d3ae682b906b20e231a6314848f18d131ae35b86ad0d661ae417785f30d0a0b546bd436588fe12141c183f5090e11e41b28c6b19fe340424a865522bd31ae23f848507063ae21b2c3830d6e1ab435986b90d92131431c864700a619043868c6b1fa21384804836506d64a4c89b90711faa063406b50398a6211fc24283830a7a40e287ec0df01da008a81cc53b198f40e42c28cc70c2e32fa81ccce50c2e2b32815cf5d2055394628d8e5097831b5c81c44318d922f020dac431036939763218e5c97171ad45c54e258d423892723c6fb1c8d43ee3268da898df1b9c637498b8aee262a164d26505913b0e1698ec2963b1b9c58e4b618c962d821c1c56b070522463218890938747e44e1455d8c261572551c0bb15450c8e362832295831b1456042fb8ad20bea398c37d0e610d461be83508fe7005c3f94e4d85e239327bec6171ef938ae3248e2a876f0eb41db84e0a1bb11fc23c84728ebf121c31c413d8d7e1b145c740d7827a1d7c06b50c5808e477a85bc04703ed116e02283af08b60f72712c6a90d6e1abc71250b181de1d5284dc48d083a386a847c4a31d75412e2c28d9ea07f192c009502b802a19347f34b9d8782350a48cc91917392e8e09a891a92332e8c48c500d99d211f46c34ba3a38a2e8a7f1c3e90b0a412a7edc5851f0b0e1495a4f718b06367a7a8c64b05a63d445b04f6fa3ea478a2d4c2c3063a12342d441c9841a07221e2c6c307891d762ba875c917704d445d4f6d8aea46fa431c71b10c619da2ddc5750b753dae3268d5a9ed30dfc4404c958ae232527b3c57321613d961868e8696b30dfc0378b589ec715dc26d4f6185ba0dd4182401180220cda29cc53921413d7e01c81229ebb19147f3458d871a0bbc2c64f5b870a2b8a7accce10a6232e27abc3cd0b953d561e080cd145d3aae3558eaa837f06fc2f94f5183e207d432593149e9f2ab4795c617153d22b60c287468fb3147c2c091e886bb22343ec8827115a0d72768c37f06f22b8a52fcf31088a3cba445ccfd205500ce768888b14bd00c6013803100663c22445c3c911153c1e02482209da30f344454ea3808a0882739c44323d1395e0be804102f502fe05f8ea29c8f191c3a84e378c963412716c0bb0299389600783f49a331b9c10591fb02121ae443c4c6b892a123c6354cf9844e33e210dcdfd0436185c3058d18843737f410d8d209b5719146d5421b9bfa086a6d0c01d002e07ca154c64704ce0aa21dec3bd087d3626324917483fb1bec0fe4d878c963e123fac3d71bb90c363fa825281e303c41864ceb897a0fc42884c6f8ba20fc42f84c3f8046037461f4ad985ce2432492c2e704a6474c1ca8333008e22aa426c5710b811fde5998b1f09262bba3dcd1bd19d51e8e7a78f510e2e3caa2a8c4210fc615423c7c2dd06fa075c84d82551c4a057418247558a621a7a399c37f20190d6e12a82e1070a0ddc1ad44e9859e0e6a1fdc75502f10fae4928122859b191c133863e8597008c2eb8269056310d40d942ad804645a41ea89f6848b19143268014839f02ec0e742118d86444a0dfc6b70d520cca0d6c66b0327120c31f416b80160a546bc816b22ce064c0ba8645121602120c9c193001605ac8b3829522f611fc4d3836e8327002c0b591671e22090c0c9812282d70a548bd82ef02d61ba419a416b852a45ec17781bf1af208441218bf5035a18e41b782951af205ac217808482d705ac09141ad8c8a0dbc042816b072d064e14a8d7902d60214051c42f00a719140ba401183860842005c00b1da210141fd8f66801700447b3800b243a3c1a008c00b08f23dac90e84091ec9002e00890c51ed611e410c80a31ec209147ad8243002243147b5847d00163dc2008c0a31ec2090c7ae819300220fac7b8401181463d841218f5d00a609147ad82191c6e3d642f28d8925ba06b491e81891ede11ec7f184851ed600447b641ad9eba1794328806701c22f5c7b440a3835a3dac23c8f67035a3dac10c8055014638dc7ac8e5708fa3dc433882b305961ee47399224835b086471b8f5909d23d743fb8f55030a06b433a80a31c6e3d6442681a10f161e3c94d8733055a0ac416690b71ebe3d8c13b8f71037e45bc3f587a2909b38dc7ac859f1fb513a62748f550fef))) (q (ReplayFast.packedGroup 6 0x62c0a0812109c63f7c06b418b8fca074a0a0c7790f5904be1d5847112c226cc4c28b7f13e102ce1218ea908fe158c061924103fe3d6412980b30242138c7ef80d704f20c045c2836b228d035e86084092199031e4b08ba881670c441298397065604942a084c501662584063818f01ae3e8c7d3859f1f19035e09790c71fda433c2a480d6825f102483b859f2185031e8248409209902ce05980c7025e3f840af9044818f031c7c340b383fe161c0598135028208746328a5b0c3231b20a0c14102ba05647f441418016055c7cc40b38b0e07fc0c8888b043a1f04059876724ce05047ea806f031506460c88c1a843b110c7c0886c8323291c1a18b4883173f5481e90a303224022097c4092082167c83140c79ef2167c7c440bd8bda1a14121805f0076005c7549241006e052c33f80519b021eea01bc67f005f1c3497540098bd617b40618f590a1201741218209005e008c1f9847f08f2121400486a30d961c2436486c70e1618e42af846d025e00e406d8e1d054a150401b8143031500261f984850bda1424121847f001211e402e8209005e008c10c85eb0bde030c7ac80bd018e108c0288a4112ce062c5e791f10a81062e3d3821d1fbe062c8a0911d1ffa4304180867504db26645cf418b8812401c8ad9157219a0c042ee8b870a9241ba028c0230bda11fc00480c70bd617bc24284791eb2030c09792bf04da193417b836f08da3ae4576857723e23f7c2a08051031641848a3913f0a92331a0c5c5dd0e9210248ad4051a032432485a90cd21a6413c028818b00ce02aa3a4cdad08121d22211ccfd025e4afc2b9842284db3d6409792bf0c9a014c13643bb8c26313a143c617050b187431541c3867e2e7a04ec3bb101500be28482090486017410c85eb0bda030c7ac847908fe12141f98023001207fc6c9811b02421e9c10e802f018e1b2c3848ab10c720aac7ef8d751b7638d418081c2805f048408d811508f20274017421da2d23b2a04ec1210f4e0fcc0d48fde805f0274830821d223a3ff47e090c1060200ba04ec09d08123f4a04ec09d081241ba04ec40900c240ec894915d219a1d24028818b013a0a141434d938a12090c1cd4cb196da0f245ae47798ef2057c0ab8f7a979f1b240e091690bd12e167678cb117092ac638585b88dc708cc01945099b2647cc282cfeb0c2e37d43118a9e86d700cc2ee84090c46456c14cccf50b06342213cd00708123ff20e1c279156644cc558400980120162062c179002a054a061c03f0532070c061820b00bd030e01f83ad0532070c1ef90ef06d6044408c810d0186031426e87070bd10dae14c83f3038700fc877845d0a1214140888109042e2f3c0e187070ea90a6601f82991d520dac22e8485161e085c5e784b30a62143c371821a86d70a64754803f21de0eb41ef847f07e6017c104916906d617a4908805886d70dac395c38f07290a6601f805f040e43bc1d6820b00460bcc22e872b0486121c14c84851c0210ac1104f59807a49b27a9ccf101a2254a316c6550c592b9e37585111b661ac435c8ae69e172994642861518f93b8e36086c3195d2f0e032806100ce3ec2573cbc315cd17d66848d211a3e17d467a4ecba1fa137a75cc6fd0d7602c626180b099fb06942ba817a81631304011402f813a00bc058488b99fa222c7ba8449206929e628e852714f104ce09980589c2f0b3424182e49bc70de41ba89a09b5b341c2c28cd49b1f420477881851dc5334e0f3830e85f70bec2de4c5398a60f3463b4cb18b122de205ec03b017925f61ba897c98d7036c0bc4749a2ba19c489440b1816205743a440a1814205e2634c179030215bc0a940a19b1e48ba04cc0a101323e5262ec57309422a22622c6ad0d6e17ca544c4731bc611b24e2c43500a501d603a92a5258126b60f081e90045254604c8950854712cc15149998c2e1c524acd017106e1b0c1e4848f0a4a172c2d5815f1a81255e096857f23de4bdc8ee495392a60c123ffc0b508fe14323b1cb9f1d9634820e2c6ad0d4a0712315cecb173d189e30b89f88bb7030c08641c58d661ae40e243ab92ae0eac4cc436b85ea070435c90fd1d0a0dac26f44f1829615921d5c95706f22d321b5c2f705de0704024803f1359070635b86ad0a620fd40ad81c10f21063625783aa830745b41c292fc82ff0e148ee415b8a6211fc1fa84870a7a14ec28b86b70d5a1acc35c86c907ca43f40c1818d0c72224432380530c821c347e78fd106d613840bf82e905de0f04238815b09e2345458f8c7513e645846a144f18bb612bc378858109e2207c4108735107238142d1848f138d176e6718b0918c2277c0d8c4951a85056e0ad861d0361056e238815b06c90eae2c484f086cb187430b8d0682b712bc36885810c3a13c440f8821104e1cd441c93071d5e31140ad89c4835f385c40f418d830614ec298853d21fa06341b28517035e0b641f284af0da21afc2c484f1103e208c413886b112636b4313916286cb145c0d783650c2e33221b2c48508f211fc2c1861d1e1606c43b186b304b71b2412d41b18c2e33520d7c3ab07ea178416c83e506ca176a0c6c3f50bc2145c26283e5035e256c7ac89591a2612bc2c086d709e2207c4118821104e224c41c930725fa2f043b685a3057e06340548495151106be23f8485070611e428b82d907ca06bc25781b1159a) (q (ReplayFast.packedGroup 6 0x187e29a8d188a471bbc10d861d04fe06a44948c410dd2335430f89f90dde1414105852305e61fa445a8cf3026a1b443d28320916b15a45c584f08fd311fc24185f88f4b194462246d18b1212bc1998337070203dc45a42f385e6321a30fcd1d0dde141430e8cd50da209fc35f820b23ee2e7c4e081a7072e31041c082dd0c3e33cc257858911f2170c62f476987de2caa30fc5751716116e2c88e9b0abd09fe663861f23ee18745cf827f06862a7a13fc6ef0436187430f86bf0d9e2e7c4e08c4105ba082c37481a30ed233543d28cad0af203a44cc817b030227dc096804508b61fa4679922f04fe39d23f4c145070627f42428b2a8f4b129c72888930fd22f042e187a496ff161435f8d5e8ed3082c37481091d16039402e812286a71da41a98b3c8c3f18745bf8d770c3e2a7c1a18b9f04a6474c3658d709aef2dfc37789bf871a26fc10d4d71808e1ba4177838d20461eec19a80bb037239f44fe8eb89abf1cd46f64b7f8c3a2dfa68ec6ef0435334e4fe8c5e96ff1bbc282821b13f231041bc8cd30d7e2dfc37785050436082c374805d1a3a1adc64389fc9a3b1bbc2828c5f04352dfe1058d1d12d2092c16082cf03962dfc5924cfd820a008a669c6ef04361ba42e78505041619a42f94953894e03444a984cc998f18746834c7b894e0dfc1e24c6d8e7e0ba485081e303d61b2c37f8c6b817e0374505435d86f20e146478583026a0d7261ac6630e510e4e6d28392985b075c1184c238702065c18e42a38a5a0a8a60cc37f1985305e3248da8843f04b42b7821e979f01f42bd817c969347b4576c38522da4b448ee857f1f5e04b46f04ab19e222f5a52fc2cf241d1d760d3875d0b75296e1ec83be949f15cc6b84a478cd2361423f81749483010c0fa43ab81d2068c0c0817b007248bc09140efa07e1b242bc83aa817b03bc05e80b293e31c3415540cb819626ce3fa80228b0f022c32044438b0e36f422184491db91f6e77087da93331ad462f49858aea216c0fe80ac92cf3dac7ae850692c302342b148e588fa387245dc5c31b55221629f91be8bf7173c2fd486d87020982423c381185d202e8d98f60900f079c167830f1a66093a165c3d507ae0b2a146c267051a0b32043c0871a6e0104270441f883e0da475e441f8c8a10d4244863c87bb139c20f86b50ada10d41588fbb0ac50b2e1ee8ebd02920b2a3f2c5310ec91eb620e88468ef315b4389476784ae10a23adc14318d51d26324918a8c7f0f547b145ef86d2053a07cc20d01f1161e52f8eda8a1300ac45644538c8a15cc2a54423823a0e6a1dac37911750eae0fe8014874319242a543578ad61d6a0c1c6c31f99035e134837281a7261c55d837f133502f61ab830f05da0b8c06b853b0a2e02f418781cb06ae1ae466981eb1316034c1d081830c3a1afc31383790c2e2c946838c7b16b223947e242f78dbe3f6a0c1d1d301ae14f429d83570d72262c1d0830f03d6334c0698531017a060c3608a190c26304c17b8ce28743474c8ea836b871e43c217bc6df0a7a08747ed4183817a334c06b853d061e07ac1ab86b91316034c29d80870a62145c17691d323aa301c6848c7d19ae2c9c4fd82f7091e01bc1b584530306200a1b5c9fb07820fe4270856b02a233d42578d51026a16044148d771abe208444242f7980e1b7c66b421d86ee0de44c6415b8796350a059c21d01ae03bc1ab86ad2406474c059830f0d9207cc00d815b03a609e67be82790c1e186c68d427995421804553421d81ae14c41ab82ed0d7202cc077830f23aa07b4011898b043a0edc1da857904f21c3435b91d3061e176c17b8ff90ebe071482a42f7816e0e44091427981de0d5c66986ad2406231c282421d86ae03bc66986ad240608746748504843b03bc8e9830f19a60d5c0f691d5071e1b240e988c70cd6120c1d0839483a71adc35686b30d7235ec2fb40d781de0c3c1ab86b909be012c57a84dd0e1a4754356920323a602cc06b86b70d5a1ae40e984890a16176c0938f590bee086a0e9c5f1043506467e8863e81af012c90481f3071e231a05ec78906ae1ab490186b901de0c3c8ea80bd01ae137c27089f71bba14c42b5819119a607ac04381d31886306c4dc8c29186a2b8c1e5848f0b0201bc7df847b1f85074e077819119a60d5c35c80d709c215ac26f85310a2e37744fb80bd23aa074c10e86bf0c2e123c4da8c2315ba384c6a1858106fe39ca10ec617182d074e30b8c2c83230d5c356920323aa064430b8623149d063e24784951831035e8ea80ef06ae1ab490180d719a6063c0c8cc430c3629520c7d1d501de474c06b8cd3031e185c5da418f868204be30b8a4e81af03bc187804b017a0d5c17680b301ae008c077830f00960f041ab86ad24061ae48ea898b182e034c56e8c43091e26d435f8d4281af03bc187804b078202f48ea83570d5a480c0e582ed0d7202cc30b8ae31c7a008c4c580d3183626e4247806f08a618041dd8807189220fc44888711899034e07791d30af2465482e81a30302030e3f68f5e817b47541ab86ad240630ec30b8c3681670bac1ab403786fa3d4a004c3f3001217b423c8485006e19fc069870d00a304842de40378bda002423c86850486017c01d9241006e002423c8485017a17b4342824300be00ec23f80c324823aa48e28f5904a60b04448867f0e1a192c02880b3025e) (ReplayFast.packedGroup 6 0x21cc3de861d0c2e0e0400686bf10f62e7c48c8b3f157621dc22b8cc690f7187430b8381001a21ec3158877a12621da43dc00d0d7e0cfc5678c0315e22ed243bc6e705aa199c70083f319a61a1435a86b70d4211dc23d851510ee036473e48738f7a187430b800d21e218aa3dec6ef0a0a00343de886510991ef63de830f0dc5213633383f30bf1202e2f5880a8f7b003437180eb0f7a4282405c00d0c2e28f23dec6cb03a60fc457246e3801a188c30b8a3d0bd70cfc51544e38086011c0c0410b897e042a228c80b110110ae1678954877b06a422c43b3882a2a02193ca7914cd042e375810a84ff11a453e41959ae219240ca8c5c84fb1bfc4c241bf8c2e25220cac6511ac1062e9828d1682830df46f340c78ad21c3a006c27f001a0e3406340b38cfe1c342af400d84fe003461880b2811b005c041400d832a09fc00680bd02820e04059900d21260234244848307061b3c35f8df503150236244842a801b1bbc13f800d032a02340df91d31efa150424383c308fa046c6dc41bfa3a603741738253061a1b2c3758ad90ee6081c90582e3017e12240078738811b065413f800d0d7e3df480682d5212637d40df86cf21e20e0423e86870912120c386808d0ac6062a0dfc27f001a3df480690931bea0b540ca86510dde1afc1ca838108fa1a1c244870d1aaa1cd44468872832b0504059827f05aa1ca41cd8685032a474c08d824d065a0cac12981e305ce11e423d870924161bbc06e80bd023a0ecc58d8b10832b050413f80b305aa1a14394839b08ee11ec386838119d21afc0d18df5011a2e5c0ca87970d9e062e30b92b503161144672419584fe02cc16a8685073611ec23c848d032e003437781951fbe042458d41958d7e185c6ea89488317284495a414184fe031e1ca82d5016700347be402f832a18f2006c27f005e02cc24f800c81671ba41c688c7148e2b1a006c02f08fa0034374802f190e1bbc05984790bf217c419586b5018e068c0ae847b13b5031e643827f19d200bc05984790bf23b1c12986e90be21ad41958381001a1bbc06389db0e7205741c8847719a6157c6c9814082bb04940a7d2ef0251031e2bf81408167321c13f8ce90dd239cc0f8800d005e1bbc23d849d08f234641ec85f10d6a276c5d486e304f90036017847d04fe33a4643802f018e0e0405986c90dd211dc980847b08f20e0c21585f90be200346c9832b0d6a174487e8141034615e40ae4141864e4ab2063cc8704fe231c059890b064e07c436486e9005e123435f84772602199c23d849d08f210ac1c180850be200346c9814f0ba22fd487e80c70a2e045c8f48140805f09fc6438d87037e0e34333867f0d0a1c34324839109c600bc2de857f15d21644195818b1a96054c00b80bb1191062e6c383271f0500be0df827f0cce1a141c8867f0c921c341c6802f1b0e321c377818b1a9617ac23f848507e615041de832b245e18665c5855e8bd71ba42fc85f106561ad41de89db0a8216540a980170176017c56d43bd824a04a4072805e8317321c13f81bf0cce138c33f870d071a0e046c38327255a15fc0c5847f07e602342b18d92831706fc1c6802f04fe199c33f86490702321c6c384e3064e4ab42bf870d13da1ba42fc85f109160cac2f583bd031604b474044e39b0e0c34129833b09c5062e0c5832781a61864503837b06ea28220c5c6bf23da4ab4968857f09161074193858503161ef443d834314991ef648c8b6b172214bc5ad4327864e21ec1a18a48864f24645bd8b6716ae41e455a41bf985e1ba413f8d8713da2b1c0df802f805e070629d81a9109906fe13f8d87190e1ba473981f112161bbc333867f037e0e5c32480851a320f640e087bd0be22fd408783268f7b12141f780091abd0c9e5fa8105022a36020e0c6e9022e15045fa8e0082bb048c90e84e0805f1b2413f8c870dd2057433393010d0a19fc12d802f01da037c4fe85f301f217c4193800f21f900be386839101661d540e0802f02f6490455187bd008a0d5c0a941c183820ede25a83571cea3cf424084f08383361c6fa8d931f05057613f86e90cce06fc1cb820d02ba043c87e833507de269a0aec6e904fe199c33f870d1b0e242c980825b010a0e5c64380b30eaa07046d285f1090a031e73a814f1b261bcc0f880c71fae402c0ae907283831ba408b8335134e0edc0e04e7586ae3ed46f04e7385ce094c76383329c03199c1f985f0948f190c5234dc3957e198c6e18ce922f5281e50f8377140d37d630b80d293db190c331867e92db1b2437e84b50d7505060c5814112da18644f641bf8dd206fa271c6e909c617ca6f6c55f0e161aea11bc2371941299e533852114d536f6384868689c7174c2e88f6487ab15dc27184dd09b60f5487e44e38aee12dc8b490fd07ae138a6d2c5d30d6a174487e84dc9b27188c30b8a1115210a9e1528a41054d36162368ea308e5360602689fc9aef005c03b8c688b631c342d8867e8bd71ad42f585149ae3192474c4d5f84fa10443d14d1da0a2137268cc6230c2e14a45364cd38e1a1a02663c617169d321e3f4827e988b185c5c347e985aa25a4124803d04161ba417987e895d312142fc49f78c2e2e4245ac05d04951fa64fe8ae884ff185c13f4151817605423d2c4af0b120ed2368c0ed19a5148e177838d1cfe408a13fc6ef0436148c13f86ef0a0a)))) (q (q (ReplayFast.packedGroup 6 0x36e41ec83af076211ec22f855f159a3222493c23f07de17e43b4c47d1b7102e6493813b0a82258c09480b9049a3dcc70440b98276258c11f821b03d6150407980b913fa1da4704496382761412403c5411c1119be977830e8cd70b9c3658539801e008a109c23d147904ee09d853923e21ab4850830b008e47cc8e282130cd61be42d0811d11960e6c95b8a79100e258c22e8dc70c6e28f44d583fd1e8219bc9514a3d844e159a4b1c62708fe42e44d584091479201e17c880708ba122e245823d004e258a403c23d100e284a53cc4a3071e0b5c6fd90fb1c5914e6954853894cf0b5c2db839a94a70c2c1948122949b0c6c56f45678ace3c52524c217049904ee2d0813a942328f41fc8a10947b3c7c79b86291e5d284679c8f410c523c824b1c3490fa61d044b18951142106866c783490f9a48c450681c501360682504c2c90729201e3a084258fa60d221dfc04900960c3a09dc13b238a086417c852706921f3c3e993790e821be48f888070cd61aac35386ad0d5201fc07990a10616047c8d2842508f211dc1df44259426109423f8dc8884b0e740ff8a090ea215f42a184249427254420b84111f7d109622189ab084a102479745398a72047c18741c59da63b5c5dc8ed48277471422e83d904320be429381c5069201fc1ef87cf0fa600841ce83af26f21d0409d49ab9e9a3d0c3148f24827707148e2821923e61be48f8866b0d4e1ab4185811d023e044c10b826f1356110409d89510917105c2028fc682772f0c2458543084a3f947a38eed1e2a04ec7918f03030a0af4691448b8b2e122a508cf9907fe3e52506cee51dfa2ee47784a098c9e01fc0ff4a0799ae162467a47b9a37a1ee24fac25512891686907846f0a7e14e405b85a093b7123c64249ab88c2117c3a847b9999a16243dc48c1a2da23024c7c6130c0e345a4c5c11b124d10566888cdf082a32da400c80113fa2bf24bcd19512f11bce38187e11625027e04f86f2930b15dc858497b8a6212cc7b1451d8a3a2d9c2908b6a92f315d40d280e90a763fca4b3c4b522d63782442c53b0eb903be37f80ee8ef315ec4b347498dfa1de20c6c6d70319070e1bb81c288a71bec22940f98ba603e235fc5751109128625087488bb71afc77143298652176a2c5c4b7131507d661f81f48a071bac74540818c8e020221bc6c522010f1e281852915e507166608c9d03ce0b3c0e2858a816302c421b847b0abd08863658f07078e0882079cae501e51d6e0d1875a90f70d0443d495394620dd45294949834e15d44bd8bf291930fac2bd88c88cef19545e043eb83460faa0b4c1690ced23260d1808317f521ee7938b4481e73a1c00e80f2853b0a7404145a183523822293c1eb0b4104be097897906ee263a28ec5270a3a2de243bc1a9025502e609580b9025121ce355854d22d1078600c81e119b1202e3258ffb1d85074e35281d28fcf38b48d3460d8c1a0cfc1a08a2c8c1b00343068a3e846f414c11b47bd89522832399c2d5049e3794126460d801a18341a18b408de707e418546d38d0a38342fc45eb90ee2d3c1bb8aba837f0f446a1418b8d2a177a097c37f06f22aba07fd1cd19a5025e377812f043604bc2f580ff1efa025c60a8617025e182c68b800d180217ac07f8b211efa025c35f8015187a0b8454a893481ff00347be80ff03ce0b447274097812e02f42f54097837e1b4c3058617025e1afc65489f5164231dc29483c906fe31dc39987bf083a062c253809719a106fe09786d30c16185c65489f5164231dc0df837f12b11b4e324812f24123df2367c60b0c2e32a2315c3c918a517ae097860b0c2e0034600833f173500a63268028818715e48ca80e903460604061817a825f17ac30e8617001a04bc05e862a8bd740342f546278fce372230cc531096615dc31f90fd0ea917ae09780bd0de617ac30b86230c32424c5154619867e17ac30b909310e517ae30b86230c3217ac61886230c2e18642f582d501a61afc19f89f721e20e0436786490786189c5ae46cf8da61a04328887a8c33185c069800d159e21cc4d5861918622fe230cc2d50c2e003435f8d35111a43c41c086190c920f0c5e38627832e3f1230cc6810ca21b3c38d44578a6a1d72142c37d12a5070e1bf837b131d04be00686ef025e141430b861d050a301440381c2850b04bc30b861d195a0a1466a800d0c3a185c31586ef0a0a003430e8617164a027435f86271a0e30bc90784570e7e1e84174912301ba03ac0f18dfb1c1a419c7168591004610dc30c44578702115c6024627801a185c30e8c050d7e34bc7288c410fe2448c1bf8626825f1bcc806812e84f715a42a5412f84f6188c30b8285025e448c174873f0f4203348d387bd142629b453d8c7b12dd04be14286171016188c006836b025e0b8454e8c251425202e00686bf17c62b3c4399093078630c44d5819717f20dfc7ce427b8c46185c00686bf1016424c16a8c310786034c0cb86670d0a12346ea827a90f71afc49e47bd85d2428439f804701ba27f41e182d501e6073c26083ef086e199c1df86810d0a11841ec42858f7a0a1400686ef10f6141464e838f04c121ee80687bc850b1ef430b800d201a0a12439c00d0c4628f23dec00d0f7a21cc636838f10f5115e22b8c4090f70034377861d0c2e43c404e8c05164a32b46978c4090ef0dd41bd8adc90e7) (q (ReplayFast.packedGroup 6 0x1bec2e784308177114c24d80f91c5e09bc2c780bb05f502562488a5c800b039c04a8005061e02dc39740e781ce0012115c2530f420e3a0c8c3cd08d102e605c840908223d2204ac0050346039c04a40fb8cc622445588abe81f30ba47168e2e81e7198c2fd4005817a001204cc76726b9001e23f822a800b026407980f9061e046c1e18325043603cc04c80f9061e428408d800508fe0e6c1218604800b03cc18a92bf013203e418786cb21421adc00386fb0d5a047c19287a102360f0c17582ed0d7218940c8870d0c8a0e6c278814b07b2090c13584590b2e09fc0028fdf065603ec204859b06c90cae86691411fa61a2488a4315813203e418780f3023613a207cc0f901e509fe251847d08ee014a0d0c27f1e26178c78e40f38132149c079825321422b941758007062a092a0acc3d916e206ca079c099000e03cc321920881e702640f18527000e056412681a101e60c562ea82170cd20fbc21c85f108661aac52d41a183c606844b4821a834347cc8e28a4882b302642938159034203cc493821a838b11f423b8586834302640ac823f0a4e001c2a0845307b203cc10d81a107de189a0d0c47908fa17e20acc0070b42026429380f3062a1be48f886ad0616044c465811d073a1aa48e286ef047e4adc0f381e30432189417c815907b2371c22e84410c8a10cc6d481b3091217bc24583490f9e1f343e8937924621e2c2138a0d03423d142cf8f4282b31894313847f090e0d2432087cf0f9a1f443e987eb26f248c43c587411426283422181c51b1e026c213819d02b23be218ac4a308fa10ca04cc66f013103ee8b08c851976253c68a409981f6001c04c90a10f423a243568dc304f1026607d809901ba03ac0038643201a19940f942e38c8619fc15ac4770c71084e3218b3483e737bc11040fb8a0a3a2407d82130e7e047437c850481f7084c003873f008e037404581f308fe03ec115c4870c8107ce0f98213000e1cfc02380dd01160ba437d86cb01f60dcc3dd8e091c5a1504158856907b21c3c3238a670c4d07ce10980070e7e011c06e808b238a03ec15a864703e600841fa8213000e168411542b5835a18ea115c73f05d21b2c07d83731c5a1d241ec84a30c4d084e10985048453088439381ac8443022c31d42138df247c48f986ad061604743cd40b9a282105c799404980920f7a003c0b9000e073e40380f9816e262c1ca91d301631cfc1c740078172001c58b90a105d6026407582531d0e1ab48f8827907de074a003c0b9013203740238307000e330461890f107860b540f1928b023a093416486f91fbe02c4524832d0cd6088458840b185aa0f0c0f183071982011c06e896906d60b8c8d383ef0cce073c3698cd30161026618586ad23e202540d48541082902565298396800f02e40668047000e06a408e810f0df23f7c806928b012a0e54455863704f20be433385f917ae0f9423c83ef090a19fc74387a30c92416c1a2840a812b02e4003811d0df206a402380cd201a0e4419d8991012e2a6453a822b1505001e18380dd008e02e4365839b072e001c0948e09012a1be413c4095865e0cac04a867b013102562f986af012902662438db8812b17e407c8538800f02e41cd92b70672469400385a101ba044c15a867909ea0c1c10984870d964804114804705f2189c6e38dbf18ba02543768311012e122c04c822706290ad636580b90736001c19c92010452011c2d885bd090a117a114c67d1ba611dc6df421381720ce41cd800724021b2c1098229090e02e41cd8339000e011c90086cb0426117a114c5f90b6212142de42138cfa19ec6e985f908fe36fa003c113000e1502059c67b08ee084a003c0b90736471445491f10d561bbc95b8339234a011c17c891d1c5a001c22f847f090e121405940999e260ff478b40079c5a150c246867b08f611e424e8477009e222c1e083db073a001c04c8227045209fe2f286e084532a4c13f8a6e81333c6c7898f1d1dce159c2f192cc800f258c2028229056a026421282290e82001c4a885e51f91258e5e18405203641f487590e921aa02640c2862908520ae4619488b92c62844445803314c225cc50b806f1db5258e4b182250066101487f8a4d2051258e202841121c1247605c91f3072e0ce48d283071bd1117e22f86269117186c3078d16900f0c3c01d811b0786017a3b4c2b90ed110568e984148ea7011c3a9427b8dfa09ea27ac129100e15021a2c1ff044a0d1418d888b14ca295c27a8a5888173c64873840b21e90d161128adf068a1f4c3a089511f5a102c7d94807a456419c2a5476981364932337d2a90cdd12c62588ce10a3632e220accab024d02e620a86f90172027222fc91d07bd105605c809d017214fc8e291f10d5a0c2c06688cb0702263c20a43b1a3a60b9c7638113066d0c561a28adf0f9a3ba418a8ef28173025c05c413b9ba6126c32740b981724284175830f01d60ec408d805f1d0e04ec1cd824308bd0ec605c825302760c3c07590a105d60ec408e850504963a1c10b83ef0ed2269a1d8c0b904a604ec3d08807071e30ba05cc96303d6078c0f380b9241e30bc0d480b7047e294c8d283070276086c0d48c2f14a6037401185d107de17e4595847d071e122417d40b992c604ec0f580b90762046c7ac830b15ca117e10d83ef0c090ec62a08fdf03d6086c07983ef1622) (ReplayFast.packedGroup 6 0xdf41bd898086d72acc1bf899286cb046c3aa43459ad239e219dc4351b5615b4166848912c1096612c8950808b020402282a8866f10d46d5847d151103ce32180f2865f315c0378afa865b03ec282432b88fe1d7a193ccd719ea347c5d58c7c864b14c4391431592ee29940378a1a861f08743a2430d98fa33d42108d1e8617299430a8c84853b29d465786151975010e021829c860f2bec5848519163d0bb61768bdc85f73f2c65742ed97d614645ff42eb864e2a64541851914e90b9e65383d118e90b2624d918e84ff11bc10d422b8dae1b5466842258d8226da03fc07f190907ae0f58d1e80173e047ee800a843b020402082a8841f01bc48441ff8b9e217c8bd85f2800f389400341f5890e4bfa0f9c12b0d9e182c31541eb9886095459341e7828e15bc260843d0ac9079672d8e6483c71fbc2e587bf1062131a0edc03918b5074e3b78e028343195465d412b8256068465741cf90e202720dec217049506861e483cd18f904ae1e583cd18ad04766148bb71611043e37d8712818f1bf406340f9890e11fc01740eb957e22443318b9281b3344c2c28ce081772cc41bf8a0281671754320409f8876036203fc3d1197500165998d29189e304c6978cba8003000400282531316474a002c005039e0002002c001013e3d6401e8005239602cc185807f15c902ce000898b013f00148e58001061e046c1cd90a100020c3c01d8ae5000a3aa403fcb1d0435000603f91f7000101fe000838b00020ba43d4400f86ee1bca000c005001e14cc000807f073e02c203fc00100fe1acc850830b001e0014299809f249e282407585048003000403f40b1a01a141203fc00f035201fc00780050a6a3aca03fc00f241e003c0d480b1000a003c03f82d3072e0b5429a812b060e011c24f80ba816308ac1cb407f801e483c007807f016607b452786cb05260a7c2a582b70ad2043c1cb80b1060e03e2087c54b0d9616d42d982ec81f3003c1cb80050a6a04a473e8de88167003c907800f000a02cc29a8876816702cc16b40bb9bde368429a82fb1bd102ce03f8307001e00140f180f9072202cc08783d901760e3a087c07f001e078c02380050a6a3a1c1f6827e80ff003c03f80050a66141207ccc2f001d01fe115807e817f1dec59340b3800a14b43c0407f861e428400786ad0d7200141cb810f0b5e0fcc112400f800a472c05f800f000a01fc806809f81661acc850830b008e027a03fc505017e003c359830b2142011c1cf807f141203ae357823f1b7e11fc595821a817f003c000c6b321420c2c35386b1000a000495b839b023a043c43c40018d4e1ac4000847f0902076a059c6b30616428402381e700fe0b5416490f0800301643cc82c91c1a0002007c0052396003c12980b303ca0e7c002830d0ee60b9c36588b303e902ce002800f061a094c04f800f000a0c348e9825303c62b64084823f0dd602fc2118878813f0cec56c400f801e027c32483a1016603fa071c21d1da226e206ec0e3160502ce04f82d501ba09e204fc09f017a02cc06e847901d6068428240eb81d6011c42e80f881d7001485082eb01d60fb474340f9884602e2059c09f001e11e407c830f06164adc059847f03fd03e600780bd013e0374282847f059e488411281eb10ba11e40ff40dd813e0fcc002409f81ba003c04f8279000a0f0c16a90f10162192407c84891685038e2948ab881bb086c04fc0050dce037404f81d30616011c07181bd036e17da0e9c1d301bb001463680dd03c607ac071830b0c0a383439540e38d960c1c63540dd800a1b9c18790a10d72076c24489a6813f074c850400f800a07cc12980dd041e1dcc002809f094607cc12991d3061a037400782e70d962b642f484f705d9003e17386eb0d96003c25980e32189083e17380050dd61b2c007830d04a60e7c0f18023090a12fc3f983251c4507ce0f991cb000907ce04f84a3000a07cc10780dd017a08940f181eb062a0bb4192c6cb09fe0ee47434315800a0fb457241db83b61452112d0a104960bac10b420f83e6001406e83f1041e078c0f58e86841f0c3c85080eb15c9037604f84a3017a03720d0c1a1061d07ce04f850483b7044c28541a183c6292204fc0052396001419282d505a6027c375892507221bac12983b11d65027e19282d5000a027c1f9827881f3043c08e850c813f02f404f80dd87b2189a059c3bf15e9027e19280050d9611e418a847b08ee02cc1c880bd0afa140404f873f11963a9a059c32508ee11f423d867d0d960c5423c848d000a0b4c04282d509ca0be41cb838f041e08ac174873f109a011c06680bd01ba15f40f98543097614048d28753025a1aa419584f911160f041ed839d0166013c4b1822501f2025c50d81db14c902ce23e847905aa19b40d080b3044e3c4c78e8f0f05721982195c47708fa11e416a832b047a025c20c8405155644248a6862922a90cae23e847905aa06841138f1908023c4a0d0c09703422a9a192c0050d960e6c195825323a60c341738109023a0c92195c72b07360014174873f0f420474087832b161a14346d984890b2a397416187e6865711e423d850c864b1bac19b81b7161e2b9a07cc3250c4603e2192c9710c1625da18ac1df09450bee83385c085230dfc037829085db36e445880b98172106420684131e6109fe58886531b8903e63078a0081cf))) (q (q (ReplayFast.packedGroup 6 0x2d5209dc3cd0495049628f91ea81db06a4494825a801703b4618800a809b000429a875d0249002e006804d01da09fc3f486e904160bcc0d4892908de002c24d85730b7a1224574400b8352297c00083d9025604ec0a588c3010a002c4b588b501e904ee52f813b01190abe325849f0d0d03b615780ec86670bbc1c6901d12510abe8f98333001a0cd4157842304350abe00082ae8757378c5a9837d13710cd61998001001a096c87c821a8667000400689c1238a0abe12d900d00020eec1ba871484b7096c561837716a5096e1bd837515c503b6006804d01da47cc3f482af201a0004300833281db0cd48e5821b0c2603b20f0c1a30a6503f61ec84a30256144481685cb01fa16aa076c00d009a0cd48e586eb021245cc0768517099600045d6825b03c10cd619a91f304350cd6026800d00021b048e28fdf0996220440a8e19079a07845c140b589460f642a080b486671b04687859d079a0c0629281e2855f180465a4271894e26540c141f9935a07e212dc3cd1975092e29282018daa3f8a0fcc24b00ba27f43c841e18d82172c18081e28393123c23441ab8a4a042e253875881c72e644298b748183479410d40b582563f7c288914080f31e7c3e98346809b1e240068079009a02d480682d501c615dc06040e38fd2000424590f903f22f2c3cb8453075502d6026833302150136006807904b6013405a900d0aee0b54060c649093a38ac54440b585aa02d432588c7084a078413a40b58fd200042458bcb21f216bc05a870d076e0eaa026cbcb001a086418883470f9a49ac3e7879300f2030416780e3043615dc3aa804d0b1609dc10c83110bc21ba410582f3041a26b40118597159a06ac1008ff1241a42a2071cbcb04320c44251851104361784374820b13821e5c179814b08a6165c56690f722560abc10140c1801a2f2c12d80790a96086c5e585770eaa1b04374820b13820bcc071820d159a1fbc41881c90396073c1e080c083931b04374820b05e615dc3aa858b04e2072401187f50d160cd41c086930dae04722a5c079001a2f2c28884a304361ba410589c10a960bcc2b5814b12cd096e00680790b42403432184f504b616be000848b05aa43e45e580b5076239d41d545a19796086c2e78c5e8a97086418883470f9a49ac2f0820b13821e5c566859721ee1f541009117035609aa288d16113b63452263d1ed22da39ba22dc4e7091236aa085cbcb043502d617884b30a620c9408580b487571b0430083ab1a1d0cce06f86d08183266427040798a7203a422d858b077201e456a90931f22131c06081050666086a263c57903461b2437e83d30a961c3a22dc57901d2068c0bd83b921263e449498c71137e12e21d5ccfb1902337424787d8866b1ae486b88e08667082c871415782ae4c1a156c49f05ad081e0d189291a0a0eac2bc81a301d205ec1dc85330b164904091922f071a142c00a413b8eba15d40d183c30dfa116c2c886a30d6a3874472849b08ee04ec0ed864122f609ac0dc824a818303a42c581a30a6615e40bd82ad040e054c3dd80c100290bc617884c6844319440ba420d8d921bf425a807b041a3e8472690fc841b1b2437e84b500f61fd4177880081e7224423f80f28327064c11041e98dd22b541998335041a33f2026c1e900ba0132076c3f30a2101ee37e86c9096a06d472690fd1365013603d80ed07ae01322cdc30109a1051600b814501b641722c3c0fb04f101261ef8049108515f604d86f48acf1914296c4890c710d66322857b0df60d64296455b8af6377c0be80db02a511ae322842f08fa386a0b6c57b08d605b22a5c57b01d20ee40bd846b0972377229cc2cf0e5d14ce07288428a5b10d4462452989361972164c1a70af601f40be864d0ab60b2209cc57b00fa069c0be89490a0204e40a9450b8a162f22046c1c3011a054a165c4b509ce11ec16545278b1e0fba28ac6c103ae45e212dc6fb04b514362e284368a1709a47f742cb896a0b2c8d745018df619342b9870f0d42385a1eec7490d4219946d5428d886a0b3414686b507b90e7e1cf837d073e0dec4c144ff90fe2baa27cc41d1a7513de35b8e16898f081c486445f87a2133a143c00d050e131c000845e898f00340008287098e18441c544c7850e131c07d8096898f0a1c00085ff0c190a1e0068001098e0a1a27ac643186913c61e58c52898f0b5404b84bf8c86481a25bc1d700de3e7a092c1a90a6a0494759810b00ba03d2245d0f9025d092616a824888bf31cc4dd44198832220a22ec2dd0509114e2b589668393174c0e44443896e18fa218c6d716fd032e2c580ca837f1b0c0df442780021d3a212c2d31015107e37e8dec87bb107c1ee421d8dae412a040c57508b501160408045043a005c1ab8e170d6e05342a34423871a231a20cc37d06ea26d215bc6c90df6191c15b44158ed61db2205c43b00d90fbe29a8e3887db19446c843db8dfe3f621dfc4b30a623b2a1dcc57911f50eae2bc83aa811b023441d41c3834e15d46a3414f835204240928535029d04be09781c306fa25f20e4c2f103910ec623d833189121a0a0edc11f03b509d61c68274816b04240939069007e2bda008c0b5002104960d4853502120492060c38d04d2030419843a18f76408c4668e7d06610e2e43d838a873f2adc1bf8996873b0df439a438b94860cfc518436b86d6) (ReplayFast.packedGroup 6 0x1db203dc01101820b448f9807b00160ce446390f9032e0e041d58c431a122e844fd82f10f2e32bc0e980d101fa0a9413a8424818301ec060800d01e504068eb89e681e701ec272821900160c44079811d1a4234245d08c7d0926053c0f589fb0212068c1a384a302560f643e6902d211a48c408041eb995e34241be8958829f1e5c03d411da39601ea079c00b002201ec8e58d09174203cc2c681d301fa01f40d18d730ab503f66218caf13f6100c6b98cf481e70bc430c407b801a01ea076d00d002101ee0088a5f00f647cc005801119ae47cc0058d09013f0ce446386d7032e0e042c2851f093101ee03d8a5f002101ee04f80ed00f6003405a409f802214e400580ed0516004416791e5238a098428b8381071a027a076c0110a722f2c238821b0dd2082c4e082f30296114c07e407b8022297c008807b0c9a15ec03e90dd23e6086c374820b0bee0bcc2e881f880f7004432680ed08e201ec10d89c101fa2704374820b05e6052c37e856d1cf20aac351842d172e361203dc01101da11c4005821b0dd2082c4e082f300f603ca07ec00b01e7003466b89fb18861e9467a40ed859e002c372920323ca4714130828b0a2e0ccc1c0809f873610641a2404d8b0a12541dc4011801a0134008814f01da1ba4008804d0016027c5d08b27154207440d48929188614140798d1f03d603f44aa84eb05820e041a940fd801606a44948c4305ba335c3c489fb195e146c14240ed809a027c13c40c18c3e14d4060409f88de0042026c011013e1e2402640cf99ba32d484c8c80813f0044237821906220d1c3e780ed001611c45d0894d1296335c36b87f110321e24657851b094e09c48d6818302820e8c09583cf019e27ec39283b70b9a347a008c00d002100f654f8343173d00468f9800b1a1247cc0058ba101fa00f436283b5043247cc0058b27153600442c68c4305ba1e5c657811d13f615bc4858381013e24d468f411d964e0dec36280d108a100460058b2706f61b1466b8011096232ba008c00b19ae161428f8b2706f61b1436484b5040e092463e8867002207ac08e917923c60e0412043b581fa002c8f9803d043207c42388ba1164e33d454d837b0b060ed465781d3221a31f4324844d0b1a310c201848b13f5100e0688402889b165c2a090d0876b002c67a820713f611742c18b2706f612bc1248c7d10ce0ed4621440388062e8a01ed1f3001600f45d040fd81fa47cc0058d20807b47cc005803d1541092628f8bbe807b11348f9800b08d2125c8f9800b195e2c9c1bd80fd1a421b1416a84b119ae12e41248969041600f428144b9897643e48f9800b164e0dec3628d1b0972190c07c85950e7112e60f58d1f0b92196c4a244b19ca21fc224bd1f300162c9c1bd86c523e61e5c00582a919ad11368f9800b089a2e82245c4a91a7e47a48c083c1213511368f9800b154203f48f9800b089a11a628f81d308bb1e5c66b444d801633d469082d50b062c9c1bd86c51edd03f6310800d01fa47cc0058d0881fb003407e91f300162a8207ed1f3001603f40068ba081fb113427291f308e2002c6fe89c1041617ac084890d14e21e5c8b982d90702002c18881d3092a19b430e87f123d22c9c6218347195e20f42bf8583126a1f3467a8d1f2462139c07e444da3e6002c238849508ba147c22689c10bd62eea226c45d0a3e1254226837b1775117630e8cd6889b108c59041ab8a4a161472881ab1b32224c40f8821092e2f0497e88131072197c3a185a501a235fa211c5850773168c2268e6a868b065c8f6916d068a478c7388dac868b341c5258d02855b124468342ab8d720d12145c6c30d8a2db2046cb7108e5002e00091f3001a023400589ee8383034438188810f9620541e68ff6811b0a2c04691f3001606a40cac3390a09023614581a9125247cc005819512aa0ab46ab8505091216444e7808c832b0a2c8f9800b001a07040a78194838347cc0058504832b15140d489290556070421185c708ba065409585df1082212c96887b70f960ee222ec85110ae46cc3db84b8884712c46268a0319c2117465c41c1893e0702145d1f30016003414589ee87431b048f642ab84f21ba4523428b8516068c4948468823b1cd444692fd18520b7408e428ba3e6002c234828b08461412145c00b08d247cc006854b051642f437482788517002c1c683a10b1a47cc245800d001647cc2a2838d07421eec12886c12022132c15587030c2a08e43db828b1665122e21d889104f111a68f9800b0a0a403400591f30a0a122c23444b98fc20ee630d83b912ed11a6006800b23e6186c50d846914a90ee650d8a550f1e2aaa103c1a312520ce42bc80e90772081c0bd864909724a4c63845239406034465c42eb996a034450040118df610d422d8ebd11221adc3548010855725dc1558a7505d62a0c068818287430e8437485228a97381462a453381a229d228acafb01a22632265c2ef0dd2173c4b68522891709e437480f288d32aac1e9c25505ba0dec36089351cb21452189c19721650aae1be837512ee0f4c52a42a98b0a1b5c7ce876b2569078e36081e281171b041e681e280ef17540a1808b135a01dc15442a58c8e11a47b081cb05560a94034825102ce0c4c59e44698f861f249688783167a059c1288069063d0ede32291b1093610bc2b38e1c866b196c437427f879a)) (q (ReplayFast.packedGroup 6 0x14fc2378e0900be057400b810c857b0af455643378b0e1412199ce6913ee47145cc432f8caa24620d9c6c7036505ce3628172861b002c19e8c128603002c5d98001169a0c0419f8c3a86031be48e58c210a7a08c40008b4d23e647145d98c39061a2044180430d984208c425384370b8a30da180ce19186d0bce32a8080823b047456b42f19746160c23242eb865e01bc88242d1867a2e3a164c65b123103060608b46857f002c608411d823a301a036c42d0c9215b437e870f093a1a8c462806d0ada1924544406d80da0b4c32483b080db01b42b6855f0d4619243ab406d851a43ec03641038dae129c081410980160422057c6691b3502a636b8585094e14643618f9d03062eec3f8886f256a061c0548823057e02bc27942bd80160e2a118c00b17a600045b582c9057a329411885fd19410af615e800116d6002c5e982c9037347140dc42c9867e329a15ec2bd00162f4a15eca6b00020cf45b542b985ae0e6a076cb9901da2a62145cbad06ea313a071c51d01c508c68e28ca284070d6400a41e19b6a2eb2062c1e11a4e403406241e18c26346a07ec375019f1b641c28f8a818b002c6068b2d018a28041bf80cf1a1e078410d80fd1902219c6248203174e1b141ae91ed15da33ea101c1e1043603f464088671892033c68780c51402002c6068c1706ba33ea07ec0fd1a36033c687848f0d8a0f2c59680c51a8628020f0c0fd1a360314175800b181a0b6c17c8cb50d862804596837f0b3a08c2067cb2d018a28041bf800b181a00045d386c505b6346c2ce8789019d059e5458f550545033e1758230818b2cb4062837b01f9031607e8167019e069c0628aa707360766009849b1c39033e0b381d90eba14ec06741d98d8a2202067c8150eba14d4067416782ce346a0c2c5831caa0fb44374167830a32d45968001174e0dec36281671a1e16746f88300830b059c0bec00b018505b61f18c8e82cf00045968167174e0dec3628d0f0016303436c816d23da31248b6835919f6323c2c1838110de194421981e10a1505b636c82f7070a3e2c95a8cdd19f615fc21a897e82cf2cb46928015189203f41e98d1a82871b640be412980de1c0c5ac8785058247d40b340fd80022e9a062c33d018903260d3857516c2138c7a840c5801603f2023c047157d03064d780d117b902062c28869178101e6360828a809f184c3038b9a803f002c3b14013834611ec00f84850912425c009802d805a10141fe8f04805b425420b8f00803f122400f802d0df20b5424290cb0435007e0d1802d00270e5c16a81a300ba121416784812196013c00f8079023e377c0098d9d184e086a009d21902a615640408c0f071e47cc2a0816d002501e60d182cf00ba121486582d5009e050c1cb802f80160e3a00fc11f0346076c01c870d0e0e1c2c2ba8557072e030403c801d003e050c064802f0bb21aec27d859680f331a406283690c79013e0d1804f023e0fea027c6f9043500b6242847b059e002c01682c91b7100b60d1847b02aa0b3c10c812305a2013c4568027005a101420b8fc71d4244e40bb8886809f068c24082d508f6242c005848902460b440c280e901ca036c027812924220b3c0ec8f4d1e86359c03380790c4e2f540de8023238a31bc2a085990aea21141c7888720ea0da476f87691e4901e679d8f4d001608647068f170bf2179c18d82bd1816080c30e807883b305540d1848108f6002c244812305a2061491a8787015203a402782cf07fa3d0479c81d9057a0ae47898f2122ce35d431380a307b10b461688eef07fa3baa168c417080a40ca164c4fd021a1d8400b88c8855f304c30b8c04855711f424485bc854b32047358c84851f191454442758a2a2b0a138d00304e22a6c2a28ac284e32a8454d8b2684d7152c70289a084c30b04907425586f621ba120c53f0eb9081e2578589026107de372833323c906e637c83c302421cca0d9c2d501fe356a0bec35b070a22fa09ccf5b15ad0496005810c808f011c84981f080f701ec1fc84111e01011e080804703721cfc1354101837200040fb40fd81fa193403e85290af6069c03e817d025a04045fb85bb1ece304c09c8c110caa14d41908bea820303f4164810081fb301c07e8bdd0482081c0d98601181903f62bd86c9021e25e456b811d0d82304428380fd0b8e2ef4609812506ee09543248651213e45e20d9cad7023a1b041308bbd06ee1fbc3f888310dee20b40d989171821098656b811d0d82141c12087ef0fe21bdc41681b2840f2b5c36087ef0c0230343f8882d0dee047436486a117ba1ea4283820717ee15ec334805310be10741288e5503de0a3c5ff812d00d228d20d9c57b0df6191410385cf108a2fdc5ff891b1caa04b420e81b304a2068c8cc828e84832b5c1bd8108840f03f41ee8c1283f315b4322833b066d07ae2a386b7059907263528372832b13144e5414f8b8e0892092cc1115ae00545de837713e904760eb810980022d1a080c1a71ece304c07ec613180d03b619e8bfe81830d9c42c407ba112101477f4011861a17d2005c00100f6004400581a9067211bc282403d87920722005c00b00f600448f981a30329002e076807b0016472c282400b80f6002c060861d007903068f9800b19ae002c684858513f62e841be8d2108e2049203dc01101820b44157800d00f6424c06040f38202) (ReplayFast.packedGroup 6 0x63607c8055007a045c03380631272038448f81ef1052208440a85191b4638fc1fb818c82d7019c031805501f200f449c80e1123e07bc41787e1033e0af208bc05501f200f42c1893881c3015407c803d017a23a4362893900c6019c20791c101c222bc1be91ec81c3015407c803d017a23a449c806300ce103c41787e1033e24044168893105620cc2c18065232a03bc496895f064205cc73584ed0ca2234c0708d9b12b500f6000800304be237437c853d122a472c49086c700c201942cb803d0b0a394448287df1126067c5e092fd11ea19441c081f71fce0e541cb88cb11d6229408b8c4b01a205ac7fa425f8df214f400191cb0a2e1b1c031806700c2097c41787850fc20d140cf833b06b2244c7258351058e3f9c4504359a3961be429e825f104e20dc28b8063082a2b421a2c25f1052205446d88d9095e2cbc46f433b84be20a440a88f309522cbc47b425f80c6019c0f79165122503e602a8943125e03e48e5892281f31be403180670aaa20a440a853d0462386449d405580c6018412f86c70df2015400080f90666472c29e89230462000c81b8b0b0ada229c4838351238e426207cc05500021b1c07c82f3206e2c2c2b6833b113a472c01e88a0867715bc2b5889e81f31be428b8003206e34142b680f90d8a0df419d91cb0552244a19dc6f90a2e018c03080d106a21dfc40a84d10e860b1e8e583c9120503e646c88d7239600f446d405580021be4363805501f214f447940f991aa018c030889700062c2c44d405581f21b1c16383332396238c46d8b0b00aa226207cc33b01f2250447f8345001623ba1a2c06300ca0b841c283630fc2225497e91cb125503e6363864316160d148f98c7906b2471404280e101f20e2421d83868713482410a438780ce01845d88fa886b343b42734345805e231a19dc33b0002019c03283451136235447e837d121e23da1a2c06700ca0b1c44c89190e42237a19dc6c716160bce000800284bf000412f88af05e6000c0a3856f00c6019c6ad8f97090237ca179c94d000223a4480819f06ea4b441d042c780c60194163425f84be0af600088e884bf1b141be825f11a61c0c3db82bc84bf0df436282f3123e218412f42f380c6018444b425f8d8a250c033806100ca38dc4af825f12220bcc1c3895a85e7018c032828d05e30b1c48042bd80c20194719894c820717140814289980e342467a80cf188509960118e8504c9095e0db8a40843b1b6c36f8a3e841b41ec7c7844720fd07e623084a283d30af479e41838a36060a0f2c51b20d906d61fa8021042d066e28d81408333002c51d40998096109a03cc617018901ae567861715ad01561bc858500f2015428f8c4680ab0de403c8493010219642cc84e50dae16140da81e50b2e11ec2a1806b0336066424084851d5a3a7c0338055074a0262035c4e50b3207942cb854300f211ec34683790926020432c86d70b0a06d42d38837107220d43be8805104245b4240848505121c740bf8ead1d3e0e2402a83a508521ff412b929b26ba01ac28f87c109e5079603c8441092616642c2866d211d020628f8080836b195443781b508f6122475f41b59d9a11f475d407986f207a40f282f103d207940da81f906f2000403c87a505ee24dc0548c9a83d306d40fc837906760ed444686771a3e07a467f41e599ee07920f4c6c10f4906d60f281f907620de419d81550696161436b81b5043a1b0495a886f05ee0e0432a82f319ee3044106801703d10bce0008379043a1b042c286d710de19541d092d105ee07e448c819f0152002c5ec42f18b0a1b5c32a886f000201e210ec1f9092a147c179821d070a002c60141e583ca0d141bc833b018a07e42c286d705e21b0443782f70caa2f2c60442f19a2e0a3e24a851f05e507961a280e103f20de42c286d703ca32a41d98d1683cb19b41bc85850dae1b0443782f7015207920fcc35903f20a3c05183b0851f0d142c2828f111a05fc1e183cf19de32a424a851f05e10f3e07083790d821e940548c9887870f0c36087a517962fc21e1cbcb18010a3e1a28379104e330c6a88cee83f30d641d881550ada10d40fc86b509ce11ec723828e86b30ec432286fb068a0de419d84e50b3203142e783590ada10d44e2845b0ca21a8c35586b9096a36147ef848d01010d662c283b5106e0d621dbc00b180d0ed61bc833b104e330c6a88cf48767195451443b186f2161424a851f043a168c1c288371986002c5e343a3892a0e2e28f8bba86b312548ec43458a3e0132141c70d05050af600e83d50409055e0ab8eae80d701ac0cd816282bb160c85240e9800228c4074897506fa057454b86c5068a2ab48e58a81055200045188345155a057454b91cb0a3e2a02074c2bd019a0004518815d152e0d1455680e91216472c539838107650af61ac82bd1e562ab42bc838a857b000415e897506b2002c52187b3000228c416d837d02ba2a5c1ac86c5150214f490187a70eca1aac35487b9154a2a3426e84af0e1a34c4685918107da2aa21c5c7fb06b3000415e91cb150229cc0ae8a97000228c41ac897501a21d0c40988370a4a16143198df686b329cc8e58a810d8e05740008a310d8a2a5c01e8e5114c640ac4a987f086a71204205434580163c9a051c6690145056610281588677148421840ff8e1a03fa07cc64301f105760d48f4f2396))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c282815f044e025c1388d7d1c6249041a741598d8e0564282867b03db11e446841598d8e09e2046c2770d8e02340ac847905ae19ec468827882b309dc0ac808d02bf1a8434e86c70a0a09e44f68d750f2102360ac806904ee1c2c364870902be07cc04690dd07b2081414281ed1ab10a16208826f8812359a102c6c90e161c24034827702b2057c0f9808d21ba0f6423f86c705c209dc38586c70d921b2c7498e910826111474a81db023e0a1c4e382eb1b5d023638586c90e123a8420484171d1e02346ae41f3817e1a8434e86c70d9211e41378e8f082210346ae8ea5048615042fb821b094207ca0afc40500d21c2c364870907f20ff40af8e931ace02361ec820517aa00fc046415f88020fe41f28069017e1c2c350869d0d8e1b24365826f1ab2389c74a82430a82047c2db85f71c8a36bc0c08e0b0bce057c95e426f8d922f54142826e82b301a438586a10d3a1b1c3648709058e0f6410290dd05a210145ea82f1243a090c01f85f702b22dc410d809708e6031433d8dfe85e3353c1408d48858f01a43858709058e0bc486e83f905a10bc636386c905c30a1c09542d19c520a0473042c79c4e0a0472f4237846e0bea15ecc4f0caa313215bc3d103c50ad63638f0a850b1a84384847d056909fe18c9130817f09ec16a86c70d9602fc30b861d003d02fe142827b05aa09fc05f90d884ff09ec16786c705aa0e0413f800b0d421a7435286bd0d961a8c6908ba1164e301c684837b0db23e2c49e92b519ea19542bf841f0876347a05fc27b059e1b1c16a827f0d960f3405f8a190c261494136887506f6078a13dc6c700761b2c3718aa1146642b4005827b079a141419682d31556286c13885c706f60892142c27b07e60e5c13d873b0912234213fc70b0a6a0ef213dc6c704361b1c16a827884c71b8c13841ed882e3a4a078c1ed01e1035e17a80d684bf348450288750509094e12d801504d508f601d8aa08027004c39742398a56149464f41bb99a206ec4ec81a30736186c3098a7d05aa336a0ddc239191a00045be80d106fa06ec37c85171ead08e63ca81bb837600045be41bb818a002c19f8be481531cd41f340998d9206ec04c90b709bd000e00180a88157000c055423380061c92113cabf04f108562b485268213043409140a186d2028201dc03b02120d04113821500021ebc13642158076089c8e280010c1e18845d2403b800200ea0a4c9fb1a120d74621403d879609fa01dc109044e0d0401d91c5208500ee10c800b042a086401e864b03e233e402f803b243a19240848227068205241ab860f018a2e6c37c8abd09e20464696403d8212089c1a08149134a086480681f119f2487402f803b06ae1b1c8e5871116160ccc3078b7d1736267455e8b6f183200f2113c343044d04261198711021108ce08486ef044e002c00086f9066614dc29e91c516722cdc5a0813b167d042610c8233021200043714233868608ca113c233238a0cf4005861b0c1e30020a4c2270682052437c833d2085089e10c81490df21b8c00582268293086437181492086086437181490467002c19e82278c36301a0a4c1490016472c29f91c5184e08cc10c800b042a089a119cb85067a160c2c48be0844f089c119823d047242a478d80b721b50526129833d029200045c3414984a60d0419e800102921be48e5853d0a7e2ddc5b48333079a092c51042538016094c5fb834300022cea129c00b0df247145f88bef239614fc29e8bdf17da04ec5e841ab800606aa0f7c2db145d072619f8bee833f09344c8900d0c0e03a20c6c4950b5505ae2998a3282a32a3c0a4c00b05a22fda08bcc0701f30cf455040e184da0c34074407d940a1954501406780fa2fca032c6c30e05018e5b289a100de2b0a030c645085e11ac31c40038002002c001861711da0cfc46f40558d821c0a01ec51907cd000e01e8711129a0bcc001895b007a098c42b88550fc20154469811701c224041ed891e80ab03e415e4003857a0be4001814911a6019437d8055115e00f4031806700c21c3c06385711272247c0f7882506a1019603080650d961c2436488e9123e253407087b51c65052602a88af007a018403282b70c8e247c07087df022e2404280826702a2031c36581c91b0623a40a48e1101a2369a0a8c911115e018c0338061127207bc417878506a223a470b830f0b86072c4a683d11a89045e02a88af007a018c030806506960de40cf835f06c223a41c082e10d9623c4063825323a605441ca92b705263dfa070c055115e00f4031806700c21e0c416835103de23a413d893880ab00f4031806501c20004474805512b624fc3508e1705e1015600088e901c201541c0803d034e019c032894d04c6215c3f0819f12020e3447886d91ba2257c32582d3093e0cc46ab40f980c2019445e40e191a600f42ba81a700c201944a680e1116e000400588e911e20dec71981d705b61ec48d98305019a1164907853500260fac70e849b03b5038630d894c80ab13ac01ec05501f200f40b5890100ce018c49c80e1123e07bc4168893031a24b42c688f1191e0e0408b88e92246383c716873e822f019c031805501f200f449c80e1123e07bc4168893022e05ac480818d125a163447886d90e3219446478381105e1e140308351115e068c12f8cc5063a256c3f1895e84bf234c031837b0421) (q (ReplayFast.packedGroup 6 0x245d7418b801221120afc009119d05660048fe682a300246ad414d8012077a09ec0090e1d04ee00486ba824342745f1411b959a347c69091a919ad040e2b6805080f30024849875d09d6115c2ba801303b635b40e183eb2422077407280db108a071432740678012069c0338a1525ce2f3a028c07900a2040c8e28cf30c0e33ba081c0510076002c03c81b9150d0146081803b00a2046c0058079027606e4542848f024104ee2ae8078824301e401d8a692396064453b405180f20904028411b80f20144120811b00a2002c3d4411b8012040c03c80512056318c6288c65079a046c62c824b238a319a08dd1cb00f1040e3ca80798206002c03c41039d620004028909302a1023e00482de811b002437f8d8880a3002c0288079011a184c67a40798c2e00041aa4051811a014475a8d0080a3023c000808d027a014403c810313d62fdc67a8c9f05b6034408d8ced02422c5411c83cd19e200dc0a8881b039613a43c2831316c104860688c2c823702345fb82db13d6327c068861b0c020f3454780c505aa084c67f8a2f14be2c5208ac3d10316117a081c103011d01e604780790207185c0e44079811e023467a900d011a2c540eb8bf705b6000409e805100f20b5436c87ef110220c48d98305019a040c67f84f50c020312081c5c710e245f41e084a501fe1382047c001011a31145c7408d8df214fc0008795239602340478b7716d247145c3813b1711023e046808f0206472c65f8931238a06ac67741038f2a325a047c795011e47143008c98811f014404683cd2396023c45189d503560452047c6f90a2e03442e5408d8f2a472c000833313c22fb41188cbd0d8a0b6c06891c519ce33941e6810280f300ec5474051800202341be8b87011a0df4028861317190146046837d0c2e2e3c03c8051073e0df432581b30c36289a046c39f011a27ac4f1808f022b47144f2408fa01a17f44f4408d801626a419f899680f30dd474b405193620df45a5401f8bae007413480d705620532006c3d104490026047800d00121b1c3648709011a1a0c00f8051007e2174468821a803f023400f8517001a002438584070736461c08d80791b6d0146004920f00a1023623c808c80a3007c006800900f234cc6d7401f811e0024384868100a2003408c808f001a0024350869d0d8e1b2c7648e7b043619c42f885f302b23d6474a8e350bba007a028c051011b023c46880090e121a040464051890a023c00487090d02014434e86a10d8e086c23c85f080a30034004805102420e6a028c051011e002438486830d3a1c2c35086a50d463b2473d850f0b723b1475b8ea50ce61ee423f841e80a3023c1f28dd911a201447648ddb1d8a13bc2f181ba80a30f946ec800d0e161b1c36480510a81023e004920f0d921b1c04785410d360032047c00d00121a7436386c90d46023c7ef839b091208b2047c00d001211f41cd8489023604547628dbb1bb6121c04784ef1d49056600686c921bd00360ac800d00121c245824159801a00246de40798d8e1b242c984e51fbd00360af800d0012091c3648159033e356403c8d671c920eb41fe8d5c833f01e4137815980f2105c0ac8079082e0b44364800d02be00241d68e49048d057e3638504801b1b1c00690110012093c00581b7001a002452440b98c2e21d203ac03b01d1003603c8009001a354c20b8e76801b01e400680750ce219d476085ed05a101d6006807904761b241428405082e3a84749885d0bda0f646fc804b1d8211046cb80751c61003603c86c91ace19d40068219050a0ff46ac8d5d07b237e442e85ed088234f40258d6f1a9201d61598074801b01e46b3867500121c2c38486cb01d208bc6a481b71c2a095c0f8804b08ea34f41538d591e22112400682b480f301e400486c7049e141204bc1a119710236363821a80f3023436581f100121a8434e86c7001600ec371886508fa2a840cf85f300f1023623e800b011a06dc0f68216811b0934004c009090e0234102827a811b09ec00480b9090e090c6ae83fd08fa359a004c6c7001209e400486c9011a22a4121815f044e002c5ea81bc811b00243638709011a07d410d408d80120234363821b1bfe0b4c06286171641002605c86a10d3a1b1c38486cb0be6234423f863902be0024282809705a607c41388d488013017c00d800882bf1c24350847f0c7202e438586c70d92090c11f8d6f1a92025c0af90dd07b204ac6ac415f812e02e423f8d630d8e37e46bc8d591a9e17743148d1e817302e4384847f0e16057c86e8df908f211b20afc6c907b202e402b8479082e05661428e92817f3a0c57740b9807602e436483d90882023420b84051d42118c12c8d8c8173015c113408d817e1a8434e86c90d9609dc046827303e202dc724823f0f220fd4113408d84ee02340ac80b908f2057c0f992c3044f089c6e58d5c844f0fe42028d5883e736342028d3c82bf1a8434e86c7048611e40f940b982b2023413b870b0e12057c11382c7011a057c13b80b91ace0b462028ea0858f02340ac815f04ee0b1c6e680b98e161c2423f8df908da021424280bf0d8e1b2470e854101710b1e3858709044f00e4113847f1bf211b2113c243040b1a8434e86c703e717dc16a821a82bf1c2c36487091b2e10246c583d921ba11cc6c683af07fe0f7c01f8d3c82b3023413b81590d8e) (ReplayFast.packedGroup 6 0x33c4079807c83a70a1c59986551661022e1438001059e094c16a81c90d8a220441f80970022074c0ec82870c2621d404541d989920f1c0eb81ce83a70a1c00886c5110220548d982cf03a60a1c7ab801083a70f1c1e681d71fed0726197826c838f12d4028410f8ae6043a0d9c57302a106961ab805082cb15dc0e141498af6043a0a0c55f00a104ae6f0805082370aec02840c9982630447338bcc80b3068c00586ff0f3500be017805880cf221429c8067019200ec01940c9910a019c1ec80010a7209040648504822f0a7400883d100fe185453240c983b60324920877681e70694036833908561412036c11700221d7428b81df0022002c01d806d0c2603a2036c1f300f1004600880f300da045e00581a70f35035e079806d01ae15d42bf83ef140d01b608b805113f601b40088c430d8a24cc1db4117822e079407941178f1203ca07ccaed00a103ce0798cd71a120044621806d06ea1b1417b83b681e700440058c0701e6052402884bb01f215b40088c43070a01b41ba81170abe255c2b240f98016301c07980110292014407c8caf13f6310c684806d06ea256463e4117883a1bf40088c43070a01b41ba84351a3e18b40a28d2081f30044621806d06ea1b145a440f38022310c03683750d8a035c144406d80022e82008c01100da00046b9816480230004036805101e6045c5d0806d0b1a301c0289195034632bc25480f9002a0044047864b038d004614c8d1f00a2348400890bb179e22340968a0e822f04ac08d806d0256068c5d084710b1a301c36c823f0a72045c593412b80da0144079c9fb01e606cc65784a9195e2e840e9814081e701b429a81a908b207b45d085710ae632bc0688471164e2b4c40a812b17cd01b60368cd701e6129c2578caf00a20b2c05e816481e703cc0e4822f164e27ec1bf806d0016301c66b86d703b201440f38d090b0a2204437865100022e840b288bb158107660e489fb19ae16240798b2706fe01b436b91ed230221bc95a91c1083a19441c08775025a0dc41b782510d6e18e43228c7d1996083a0e4c06d01e62c9c66b86d701ae448c0d184711742045c08dc1c90475045e1bd80511a122b847c5406d81e600045d0806d13f6005400581d9022d01b608d806c8337460490d886e80db00045d0806d00a232bc66b84af0335046e0798b2700022e841bd822f19ae01b402884af140e347c3c4811b2306219c63e406d845e335c0f38d090b0a03cc59380d713f60dfc68f86d710de1954690806d00020592079ccd70dae00042388ba103ea347c07980d703ce05944fd8d0900da0df42c290ab1a4103ce0fa8d1f00022e842388cd70dfe014450384af03f63424101822713f60df408d8867195e08dc0688df7184603ca113c08f051e3482101cd1f00a2281c66b84af03f6342463e8011064e460c416882706fa224c41b89fb25fa2f0481f83810ca208dc2d441fb843608e463e8a5113f507d60008ba108e2335c0058c0705b607d40f680510c8e099c36b8d0903f6194431e841d05ca170c10341fb895e2f04190888d025a209c27c81ea83eb0a340b241ed94be08f20b2c0d713f62e841be8c7d03ce34240b28959195d059606b89fb17420df42388c7d03ce34240b2824903f5059606b89fb17420df42388c7d0eca033422987030f0a0df401d8aa1025a05940b0806f032e13a459341e78f1207960d481e503ea2c9a0f2c21519ae035c4fd8caf0bb63da400088151742079411380d78002035a0a2c6490279035e1db81450486035c1018c4317420b742388b2703da307c68f414584862c9c0058c07000211c45d0814505b607b468f8c1f188603e60ec80f8828b035c0d3800b04761e6a06bc2430ade34241168c43028e00540f380d70346051472b80228487068c0fac4e90479071e68481c70dfe31f40fa8051002240fc8868cae847f2a845d0800b215d08ee8918ba10016301c07c800b047201e20ecc23b03b2483a11dc2390aea0544618864e847300ec2158aa0845b2c9c005822d045f176c05e8470845b301c36c83850b320ddc1a5800f05120bdc95a812d0ade2e5466b41e98a6209720e3c5990afe161414c82bb19ad06ce8ca8531038e14c43cb8c070db246544fd86ff09660a64593837f045a15dc4bd8619130a34740f482f508e206cc0628335003e347a116c22d002246544fd8d090472173c07382f505d218642388c7d091e08bc1f880af08722c9c5ce8bc48473465429880c5038e181c1168d20845f186463e919513f6385c1df8b9d164d08b6000858d1742301c116833d21e22a820e3c4b305320144005822f180e22340a486d923ba1c641c08651198a347c85d8e6f1a42031416186e7038d08be8ca89fb000211c41ce8ba0845b0e34603822d13f6424c07c422d964e0dec36282f9071a301c36c8381045a32bc95a857f192a0a641a98382845b2c9c1bd86c5071a301c36c8381098a4ad43f8833d10322a84618829903a601b40958cf0844f27ec06680d11a7232ba10dc64d0ae604f210bcc11070a3132109cef50a923cba102c60103750026004874a818f0024063410f8012043a0fec0091af507d6004894683e700243bc41ed80121d220efc00904f9076e004885a839300247ae41c5801240aa0e1c0091ed506de0048d888367002450541ab801207f20d0c0091429067e004888e8323))) (q (ReplayFast.packedGroup 6 0x12e1a8847908fa17e423d803f05ce049c065806d0232012a093c35108f211f42fc803f09ae01b2065c35108f211ec173847d08ee00fc00886c1019603dc3f6812b0002049c28b8613053a07e4157827104da05d416d86df0b0212bc04e81af09e5049e1a8847908fa17e401f806c81970d4423c847b05ce012c093406d8a0a128c10483d480970d4423c847d134e17e423d8477007e004436084d309aa184c282829d03f2128c0a082af04e20004104817501961b7c2c084af04da0274096854f05b6171c8dd403f80da0ba4025803f162d0ba624e847b06a201b423c887306ae1234008800107823cf443f8b7111220d6404e86c1201a0ba21acc32f02810d5e849806c85d3171c13582250fde0ba4404913a80db004430d83510782403400081e503b6098c1bd806d08aa22440a7c14f013901b6806800104c6004430d848d078240340f281db06f608941aa85c70af206ac036435583ea07940ed8c8b048d0d463ca82c2860f06ec3008cd485870314300801080fb07d416182c700f90a8e1e580108393211c0b141a9825a01420b1c31504d6058c24f81a90ae60fbc72086d71db2014c49e41a9862a058c0318253091a09ac6a08c9506a5058e18a82a302c615cc6b641438392050a0b1cc9500c6094c0f38e3b20020f2413581a90b7e16f428b832d1bae205c40d88090f0a411c0b185491f3634dc84842a3862a079c71d819706a2094c151801106aa16f42df832d0ae2145c80082b31bae205c4049047083a108448c8891060d0d56008831506a2018c129826b091a0f2c6a042a3862a0d44031825303ce09ac71d826d0fde20242488d43089e0f0420e83530ae20a8c7208ed9038e05021a9c253079240021a8c1970ae6126c2de405384da19440e48657018a0d14029434f82060d141a4434b8a8610fa0a9c54302a501462b080508693158c02843478aca01421a2c43500a10d0e21e805086831644028433f8b2a014219dc58f00a1051e0a3805086731304028433589860142198c56f00a10cbe2b58050865b15a4028432789760142192c6fd00a1081e36b8206863b1b141ce43178d8a2b4a076c00b01d90bae3738cea85170bac145427d807609f213dc03b04f5012602483d8862b0bc4806826c862742ec11e43118daa0312186c2f104d9050e04e823f02860c32063c0c700a10c3e82c823c82372f0438c8e410afe160c08d430d801608f2185c6c500c63652183c60101890bee16a80fe85eb1f14179c25305b60df418281d700210bc63098010854b092c2c28bc10cee0a943288d9b01390bb628c8bba841f0b7416d820e85d7403412d41d58f5607547a742e984a6075c05f42e7896614c474642e583b207ec17b81ec850f0a1c87940c9850e032216fc2870615045e143811681e70a1c07940d7850e035a008c28700210af614382bc85a70a1c18342d1850e0bb212fc28704bd018e143806285970a1c57c40c1850e03020b5c28702d5038614380e085170a1c145411d850e0472076c28701d909d6143827482730a1c09c41e1850e0782062c28701890a9614382a4858f0a1c57f42c3850e0c5212dc28704b502d614380b4857f0a1c28a426b850e09aa15dc28707550ad61438db485670a1c18b42b1850e0b9a153c2870a2101fe143807e800b0a1c002429d850e286214cc28707750a3e14387f681230a1c048428d850e3882144c28711cd0a16143895c84fb0a1c1a4427b850e0d1a13cc287192509c61438ce284df0a1c5f54267850e30a212ec287199d09661438c5684af0a1c5e64253850e2d92126c28718c1092e1438c8484930a1c63a4247850e25da121c287138d090614389f2847f0a1c5a9423d850e2d1a11dc28717b908e61438a98846f0a1c57d422f850e2cca116c287163d089e1438d14843f0a1c5ff4217850e306a10ac287189d083e1438bbc84070a1c60e41fb850e29520fac28714c907ce1438b0883db0a1c54141e7850e2b0a0f2c2871435076e1438a3283b30a1c52241c1850e277a094c287135d03e614389d281b30a1c65d40bba38245b44de91dc813b0a1c036809d201a34a204ec66d013901f61e48d4080db0a1c0058c11000201f46268b3106ee246400881d700da02ec50186c51266014410a8ce1050e22048f6881515da386465c40bb850e280c16e86c51a261c0c8f687cb00160c14608852306ba03e2036c28700da0afc1438d130002246459886c500fa31341bb831101760bdc670406d850e01b205dc28718221b6403e8217000224643628b31189a0ddc95a800f0afe087c721407d800200ec03e4097850e141c008407d850e025c6898aab00163044598891906f602ec3c4807d241d02ee36c86c5108e24f204bc00b01b20a1c04b8599002a02ec291828718220b6c3628b31110246cc0ec4097850e304416d86c5012e1b642cc80150176280c598833d15561c0c3e581291a52070406681d9860a075c00841c1850e14c41928db1078206c46414129850e1b1443390f10022320c1c081d702524ad406687e51c85025e04b80d98002246204bc2870b3203646708c110db2005405d86c5067a2aac95a838121e20e8c694408b850e304432a8c1280fb0a1c00082d503920b3c0e9801103ae022c04b837b0d8a07643ae81c100f90766143800105aa072416781d30022075c04580970a2e0f340e788491032) (q (ReplayFast.packedGroup 6 0x125413640c983ce350c71d40b5858e0d52059c06b03a20762057c30500760b6c0ec40ad812e004405c826d204a0aba04bc25b003609aa049cf430a923d2a048d2b5062247b48b692b50d221c348c191810e3e1944842809c8117180c0ed4049869612041988050808f0abc074833d04d9008e3f8882d0235008600e80210bae008a00dc0f3038a024c079801100f201240eb837b003601dc005801501de190c378808b008e0244146809704ae0b4415b409786f61b0416d80af083a224469580c4812703cc03b800b0036030c05a406185f203b2024c0ad009201dc0be4049815a006c03b80f3002a004489180e31c820ccc159900104a6368c40988370092190c1f34049866609b424989a2804b0004186401b812e0864079800b02aa465484981a3038a018400b801b004a039402e812300920a9c25182e1012642348a18dcf1e6101860798097232a424c0958061097a01dc07980150baa025c8ca81c50346424c00080110dfe0e5c6a5838106d20d9c21c80b30276194436680c880c303cc04b9195038a01dc00a800b0346424c03c8155020e175c134806107c20e6c00982a709460b84846914322063efc0c482810136067485f87871c1a04dc872406187be018404140ad81e6071204bc00b01e601dc19b8014811f12cc68e85528047008c134819280f3023c04b807700161bfc0c5864500f204c204bc08f034e0e5c0478077012e02fc056800b00d608bc1c081d30db22554160849110c502b60478575034e01dc0d58011015a145c22c408f80ee08b406a8147011e123c05f414781aa01dc09ec22d092a08ba06ac077028e03540ac80be81ab01dc06a813d046e08b40a485830792442a0a4c13d00ee0f1a0a3c0d500ee08b42c18077027a035412280bf002a190c1478011046e0f4411683c72215035609e8077046e08b400a8331011606ac122822f017e0a3c00883d1028e07cc1698fbd069a204c20e883701aa05aa0a3c077002a022c008813d046e091405f83d1066206ac1478147001601ac1938051068e15fc20e863508960dc44608802827b01dc00580c300ee052400a41318076079208dc5c30d1e0612023c6ff008e03140c5813c808f011c06c86ff0daa062c08d40478322011c098413d808e00ec09590a6808f01dc11b808b033e064444885cf046200442ed841d0b06011c1bd81d70fde460441886950bbe0f0403082e0808f01dc0cf80470f424002098c077002a002c11d86d9018a046c06c86650261046e118808b0b0601dc11b86570c12429c000811b16520952098c011018a1ca430190a6825701dc005815902360004594808b025604c411b80d904b208ec1bd85830db237ac3b58f8a826304ac0ac80770016046c0008b29011604c41bd828f00d61b640d1839707020f1c7b84131811601dc00a800b0fe247b4416916d03460e5c1c085831caa05744e1841d044104ae03b80150016046c0008b290116089c1168231043e0dec25483170db247b4191916d0b86068c1cb8381127a3b64525832b0ca209747dc80c48237022c0ac8001200212a41998583212609b4129849300ee0054005823d0db204ac1dc88b92116031441a841d0b9e45b431c8651023504ae000901481e3149480040c99652184c117826d06f624f2057c37b2301022e37f8331027901de03381c5201a0044057809d0b8e01dc19881470d82408c0bd86f101920e04095816b068e15fc25286b906720cd447c837304ca09440788dc1062a0b6c045412b80ee051c198817b090204ac05a40c980ee051c1b786b9035d02be03b8331001101de03b80af201a02740e280c900ee089c0989023055d04c612584210b0600442e386c10db204c434c82d91a760dbc41683811126323a064c1c500ee00440db809d0caa0324124842116320bf4511825d10a2465441f8815056208c47038be70396033418187450629032604e86550022171c36085831cce073c126919504b212a406482510e0239b44cf82568193160c336837106e60e0416c82ef11f21b6406441cf9cce19b425786d7054a2234427886b101a18ba0dbc077015f13dc2a34077802204b480680af044e00ec11c81c5049206dc04e80771c2d06de2e385510caa10841468d65036d02be806812d00221b040058001062a02bc04e85c7038a02742c180c90db20b6c0988e670caa42ec190888d049a209c8ca906504b104c612584210262081c2548271232a0362057d00d000200440578e17018a01dc2fe80e0836f465411841af86620d1c240805082f70c9c19f805082d7051c198834882a7129c267407994be01e2031c26b1c76018c1d34143879a004208cc14303cd00be388811900021e240178c3105e207820a6c7db06b504ce0e78010824f0cec1f741198f1200bc00087110076032e0b58246805f15d40d380cb0b7a00bc1f78118805f11dc0174119801603345f98575034e032c2de80670316119c01c83ea8197004c06680cb17e6046403381a70aea490403686fb246e120409987710f3218a404e41198eba16b435f40cb819a032c2408119005f1bfc0174119834e15d40bd847b1eda145c1a0806717e606dc041801702a6077c29f8010819715d406681a702f6019c5f985bd1646005c4aa9219029901b61cd813d05420ae2025c5c7044a184c05c403f8f1200fc1a8847908fa17e4025820b0a09) (ReplayFast.packedGroup 6 0x8bc06c86c30012089c011857b010a033c007812d014d0026011800104da15cc06c8011001203cc7948051042a06cc0e18645017202741e6873080a303cc138826d05ba038452f851b04bd0026079800104da03642b98009042a0b740088f2900a20c9419d821b079a022c05c8517006d014606c85730012085400084a900a215fc1f740519e5204d4017854f1052002c07091b314be02b2011c07501b2092c03e8a5f044e1b0c3f8881900223ef4138800b00020364136807f00fa297c11382cf0c8e09dc3618735111a1c0c3f082af05b61b64011832700a2085403c805503960182028d1ef204205fc09682510afe01443a6831f06623fe203ec0d90d86092c3f888190e061f2c000826d0792026410a80110172078c7b0802f00f9026600d800d1e520264138407f8496036404e80110a5e01fc00080b880ff0004125809d01b2004429786c30fde20c403f87f1103209b40ea8a5f00fa3a72053c3450c8a0d3c1a386b50a59018e131806280070bdc001409981a2054a048c52502d9023e13f92fc811b475c6d1408b864e01443ff8140810b002c157407d844e149406c407782960d1a035c249054e056a034c2a30361019617e801080c71b1438187cb001602ba030cf29055e03640f0837d05b6409c032405580aa0184907832d0586031c14b834106da0e442de82ab08f211dc755814080c31bfc19682c30d721ab435b82ef241e0b3c0fe83410282120c11a4055a01a1e84178822700220c5403b900d1e520df43628881102a0154138803f01b207841e6852509a1015603b8315201a3ca418e888d06fa1b142c292fd07020384167851f0725014e12081c1092a0202004c00d0012027437f8011005e086c0af803f14be0fbc2bf833b022e2f9c408805305bd003600d800c80a747043de400d81160154046808b00aa004400580530d8a0be401f802f00d2003412b80bf04b2090c17982db09521b643e1872d0a1a171c062808501390036006803b18620792006c01105f209ac01f81d700c21a5c16d800d0475018600881d7005e0be4135803f011e0c1407c87c70dee098414840558116002c02982f904d61bfc01f806300c201ac16a801100aa024411b81d7079601f2048c2d505f209ac1e8809103ae0afc318822c81230f4403e408f87a20c147ff87c91032045203ec4bf029d015617c826b0d8a015405f82f5048501ae01f805301161bfc00580632222018417c826b0d8a00ec03e406180a600fc37f800b0116018c17c826b028a040c035808f00c2444425485250789023e37f82fb028901ae17c826b0d8a0a1c36c8583067a4ad454a80ca80c70be413580c1025208ec0318257028a040c25481950789018e03586c5062e1fc48d9878300c647f458340238952008c8be408b85e2014c005803f056a0be413586c5110246cc056406f82060d142364063816602ba02ac25901a2090a029c00100a600fc8008e3b04d6079c031865100aa0214008806f05aa420c3428649091a06fc129406fa00201bc0084085801613d407d40558ca2031416486430e520154062406384d600fc59491ed22da018c1c0838d061d018e029826b007e2ca48f6916d101e018c04e808b21e20212045c7190fba1b6412887bb0479021601f900101ae01be13183cd029d018e029803f165209ac005823d0db224f41c080630dce2afc27a88911e22029a031c0c500a643c402ac08b0021014e02a803f200238ec13581e716521fc441e80630666163411e86d900a6149406a85a280a72ca43f7873723da45b40cb826d0b3e160c042805300de350c129408582d21c6a037c05306a5018e01f8b2904d61fbc39b826d1102205402a8197200200bc03489e700c6145c2bf81630b7e0e0438b848d073101a6196812680c700bc59491ed22da220440a900117ce08440969023047a42ec04e810f06a501561368e3b04d600fc59487f123da1e0c8b68055005e07240b080630afe04b408790230626027202ac26b066600fc59487f1107a09b40c680f1007f14c43d980110c2612cc034803f07820f2c7b184db05f6092a01fc7b300aa000404b80110c26002c01f82af023a02440a7403f800201543d982c30dce0044309800b0966023c04e80e7007e15dc6d884431a3a033474281ff01d6194405682990db21f0c1c28c2a807f000425980550f660b0c37386fb013200443099195010a0244136824b017208bc79484b700de00fc7d184131f4902463d982c30b9e31fa047c06900aa1ecc0088613012208bc04787b300aa0044309822f00d212cc7b1803f01d9024603480010f66004430984b3012236c47b180cd007e07bc076826c81231ecc00880550002025c0258069011f0b5407f87b30586023c1758069000201540f4875509fe0444127406980aa1ecc008861b001607940ec8337013a01a40fa83cb0002098c0ed814d05b6059c0fd801b016901a63d9800b066e0274008861b03b201540f284b30aee36c47b180cd078207bc85881da80ab1ecc05887b305861b9c048805507aa0fcc2a640558f66000418a91950022184c360800b201a0b3c3c482af054e092c79482db07960df402a8d410f9601a418281cb13e2093c1b2839a81231ecc00083150022184c36080cd05fe2a2c6d8869f201a0b3c197839504960a742c18381012103b63248b5081c7125415740d58666)))) (q (q (ReplayFast.packedGroup 6 0xc000801b16da0014001800d000201441e080550c922dec4cd80d3173608ac1f4804b000a129c36186f90a2e00042c28d4d098e207c41089191026209c41c8053099901560028003001a1be428b800100120ccc5bd8b9f009a2e6a029c5a302ae12340374051800a000402580050006003437c851700022dec5cd822b1fc5000e00280450006011e8f981b8800700140008711066601148e280470c9201440a8900d001a000409780530c36000c50f4053944a180c0dd4051800a00043888333008e0f34081800d000200ec51280050b021be428b8dd7102220742548001001600ec50e827f0121011e00280450c920004023804b8e220cca023c005003600040068b670d821be428b809f06d602a2022c0050002180430991c5174900fe0029037071d00a61fc8f3a804b105c20483fd1e59008e01180250052104401ac0931df500a689e854920bd009620b84090425008e011841708123cd2011cf4b0822450a00fcf251e2e3bbc1848efa80371e540024011892a0252007d1c5000900368e5800480131c44002c0050f12003c002803f0016002400680111c82097413786c501f900460068005007e0024146800b0de200d4007801b0d8a0dd4008821f111205fa00dc333047a035428f8d6a8023001401f828d23c2125406782ae801b001401f8009051a003400586f1006a0b0c0078215047e0c0413384950a3e02047b88e130b46194415e841d107a05d40b9864702710026006800b006a0b0c007800904b6006c00f80a3013a046410780230782012c0084023800a028c36287030f9602740e381a5019a0c1406f8051083a004451181d703a5007e00d800d001e002412d8005038e0cbc01a84a3054e021c1858069003d006e00281c718e20f04006800f0012096c01a82c30036004402580a30139006e00580050186002600281c7001a00d4161800f007e0c5400d800905760dd463880250602099c0c7821705960f0428f80810b460af441b8647004620143d64023a026008a012c29b0009006e008800f062a1b1401a801b054e184c00f401b864a00a4002400d801a006c0b280048037003c00683150036001401f8035058600946cd8651008a00241be8052808b009400682c30b9e0b346cd8651000a006c022800f062a1b1401f800b0de2001401f886f127a0a341c0832f038e0d0c16280891d090096007800d062a1b140058035000a00fc04e805523da009402391c104e2092c56281c680ab003c01a8060808f0274007800d062a1b140058035000a00fc381888123da1f2c41f91c1004a09c415782db008e2b141254047801e0c54002832f00aa072c18280cd09c20f0409940258d8a47b44078005007e1bc432a886f0afe0a34011841d00c9007e002803f04e20e2c113400d806a00343628024801b00d4006829d0021003600686ad001e006c135800b006a1cd44468011003e4bf45e0851f1f3a0e2c1c08187027a12541b68047050a02e41288219015645e200fc035000a00fc1788270801b003c00d826b001a033403a400d801e00d400582c3002211c4006829d000a006c13586ff0b1601ac1e083d7009602742e7801f00c501d60078471006a1c0c3e580110016184c056406ba3da001401f8ddd203e069425286b90a2e0a3405d80e323d100360078471002200d400d800d054e01ac01a800f08e2006c1358005007e0e2c0348270801b003c00d826b0e6a2234002803f051e07cc116800d10fa1dac97e4069801e11c401a826b00ee01a403a4077801e11c4008822d00d701ac1204069801e11c41358005007e01dc034838b038101de002803f071607ca034c00f08e201a2031d1691d0a04ea01ac00b006a018c24e80ec80c70014806800f006a004404b847110ce186c002803f05ca08e201ac00f201a025c01a82c309ea0b54849800f201a025c238801100c60b0c03b848d0cce1a1203bc0750796053c0eb80c880eb001401f824d07160922031c00f201a025c0988005201a00fc0f986d7001e079c362800d15950186178800880a30cbc03b40358076001401f81db03da08e416386c50715008e0e38358801f02f4002400d845a16140f940058022184c01d8005001e30c40028001004640340068279012e2ca47ef82a90461008e006800f006a3f7c0114035800a30c4007400d801e0014849800d004630c42928011079a0004002900d202a0f1c72981d70e6200d2006c005201a00348498001012e00445949001046e03e410188810e0646cc3db87e10f1e00d604e84f50585008e0028011079a40348498001012e172c13a81e30f7e00d40eb81cd095612b414482330f9e09f2007c00f000a403400081db03ca0dec853801104c6050c0f1400f8002001480680dd005e076c0f2837b00c500160028001001309b4145837d06f601e47944005800a006c004822701b21b0c3f88819001e09c43a180cd0e7e0782007c0d90d86002411391ed23820014006800b055e1b6400785830952395448d80bb083a04b416c81eb03360272007c005001a002c15780d90d861c0c3e5801b00aa072c000826d03c24092002c005000209b2001c6c300050016011821501b200147948009044e1b0c8f691c11746040c3f888190e6a223438187e1056a1d0c0058271055e0c9c0bf91ef0afe06a2002c023000a01640d04005842a003c0058004801f) (q (ReplayFast.packedGroup 5 0x1401d91cb001628e200bc02f000e000c00d823101a2394a00acda31c3e0f344b74013840a29ea008c0010036006400e80f4800f068c003400d8daa1b5c0dd4007801a00fc00484a3000a00841cd803f0086002405b800d001600ec8e5800701d200445fd80050df2000408981f1000a1e740058e0d0076055413b829f05261d440b7801f00e23e1c7d58f7706123eca003c0050736008405b803f0086002400b91cb000200ec0058397001a055400d86f9238a0b3c00988c923e2036c08986ab0d52008c6a3838f03ba005400383a900f6009401380291e61009e202802680470554000870d066205bc0158101004606b431d8273009100ae00d905b1c7a22c4016802b080a105c013cfc7004e013a015c02b07fa00d2015c0451e7d0086002802b001a00841cd82cf00b20e5c8e58031052a01b40b8817702460ca41b98125020a1e6a018c0050df20e5c010802b0066044c006803f00ce0e6c16781550076006c1ec84a3006100ce0c0817902460284141402b800a0e6c01082cf072e1be408f924100be00f40c08d7706d20a0a010c005007e0e5c1cd800d0df200ac01c811f05ae04fc0c08179238a1c348f9805d071e07743ad8015004208a2015c00d073600ac16b403181d200cc008804a8057011c006803f0012128c020801b07b2001400991cb0012471410c81550df2002c4648113005610242088030809f1d1c4568189207900c60058f4b1dbe3c347778f05031200c404d819d0a261e2c14087d11e4a09ec8b3831b1e2d00ae001804b00563b6c7848f351dfe00c40c4859f0a2615f40eb82ac8057013c01580271f3d013e05283ff0016016c39e8741258e1e343e9827b009e403c8448f93063611fc0da820d00e5013e45687d7205d012e798908d205a142485f4047807e010400bc005002e472c072812318d207dc08640418106005c020800b000a472c08440459e72152477b403f800a47cc0028711038a1e6a01ed24114fd003600291f3201a47c4354871112160e3c00a866505c5000e002800d000200fc8e28045000606ec3038b80800700140008003007e01148e2803d16c6181c5af4045808e001201ec00500021c44199803d238a006c37c8517008a2dcc1008ba4808b001438880010666123c00280010e220ccc01e91c500361be428b85850846168c0468b6e807f00ec0028001145647143008a2c807b000c000801b007a32c2001c0050002000c8e2804e8007002c0028003121600042bd803f242601145cf403f8e0a00fa001c005238a00140288003001a1be428b800116f62e6c026804a80a300140288003001a00045bd8b9f0e22000404f833280a3) (ReplayFast.packedGroup 4 0x20640b98988801b001400a800d23e21b3400984e9003a472c005800f00061b1437c851719e200dc409881505b620dc00884951ed2168c2c28ac88023302c7f18be8801b001400a801309d200748e5800f000e000c37c85170002003495e859b1022207408589dd0bfa275a006c0052396003c008800d003d004600286f90a2e000c67888170ff220448b680f70042072c00880570836005400984e9003a472c005800f00460092008c00b0026003c0038123002206f2012c1bb060e048418c8a4a8047001440988370df2145c27785a28043001400a801d2396003c24a830704460e5a00fc00500061be428b8cf11022207440c8015002613a400e91cb001e007c0dd83070bfa05cc580401f800a1be428b84a71cc500560028003000e0024729837d003608c400b91cb0df2145c00a401d800a002c0dc80128033129c00f8810802b060c2e583cd1991004e002803b239600540078012802b00ec00d800f002a29bc3008a6c802b007401d8007002a001440884a7003a006437c8517003f20748b68585011d007600280190076006c388800f00061be428b8a93002e08c425384cd102214345484019800a00ec3888199000a006401d800f000e000c37c85170036002c51b8a3f12ca08742c283e92062387a00ac00500061be428b80148033))) (q (q (ReplayFast.packedGroup 3 0x8e002800d00020f3400a801309d2472c007801f0043001c0018987092a1b141764001800a005400984e9239600840078001003d0086002801b003a003400a91cb19221024011400d803a006c007800d0042009665986011959008e002801b0b0a003c659800b17b61b7437c851715c2367a010c0052396003c00f8015001a004c2748001800a125400d8001000e0dac00186c50df2145c5dd4011800a00748e5801b001e001c37c851713a2273402689c8801b001400a801309d200748e5800f000e1be428b91f10d9a003400889ff1fc62772008c00f0022007e30381ba80230014007800700061be428b8da30c0e) (ReplayFast.packedGroup 2 0x2e002800b0012003c00186f90a2e005c6838bfd1a1a13342868810801b004c309800c802700148e5800f003d00360028001032e004c004800f0df2145c0068d03004221b426c400d800a1be428b804d00290006002801d239600540068001079a008c00280070016000c37c851713f2301466a80191c3d)) (q (ReplayFast.packedGroup 1 0x39c400d801d000e003c0124007800a00748e5800f001a0c1c002800d0002065c00e800700061be428b84a7001616142d288371026368c70f83cd13f1) (ReplayFast.packedGroup 0 0xa006c00480030d8a1be428b8001032e001c118801106fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42362 : (runProg 6 (evenMask 217) (s42362,get4 s42362 0) p42362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h76 h94 h96 h100 h103 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7158,(R u1 Z3 1)⟩,⟨Z941,Z5049,Z941,Z941⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5494 u114 114),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6296,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3876,Z7428,(R (R Z295 u69 69) u72 72)⟩,⟨Z1082,Z5162,Z1082,Z1082⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5745,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6576,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4415,Z7661,(R Z518 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5279 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z5835,Z2224,Z2224⟩,⟨(R u62 Z3190 62),Z6786,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4927,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1553,Z5387,Z1553,Z1553⟩,⟨Z2402,Z6052,Z2402,Z2402⟩,⟨Z3455,Z6924,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7232,(R u65 Z33 65)⟩,⟨(R u28 Z975 28),Z5077,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1879,Z5552,Z1879,Z1879⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6360,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4087,Z7479,(R u7 Z339 7)⟩,⟨Z1118,(R Z5181 u114 114),Z1118,Z1118⟩,⟨Z2070,(R Z5768 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2951 121),Z6634,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4591,Z7718,(R u76 Z590 76)⟩,⟨Z1352,(R Z5298 u114 114),Z1352,Z1352⟩,⟨Z2248,(R Z5860 u114 114),Z2248,Z2248⟩,⟨Z3317,Z6822,Z3317,Z3317⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4950,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u1 Z1666 1),(R Z5406 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6104,Z2472,Z2472⟩,⟨Z3505,Z6953,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z7299,(R u65 Z66 65)⟩,⟨Z999,Z5098,Z999,Z999⟩,⟨Z1924,(R Z5574 u114 114),Z1924,Z1924⟩,⟨Z2771,Z6414,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z424 65),Z4219,Z7542,(R u65 Z424 65)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6686,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z625,Z4663,Z7808,Z625⟩,⟨(R u28 Z1403 28),Z5322,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2289 u100 100),Z5960,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3355,Z6868,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z5007,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6176,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z7012,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,Z7373,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1048,Z5144,Z1048,Z1048⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨(R Z2848 u39 39),Z6466,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨Z472,Z4295,Z7605,Z472⟩,⟨(R u57 Z1248 57),Z5231,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5812,Z2187,Z2187⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4904,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1472 u61 61),Z5369,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2344,Z6005,Z2344,Z2344⟩,⟨Z3417,Z6890,Z3417,Z3417⟩⟩,⟨⟨Z891,Z5029,Z891,Z891⟩,⟨(R Z1763 u114 114),Z5474,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3596,Z7063,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z7164,(R u1 Z10 1)⟩,⟨Z947,Z5059,Z947,Z947⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5499,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2673 52),Z6316,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,Z7461,(R u7 Z302 7)⟩,⟨Z1097,Z5167,Z1097,Z1097⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5754,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z2933 57),Z6584,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4531 u114 114),Z7669,(R u76 Z529 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5283,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2235,(R Z5841 u114 114),Z2235,Z2235⟩,⟨(R u126 Z3204 126),Z6798,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1569 63),Z5392,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2413 63),Z6068,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3470,Z6929,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7265,(R u1 Z37 1)⟩,⟨(R u52 Z980 52),Z5081,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1897 u39 39),Z5557,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2735,Z6374,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4103,Z7498,(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5187,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5774 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6650,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4607,Z7723,(R (R u76 Z597 76) u92 92)⟩,⟨Z1379,Z5303,Z1379,Z1379⟩,⟨(R u36 Z2256 36),Z5869,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3321,Z6850,Z3321,Z3321⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z4958,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u1 Z1677 1),Z5412,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2479 u64 64),Z6124,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3521,Z6965,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,Z7312,(R u65 Z70 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5106,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨(R u126 Z2812 126),Z6424,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4231 u114 114),Z7553,(R u65 Z431 65)⟩,⟨(R Z1206 u32 32),Z5213,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,(R Z5796 u114 114),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,(R Z4683 u114 114),Z7814,Z644⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z5329,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨Z3375,Z6874,Z3375,Z3375⟩⟩,⟨⟨Z859,Z5012,Z859,Z859⟩,⟨(R u36 Z1723 36),Z5459,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7021,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3833,Z7384,Z247⟩,⟨Z1067,Z5149,Z1067,Z1067⟩,⟨Z1968,Z5728,Z1968,Z1968⟩,⟨(R u103 Z2863 103),Z6472,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨(R u76 Z479 76),Z4307,Z7612,(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),(R Z5262 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z5819,Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z6752,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,Z4912,Z679,Z679⟩,⟨Z1487,Z5374,Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6012,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨Z902,Z5033,Z902,Z902⟩,⟨(R u36 Z1773 36),Z5478,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3611,Z7077,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7196,(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5066,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5504,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2677 52),Z6326,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3884,Z7465,(R u7 Z309 7)⟩,⟨(R Z1102 u54 54),(R Z5172 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u36 Z2042 36),Z5758,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2940 57),Z6606,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4547,Z7675,(R u76 Z574 76)⟩,⟨Z1341,Z5288,Z1341,Z1341⟩,⟨Z2239,Z5847,Z2239,Z2239⟩,⟨(R u63 Z3228 63),Z6807,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4941,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1640 96),(R Z5397 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2429 103),Z6077,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3488,Z6934,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7272,(R u1 Z41 1)⟩,⟨(R u28 Z984 28),Z5085,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1902,Z5562,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z6382,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4121,Z7509,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5197,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5779,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),Z6660,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z605,(R Z4625 u114 114),Z7776,Z605⟩,⟨(R Z1388 u92 92),Z5308,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2272 76),Z5898,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6144,Z2491,Z2491⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z7326,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5111,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5709,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z6432,Z2825,Z2825⟩⟩,⟨⟨Z459,Z4243,Z7561,Z459⟩,⟨Z1221,Z5217,Z1221,Z1221⟩,⟨(R Z2162 u46 46),(R Z5802 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4699,Z7823,(R Z650 u69 69)⟩,⟨Z1455,Z5336,Z1455,Z1455⟩,⟨(R (R Z2319 u46 46) u61 61),Z5984,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z6880,Z3384,Z3384⟩⟩,⟨⟨Z875,Z5018,Z875,Z875⟩,⟨Z1729,Z5465,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3583,Z7026,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z268,Z3841,Z7389,Z268⟩,⟨(R (R Z1073 u69 69) u87 87),Z5153,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1973,Z5733,Z1973,Z1973⟩,⟨(R u52 Z2885 52),Z6500,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z483,Z4363,Z7620,Z483⟩,⟨(R u121 Z1276 121),Z5269,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5824 u114 114),Z2210,Z2210⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6764,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨Z687,Z4916,Z687,Z687⟩,⟨(R Z1497 u94 94),Z5378,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2386 126),Z6028,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨(R Z912 u114 114),Z5038,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1805,Z5483,Z1805,Z1805⟩,⟨(R Z2660 u116 116),Z6269,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3645,Z7104,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7211,(R u65 Z22 65)⟩,⟨Z970,Z5070,Z970,Z970⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5539,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2681 52),Z6348,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4059,Z7474,(R u7 Z335 7)⟩,⟨Z1108,Z5176,Z1108,Z1108⟩,⟨(R Z2054 u39 39),Z5763,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4567 u114 114),Z7686,(R u76 Z581 76)⟩,⟨(R u28 Z1347 28),Z5293,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,(R Z5854 u114 114),Z2243,Z2243⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6814,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z762,Z4945,Z762,Z762⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5401,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨Z3498,Z6941,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7282,(R u65 Z62 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5093,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u103 Z1909 103),Z5567,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨Z2766,Z6392,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z415 65),Z4195,Z7535,(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5201,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6676,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,Z4643,Z7798,Z615⟩,⟨(R Z1392 u92 92),Z5318,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2280,Z5942,Z2280,Z2280⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4977,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5427,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u128 128),Z6152,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3545,Z6986,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3818,Z7347,(R u36 Z160 36)⟩,⟨Z1041,Z5139,Z1041,Z1041⟩,⟨Z1956,Z5717,Z1956,Z1956⟩,⟨(R u63 Z2834 63),Z6448,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z464 u12 12),Z4275,Z7582,(R Z464 u12 12)⟩,⟨Z1235,Z5226,Z1235,Z1235⟩,⟨Z2180,Z5807,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6719,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z654,Z4713,Z7834,Z654⟩,⟨Z1464,Z5365,Z1464,Z1464⟩,⟨Z2334,Z5998,Z2334,Z2334⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩,⟨⟨Z884,Z5024,Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z5469,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),Z6216,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3591,Z7047,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z291,Z3868,Z7405,Z291⟩,⟨Z1077,Z5158,Z1077,Z1077⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5739 u114 114),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2908,Z6516,Z2908,Z2908⟩⟩,⟨⟨Z509,Z4403,Z7637,Z509⟩,⟨Z1288,Z5273,Z1288,Z1288⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6773,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4921,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1510 62),Z5383,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6040,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6917,Z3447,Z3447⟩⟩,⟨⟨(R Z916 u114 114),(R Z5044 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5488 u114 114),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2664 u116 116),Z6280,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3656,Z7139,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z7159,(R u1 Z4 1)⟩,⟨Z942,Z5052,Z942,Z942⟩,⟨(R u36 Z1827 36),(R Z5495 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2670 52),Z6300,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3877,Z7438,(R (R Z296 u69 69) u72 72)⟩,⟨Z1084,Z5163,Z1084,Z1084⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5748,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2928 u128 128),Z6577,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z519,Z4519,Z7662,Z519⟩,⟨Z1305,Z5280,Z1305,Z1305⟩,⟨Z2225,(R Z5838 u114 114),Z2225,Z2225⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6787,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,Z5388,Z1565,Z1565⟩,⟨(R u63 Z2404 63),Z6054,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,Z6925,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3722,Z7242,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z976,Z5078,Z976,Z976⟩,⟨Z1888,(R Z5553 u114 114),Z1888,Z1888⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6366,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4089,Z7480,(R u7 Z340 7)⟩,⟨Z1121,Z5183,Z1121,Z1121⟩,⟨(R (R Z2082 u72 72) u100 100),Z5769,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2952 121),Z6636,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4595,Z7719,(R (R u76 Z593 76) u92 92)⟩,⟨Z1353,(R Z5299 u114 114),Z1353,Z1353⟩,⟨(R u36 Z2250 36),Z5863,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z4955,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u1 Z1669 1),Z5408,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6108,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,Z6954,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7301,(R u65 Z67 65)⟩,⟨Z1002,Z5099,Z1002,Z1002⟩,⟨Z1925,(R Z5575 u114 114),Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z6416,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4221,Z7543,(R u65 Z427 65)⟩,⟨Z1198,Z5206,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z5792,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6688,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z631,Z4667,Z7809,Z631⟩,⟨(R u28 Z1409 28),Z5323,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3357,Z6869,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z853 65),Z5008,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1715 36),Z5456,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2507,Z6178,Z2507,Z2507⟩,⟨Z3563,Z7013,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,Z7374,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5145,Z1049,Z1049⟩,⟨Z1963,Z5725,Z1963,Z1963⟩,⟨Z2852,Z6468,Z2852,Z2852⟩⟩,⟨⟨Z476,Z4299,Z7606,Z476⟩,⟨(R u57 Z1250 57),Z5233,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2188,Z5814,Z2188,Z2188⟩,⟨(R u121 Z3047 121),Z6748,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4905,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1473 u61 61),Z5370,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2345,Z6006,Z2345,Z2345⟩,⟨Z3418,Z6892,Z3418,Z3418⟩⟩,⟨⟨Z892,(R Z5030 u114 114),Z892,Z892⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5475 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2619 52),Z6240,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3608,Z7068,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,Z7167,(R u1 Z12 1)⟩,⟨Z952,Z5062,Z952,Z952⟩,⟨(R u36 Z1831 36),Z5500,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6318,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7462,(R u7 Z304 7)⟩,⟨(R Z1098 u54 54),Z5168,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u103 Z2024 103),(R Z5755 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2935 57),Z6592,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z535,Z4535,Z7672,Z535⟩,⟨(R (R Z1337 u92 92) u94 94),Z5285,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2236,Z5843,Z2236,Z2236⟩,⟨(R u126 Z3205 126),Z6800,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u32 32),Z5393,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2417 63),Z6070,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,Z6931,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7266,(R u1 Z38 1)⟩,⟨(R u28 Z981 28),(R Z5082 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 Z1898 103),Z5559,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2738,Z6376,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),Z4105,Z7506,(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z5188,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5775 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z6652,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4611,Z7724,(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,Z5304,Z1384,Z1384⟩,⟨(R u36 Z2259 36),Z5874,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3322,Z6852,Z3322,Z3322⟩⟩,⟨⟨Z811,(R Z4960 u114 114),Z811,Z811⟩,⟨(R u1 Z1678 1),Z5413,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6128,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,Z6966,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,Z7314,(R u65 Z71 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5107,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5581,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6425,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z436,Z4233,Z7554,Z436⟩,⟨(R Z1207 u32 32),Z5214,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2157 u46 46),Z5798,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6700,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4685 u114 114),Z7816,(R (R Z646 u69 69) u79 79)⟩,⟨Z1447,Z5332,Z1447,Z1447⟩,⟨Z2313,Z5976,Z2313,Z2313⟩,⟨Z3376,Z6875,Z3376,Z3376⟩⟩,⟨⟨Z864,(R Z5015 u114 114),Z864,Z864⟩,⟨(R u36 Z1724 36),Z5460,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2521 57),Z6188,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7022,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z262,Z3835,Z7385,Z262⟩,⟨(R (R Z1070 u69 69) u87 87),Z5150,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1969,Z5729,Z1969,Z1969⟩,⟨(R (R Z2873 u87 87) u127 127),Z6476,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4339,Z7617,(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),Z5263,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z5820,Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z6757,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,Z4913,Z680,Z680⟩,⟨Z1490,Z5375,Z1490,Z1490⟩,⟨(R u126 Z2380 126),Z6014,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩,⟨⟨Z904,Z5034,Z904,Z904⟩,⟨(R Z1791 u39 39),Z5479,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2655,Z6260,Z2655,Z2655⟩,⟨Z3613,Z7089,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7199,(R u1 Z17 1)⟩,⟨(R Z967 u67 67),(R Z5067 u114 114),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5506,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6328,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z311 7),Z3885,Z7468,(R u7 Z311 7)⟩,⟨Z1103,Z5173,Z1103,Z1103⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6610,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4555,Z7677,(R u76 Z576 76)⟩,⟨(R u28 Z1343 28),Z5289,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u63 Z3229 63),Z6811,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5398,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u103 Z2432 103),Z6080,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3489,Z6938,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7273,(R u1 Z42 1)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5086,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1903,Z5563,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z6384,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4123,Z7516,(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z5780,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z606,Z4631,Z7782,Z606⟩,⟨(R Z1389 u92 92),Z5310,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2274,Z5906,Z2274,Z2274⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z828 1),Z4972,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6146,Z2493,Z2493⟩,⟨Z3531,Z6977,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z7335,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5112,Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),Z5712,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2826,Z6438,Z2826,Z2826⟩⟩,⟨⟨Z460,Z4247,Z7563,Z460⟩,⟨(R u96 Z1223 96),Z5218,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2164,(R Z5803 u114 114),Z2164,Z2164⟩,⟨(R u57 Z3022 57),Z6714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4703,Z7827,(R (R Z651 u69 69) u79 79)⟩,⟨Z1458,Z5338,Z1458,Z1458⟩,⟨(R (R Z2320 u46 46) u61 61),Z5986,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z6882,Z3385,Z3385⟩⟩,⟨⟨Z877,Z5019,Z877,Z877⟩,⟨Z1732,Z5466,Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z6208,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3585,Z7027,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z269,Z3854,Z7392,Z269⟩,⟨(R Z1074 u69 69),Z5154,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1974,Z5734,Z1974,Z1974⟩,⟨Z2888,Z6508,Z2888,Z2888⟩⟩,⟨⟨Z485,Z4383,Z7622,Z485⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z5825 u114 114),Z2212,Z2212⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6767,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z689,Z4917,Z689,Z689⟩,⟨(R Z1498 u94 94),Z5379,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2388 126),Z6032,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z6909,Z3443,Z3443⟩⟩,⟨⟨(R Z913 u114 114),Z5040,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1808 103),Z5484,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2661 u116 116),Z6270,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3647,Z7112,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7220,(R u65 Z23 65)⟩,⟨Z971,Z5071,Z971,Z971⟩,⟨(R u36 Z1840 36),Z5540,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6350,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4067,Z7475,(R u7 Z336 7)⟩,⟨Z1112,(R Z5178 u114 114),Z1112,Z1112⟩,⟨(R u103 Z2058 103),Z5764,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6628,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z583 76),Z4571,Z7706,(R u76 Z583 76)⟩,⟨(R u28 Z1349 28),Z5294,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2244 36),(R Z5855 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6815,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z773,(R Z4946 u114 114),Z773,Z773⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5403 u114 114),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2459,Z6088,Z2459,Z2459⟩,⟨Z3500,Z6943,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,Z7283,(R u65 Z63 65)⟩,⟨(R u52 Z989 52),Z5095,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u103 Z1911 103),Z5570,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2767,Z6400,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z418 65),Z4199,Z7539,(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R Z5202 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z6677,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,(R Z4651 u114 114),Z7799,Z620⟩,⟨Z1393,Z5319,Z1393,Z1393⟩,⟨(R u76 Z2281 76),Z5950,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z5003,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5428,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u128 128),Z6154,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3546,Z6988,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3821,Z7364,(R Z162 u12 12)⟩,⟨Z1044,Z5140,Z1044,Z1044⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨(R u63 Z2836 63),Z6452,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z467 76),Z4279,Z7585,(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z5227,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z5808,Z2183,Z2183⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z655,Z4715,Z7843,Z655⟩,⟨(R Z1469 u61 61),Z5366,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2336,Z6000,Z2336,Z2336⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨Z885,Z5025,Z885,Z885⟩,⟨(R Z1760 u100 100),Z5470,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2563 52),Z6218,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3593,Z7054,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z292,Z3873,Z7415,Z292⟩,⟨Z1078,(R Z5159 u114 114),Z1078,Z1078⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5740 u114 114),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2914,Z6518,Z2914,Z2914⟩⟩,⟨⟨(R Z514 u12 12),Z4405,Z7639,(R Z514 u12 12)⟩,⟨(R u28 Z1291 28),Z5275,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2221,Z5830,Z2221,Z2221⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6774,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4922,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1518 62),(R Z5384 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2394 126),Z6044,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨Z926,(R Z5045 u114 114),Z926,Z926⟩,⟨(R u36 Z1823 36),Z5490,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,Z6284,Z2665,Z2665⟩,⟨Z3663,Z7146,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7160,(R u1 Z5 1)⟩,⟨Z943,Z5054,Z943,Z943⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5496 u114 114),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2671 52),Z6304,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3878,Z7455,(R (R Z297 u69 69) u72 72)⟩,⟨Z1088,Z5165,Z1088,Z1088⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5750,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6578,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4523,Z7663,(R u76 Z522 76)⟩,⟨Z1313,Z5281,Z1313,Z1313⟩,⟨Z2230,(R Z5839 u114 114),Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z6788,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4930,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),Z5390,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),Z6056,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,Z6926,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7259,Z35⟩,⟨(R u28 Z978 28),Z5079,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1893 u39 39),Z5555,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2719,Z6368,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),Z4091,Z7493,(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5184,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6638,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4599 u114 114),Z7720,(R (R u76 Z595 76) u92 92)⟩,⟨Z1358,(R Z5300 u114 114),Z1358,Z1358⟩,⟨(R u36 Z2253 36),Z5864,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3319,Z6824,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z797 76),Z4956,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6112,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z6955,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,Z7302,(R u65 Z68 65)⟩,⟨Z1008,Z5100,Z1008,Z1008⟩,⟨Z1928,Z5577,Z1928,Z1928⟩,⟨(R u126 Z2806 126),Z6418,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4223,Z7549,(R u65 Z428 65)⟩,⟨(R Z1203 u32 32),Z5211,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,Z5793,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6690,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z632,(R Z4675 u114 114),Z7811,Z632⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5324,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2306,Z5968,Z2306,Z2306⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z5009,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,Z5457,Z1717,Z1717⟩,⟨(R u57 Z2509 57),Z6180,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z7016,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z7377,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5146,Z1054,Z1054⟩,⟨Z1965,(R Z5726 u114 114),Z1965,Z1965⟩,⟨(R u103 Z2854 103),Z6469,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R u76 Z477 76),Z4303,Z7607,(R u76 Z477 76)⟩,⟨(R u57 Z1254 57),Z5260,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5817 u114 114),Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z6749,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4906,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1484,Z5371,Z1484,Z1484⟩,⟨Z2346,Z6008,Z2346,Z2346⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨Z895,Z5031,Z895,Z895⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u52 Z2620 52),Z6244,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3609,Z7074,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,Z7182,(R u1 Z14 1)⟩,⟨Z958,Z5064,Z958,Z958⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5501,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2675 52),Z6324,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,Z7463,(R u7 Z305 7)⟩,⟨(R Z1100 u54 54),Z5169,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2030,Z5756,Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z6600,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4539,Z7673,(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1339 u94 94),(R Z5286 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,Z5844,Z2237,Z2237⟩,⟨(R u126 Z3207 126),Z6801,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1580 96),Z5394,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2423 u39 39),Z6074,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3472,Z6932,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7267,(R u1 Z39 1)⟩,⟨Z982,Z5083,Z982,Z982⟩,⟨(R u103 Z1899 103),(R Z5560 u114 114),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6377,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4107,Z7507,Z387⟩,⟨(R u7 Z1132 7),Z5190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R Z5776 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6653,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4615,Z7770,Z599⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨Z2269,Z5878,Z2269,Z2269⟩,⟨Z3323,Z6856,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5415,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6136,Z2485,Z2485⟩,⟨Z3524,Z6974,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3801,Z7315,Z87⟩,⟨(R (R Z1021 u92 92) u116 116),Z5108,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1946 u46 46),Z5582,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2818 126),Z6426,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,Z4235,Z7557,Z440⟩,⟨(R Z1208 u32 32),Z5215,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2159 u46 46),Z5799,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,Z6705,Z3018,Z3018⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4687 u114 114),Z7819,(R (R Z647 u69 69) u79 79)⟩,⟨Z1449,Z5333,Z1449,Z1449⟩,⟨(R (R Z2316 u46 46) u61 61),Z5980,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z6877,Z3378,Z3378⟩⟩,⟨⟨Z871,Z5016,Z871,Z871⟩,⟨(R u36 Z1726 36),Z5462,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2525 57),Z6192,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3581,Z7023,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z265,Z3837,Z7387,Z265⟩,⟨(R Z1071 u87 87),(R Z5151 u114 114),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z1971,Z5730,Z1971,Z1971⟩,⟨Z2878,Z6484,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),(R Z4347 u114 114),Z7618,(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),Z5264,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R Z3069 u127 127),Z6758,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z683,Z4914,Z683,Z683⟩,⟨(R Z1495 u94 94),(R Z5376 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2382 126),Z6020,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z6897,Z3428,Z3428⟩⟩,⟨⟨Z907,(R Z5036 u114 114),Z907,Z907⟩,⟨(R u103 Z1802 103),Z5481,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,Z6264,Z2658,Z2658⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7207,(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5068,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u36 Z1836 36),Z5534,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2679 52),Z6332,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,Z7469,(R u7 Z314 7)⟩,⟨Z1105,Z5174,Z1105,Z1105⟩,⟨(R u36 Z2047 36),Z5761,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4559,Z7678,(R u76 Z577 76)⟩,⟨(R u28 Z1344 28),Z5290,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨(R u63 Z3230 63),Z6812,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z725 7),Z4943,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5399,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u103 Z2438 103),Z6081,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3491,Z6939,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7278,(R u1 Z43 1)⟩,⟨(R u52 Z986 52),Z5088,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1905,Z5564,Z1905,Z1905⟩,⟨Z2755,Z6386,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z404 1),Z4173,Z7518,(R u1 Z404 1)⟩,⟨(R u7 Z1141 7),Z5199,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5781,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4633,Z7783,Z609⟩,⟨(R Z1390 u92 92),Z5313,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2275 76),Z5918,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3331,Z6860,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z830 1),(R Z4973 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),(R Z5425 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6148,Z2495,Z2495⟩,⟨Z3533,Z6978,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5113,Z1032,Z1032⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨(R u63 Z2827 63),Z6440,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z461 u12 12),Z4259,Z7571,(R Z461 u12 12)⟩,⟨(R u96 Z1226 96),Z5219,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2173,(R Z5804 u114 114),Z2173,Z2173⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6715,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z652,Z4709,Z7829,Z652⟩,⟨Z1459,Z5363,Z1459,Z1459⟩,⟨(R Z2321 u61 61),Z5988,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨Z879,Z5021,Z879,Z879⟩,⟨Z1743,(R Z5467 u114 114),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6210,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3586,Z7028,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z270,Z3861,Z7399,Z270⟩,⟨(R (R Z1075 u69 69) u87 87),Z5155,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u52 Z2897 52),Z6512,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z491,Z4391,Z7623,Z491⟩,⟨(R u121 Z1279 121),(R Z5271 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R Z5826 u114 114),Z2213,Z2213⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6771,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z693,Z4918,Z693,Z693⟩,⟨(R u62 Z1507 62),Z5380,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2390 126),Z6036,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6911,Z3445,Z3445⟩⟩,⟨⟨(R Z914 u114 114),(R Z5042 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5485,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2662 u116 116),Z6272,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3649,Z7115,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,Z7221,(R u65 Z31 65)⟩,⟨(R u28 Z972 28),Z5073,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6352,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4079,Z7476,(R u7 Z337 7)⟩,⟨Z1114,(R Z5179 u114 114),Z1114,Z1114⟩,⟨(R u103 Z2059 103),Z5765,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4575,Z7708,(R u76 Z585 76)⟩,⟨(R u28 Z1350 28),Z5295,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2245,(R Z5857 u114 114),Z2245,Z2245⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6817,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4947,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1659,(R Z5404 u114 114),Z1659,Z1659⟩,⟨Z2461,Z6092,Z2461,Z2461⟩,⟨Z3501,Z6947,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7284,(R u65 Z64 65)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5096 u114 114),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1914,(R Z5572 u114 114),Z1914,Z1914⟩,⟨Z2769,Z6404,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z421 65),Z4211,Z7540,(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5789,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨Z621,Z4655,Z7803,Z621⟩,⟨(R u28 Z1396 28),Z5320,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2284 76),Z5954,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5429,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u128 128),Z6168,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3823,Z7371,(R u76 Z181 76)⟩,⟨Z1046,Z5141,Z1046,Z1046⟩,⟨Z1960,(R Z5719 u114 114),Z1960,Z1960⟩,⟨(R u63 Z2840 63),Z6460,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z469 76),Z4283,Z7599,(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),(R Z5229 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,Z5809,Z2185,Z2185⟩,⟨(R u57 Z3033 57),Z6725,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z657,Z4721,Z7845,Z657⟩,⟨(R Z1470 u61 61),(R Z5367 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨Z887,Z5026,Z887,Z887⟩,⟨(R (R Z1761 u100 100) u114 114),Z5471,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 Z2576 52),Z6224,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3594,Z7060,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z293,Z3874,Z7416,Z293⟩,⟨Z1079,Z5160,Z1079,Z1079⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5741 u114 114),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2920,Z6524,Z2920,Z2920⟩⟩,⟨⟨(R Z515 u12 12),Z4407,Z7654,(R Z515 u12 12)⟩,⟨(R u28 Z1299 28),Z5277,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,Z5832,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6780,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4923,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1519 62),Z5385,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2396,Z6046,Z2396,Z2396⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨Z938,Z5047,Z938,Z938⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5491,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2667 52),Z6292,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3665,Z7148,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,Z7163,(R u1 Z6 1)⟩,⟨Z945,Z5057,Z945,Z945⟩,⟨(R u36 Z1829 36),(R Z5497 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6308,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3879,Z7458,(R Z298 u69 69)⟩,⟨Z1093,(R Z5166 u114 114),Z1093,Z1093⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5753,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6580,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z4527,Z7667,(R u76 Z523 76)⟩,⟨Z1322,Z5282,Z1322,Z1322⟩,⟨Z2233,(R Z5840 u114 114),Z2233,Z2233⟩,⟨(R u126 Z3198 126),Z6793,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4931 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1568 63),(R Z5391 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2411 63),Z6060,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,Z6927,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7262,(R u1 Z36 1)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5080,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1894 u39 39),Z5556,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6370,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z342 7),Z4095,Z7495,(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z5185,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6644,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4603,Z7722,(R (R u76 Z596 76) u92 92)⟩,⟨Z1378,(R Z5301 u114 114),Z1378,Z1378⟩,⟨Z2254,Z5866,Z2254,Z2254⟩,⟨Z3320,Z6833,Z3320,Z3320⟩⟩,⟨⟨(R u96 Z800 96),Z4957,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1675 1),Z5410,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6122,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,Z6956,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z7308,(R u65 Z69 65)⟩,⟨(R Z1017 u92 92),Z5104,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,Z5578,Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z6422,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4227,Z7552,(R u65 Z430 65)⟩,⟨Z1205,Z5212,Z1205,Z1205⟩,⟨Z2145,Z5794,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,(R Z4679 u114 114),Z7812,Z635⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5325,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2308,Z5972,Z2308,Z2308⟩,⟨Z3373,Z6873,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R Z5458 u114 114),Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z6182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7017,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z7383,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5148,Z1058,Z1058⟩,⟨Z1966,Z5727,Z1966,Z1966⟩,⟨(R u103 Z2857 103),Z6470,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u76 Z478 76),Z4305,Z7608,(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),Z5261,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2193,Z5818,Z2193,Z2193⟩,⟨(R u121 Z3058 121),Z6751,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4911,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨Z2347,Z6010,Z2347,Z2347⟩,⟨Z3424,Z6894,Z3424,Z3424⟩⟩,⟨⟨Z901,Z5032,Z901,Z901⟩,⟨(R u36 Z1768 36),Z5477,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u52 Z2623 52),Z6248,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3610,Z7076,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7194,(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u87 87),Z5065,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z1833 36),Z5503,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6325,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3883,Z7464,(R u7 Z308 7)⟩,⟨(R Z1101 u54 54),Z5170,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u36 Z2041 36),Z5757,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2939 57),Z6602,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4543,Z7674,(R u76 Z573 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5287,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2238,Z5845,Z2238,Z2238⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6806,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4938,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5395,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2428,Z6076,Z2428,Z2428⟩,⟨Z3473,Z6933,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7269,(R u1 Z40 1)⟩,⟨(R u52 Z983 52),Z5084,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u103 Z1900 103),Z5561,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6380,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4115,Z7508,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5194,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z5777 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z602,Z4623,Z7772,Z602⟩,⟨Z1386,Z5307,Z1386,Z1386⟩,⟨Z2271,Z5890,Z2271,Z2271⟩,⟨Z3324,Z6857,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6138,Z2487,Z2487⟩,⟨Z3527,Z6975,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7316,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5109 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5584,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2821 u114 114),Z6428,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z450,Z4239,Z7558,Z450⟩,⟨(R u96 Z1219 96),(R Z5216 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2161 u46 46),Z5800,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6708,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4695,Z7822,(R (R Z649 u69 69) u79 79)⟩,⟨Z1450,(R Z5334 u114 114),Z1450,Z1450⟩,⟨(R (R Z2318 u46 46) u61 61),Z5982,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨Z873,Z5017,Z873,Z873⟩,⟨(R u36 Z1727 36),Z5464,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u121 Z2544 121),Z6198,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3582,Z7024,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z267,Z3840,Z7388,Z267⟩,⟨(R (R Z1072 u69 69) u87 87),Z5152,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1972,(R Z5732 u114 114),Z1972,Z1972⟩,⟨(R u52 Z2884 52),Z6492,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z482 76),Z4359,Z7619,(R u76 Z482 76)⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z5823 u114 114),Z2207,Z2207⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨Z685,(R Z4915 u114 114),Z685,Z685⟩,⟨(R Z1496 u94 94),Z5377,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2384 126),Z6026,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨Z911,Z5037,Z911,Z911⟩,⟨(R u103 Z1803 103),(R Z5482 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,Z6268,Z2659,Z2659⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7209,(R u65 Z21 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5069,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5536 u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6340,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4055,Z7470,(R (R u7 Z317 7) u39 39)⟩,⟨Z1106,Z5175,Z1106,Z1106⟩,⟨(R u36 Z2048 36),(R Z5762 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2946 57),Z6616,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4563,Z7679,(R u76 Z579 76)⟩,⟨(R u28 Z1346 28),(R Z5292 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,(R Z5853 u114 114),Z2242,Z2242⟩,⟨(R u63 Z3231 63),Z6813,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z758,Z4944,Z758,Z758⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5400,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6082,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3495,Z6940,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7279,(R u1 Z45 1)⟩,⟨(R u28 Z987 28),Z5092,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u103 Z1908 103),(R Z5566 u114 114),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2761,Z6390,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z405 1),Z4183,Z7533,(R u1 Z405 1)⟩,⟨(R u7 Z1143 7),Z5200,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5783,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6674,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z611,Z4635,Z7788,Z611⟩,⟨(R Z1391 u92 92),Z5317,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2278 76),Z5926,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3335,Z6862,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z840 65),Z4975,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6150,Z2498,Z2498⟩,⟨Z3534,Z6979,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z7340,Z141⟩,⟨Z1038,Z5138,Z1038,Z1038⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨(R u63 Z2830 63),Z6446,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4271,Z7572,(R Z462 u12 12)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5220,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2177,(R Z5805 u114 114),Z2177,Z2177⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6718,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z653,Z4711,Z7833,Z653⟩,⟨Z1461,Z5364,Z1461,Z1461⟩,⟨Z2325,Z5996,Z2325,Z2325⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨Z882,(R Z5023 u114 114),Z882,Z882⟩,⟨Z1756,Z5468,Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7031,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z290,Z3866,Z7403,Z290⟩,⟨Z1076,Z5157,Z1076,Z1076⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5738 u114 114),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6514,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4399 u114 114),Z7624,Z493⟩,⟨(R u121 Z1280 121),Z5272,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨(R (R Z3120 u92 92) u128 128),Z6772,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z696,Z4919,Z696,Z696⟩,⟨(R u62 Z1509 62),Z5382,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6037,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z6912,Z3446,Z3446⟩⟩,⟨⟨(R Z915 u114 114),(R Z5043 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1819 36),Z5486,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2663 u116 116),Z6276,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3651,Z7122,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,Z7224,(R u65 Z32 65)⟩,⟨Z973,Z5074,Z973,Z973⟩,⟨Z1876,Z5551,Z1876,Z1876⟩,⟨(R u52 Z2684 52),Z6356,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4083,Z7478,(R u7 Z338 7)⟩,⟨Z1115,(R Z5180 u114 114),Z1115,Z1115⟩,⟨(R u103 Z2064 103),Z5766,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2950 121),Z6633,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4583,Z7712,(R u76 Z587 76)⟩,⟨(R u28 Z1351 28),Z5296,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u36 Z2247 36),(R Z5858 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6821,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z4948,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5405 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6100,Z2463,Z2463⟩,⟨Z3503,Z6951,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7293,(R u65 Z65 65)⟩,⟨Z997,Z5097,Z997,Z997⟩,⟨(R Z1922 u69 69),(R Z5573 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2770,Z6408,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z422 65),Z4215,Z7541,(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5204,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5790 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6685,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z623,Z4659,Z7804,Z623⟩,⟨(R u28 Z1398 28),(R Z5321 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2287 76),Z5956,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,Z6866,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R Z5006 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5454,Z1706,Z1706⟩,⟨(R Z2505 u128 128),Z6172,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3548,Z7011,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z3824,Z7372,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1047,(R Z5142 u114 114),Z1047,Z1047⟩,⟨Z1961,Z5720,Z1961,Z1961⟩,⟨(R u63 Z2843 63),Z6462,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4291 u114 114),Z7602,(R u76 Z470 76)⟩,⟨(R u57 Z1245 57),Z5230,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,Z5811,Z2186,Z2186⟩,⟨(R u57 Z3034 57),Z6726,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z663,Z4723,Z7847,Z663⟩,⟨(R Z1471 u61 61),Z5368,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2342,Z6004,Z2342,Z2342⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨Z888,Z5027,Z888,Z888⟩,⟨(R (R Z1762 u100 100) u114 114),Z5473,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2585 u54 54),Z6232,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3595,Z7062,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3875,Z7417,(R (R Z294 u69 69) u72 72)⟩,⟨Z1081,Z5161,Z1081,Z1081⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5743,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6532,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4411,Z7660,(R Z517 u12 12)⟩,⟨(R u28 Z1300 28),Z5278,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,Z5833,Z2223,Z2223⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6785,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4926,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1520 62),Z5386,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z6048,Z2401,Z2401⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨Z940,Z5048,Z940,Z940⟩,⟨(R u36 Z1825 36),Z5492,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2668 52),Z6294,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3668,Z7152,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42362 ok42362)
