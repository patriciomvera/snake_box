import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s27776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294603) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 981884780365135924) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 936849886958714892) (lf 48933703852103) (lf 48933703852103)) (lf 16040943791)) (node (node (lf 112711552966797) (lf 112163608395783) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 125358017265718) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 7010483406417541988374) (lf 13893198023) (lf 13893198023)) (lf 2105593)) (node (node (lf 1220741) (lf 128656551936028) (lf 1220741) (lf 1220741)) (node (lf 135801968320663) (lf 9150566950839874437184) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 7453340374375221149722) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 88521223348365) (lf 1117012562409111592) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 128658163056730) (lf 106115557171377) (lf 106115557171377)) (node (lf 1044961022799544484) (lf 1044936280431722544) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162463))) (node (node (node (lf 1335435) (lf 136350985551883) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 128655745876020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 7010438369321756573716) (lf 14564270279) (lf 14564270279)) (lf 2023651)) (node (node (lf 1302673) (lf 126453166162006) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1117018064128245814) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 8781442895090918227990) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 14563942551) (lf 100067101294632) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559979) (lf 128656282927176) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756454942) (lf 1044936279357980704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 6375596059) (lf 900819992575541302) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 6272559594774731063308) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 891820490707484740) (lf 131407277777063) (lf 131407277777063)) (lf 3342703))) (node (node (node (lf 1613957) (lf 837769590141796363) (lf 1613957) (lf 1613957)) (node (lf 1333122667527872548) (lf 119852807929908) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 129207314784459) (lf 7674593213570546450452) (lf 129207314784459) (lf 129207314784459)) (lf 16712130743)) (node (node (lf 5436219409) (lf 136354743648267) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 128656552181818) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 7969930271034297679894) (lf 14564352197) (lf 14564352197)) (lf 3211543)) (node (node (lf 50031738724379) (lf 900819985864507432) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 15705145430) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457315872) (lf 8781623044573571514400) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195205)) (node (node (lf 53330676293661) (lf 112163609215048) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 7453160222693544607756) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 7969885257028256448574) (lf 7047274569) (lf 7047274569)) (lf 3416479))) (node (node (node (lf 614411) (lf 1035930175722176523) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 136354743648308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362968211596) (lf 8781532965983954173972) (lf 114362968211596) (lf 114362968211596)) (lf 1121531562716496056)) (node (node (lf 12013707411) (lf 981870486713958428) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1117021362931564602) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 828753601236353050) (lf 66526963769431) (lf 66526963769431)) (lf 3178785)) (node (node (lf 8043618171440365453450) (lf 1008916274136809512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 1008926169741606998) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 936849888703545382) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 12953329809) (lf 15704883286) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 828753600296828940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080077512) (lf 8781623065464292442182) (lf 136355080077512) (lf 136355080077512)) (lf 1116978478823964700)))) (node (node (node (node (lf 155659) (lf 105564659515403) (lf 155659) (lf 155659)) (node (lf 1315073083908046852) (lf 1116992771199516724) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729796874309) (lf 8781532961585907662860) (lf 57729796874309) (lf 57729796874309)) (lf 7449944145)) (node (node (lf 139275) (lf 1035937872303685643) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 1008906378532274230) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 6494001593950499291158) (lf 16040714439) (lf 16040714439)) (lf 17249018049)) (node (node (lf 10256777031044682629126) (lf 1116978477548617756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 1117018064799334464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 7969903251635556663322) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 720662262378037388) (lf 136354743648296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7121298999747529801888) (lf 1035953273654001760) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 7969849220534656024624) (lf 61029942616135) (lf 61029942616135)) (lf 3342687))) (node (node (node (lf 1597603) (lf 102263909990452) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 981894675969933364) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 828747003763834900) (lf 15638012101) (lf 15638012101)) (lf 1859763)) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8043645209526441345082) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 1044936278686892054) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383)) (node (node (lf 1319061) (lf 123156845821992) (lf 1319061) (lf 1319061)) (node (lf 102816351084699) (lf 9150566955237920948296) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 7674728328156437577760) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 10805829787) (lf 125356540788790) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 972886383511928902) (lf 131407143526567) (lf 131407143526567)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 981884780365135883) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 15704178740) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634004080183119200394) (lf 7010555462912068419604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2039929)) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 125356808519738) (lf 3959873587) (lf 3959873587)) (node (lf 14497235140) (lf 6125039693076896153626) (lf 14497235140) (lf 14497235140)) (lf 3326231)) (node (node (lf 87421711769747) (lf 128655074705448) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 1035947774753685594) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 828759099465662500) (lf 123710025179345) (lf 123710025179345)) (lf 3162439)) (node (node (lf 10625756967207516225552) (lf 1035937877001551944) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342661) (lf 6272586616372495335436) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 8560181070686570725444) (lf 8121032777) (lf 8121032777)) (lf 94568470110236))) (node (node (node (lf 1663115) (lf 900825483422728203) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 8264979114614571089974) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 7674755343157132083220) (lf 6376005711) (lf 6376005711)) (lf 17248936159)) (node (node (lf 14161207443) (lf 8043600157037493141532) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 9150485886046581620800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 7010528444612839030810) (lf 15101272265) (lf 15101272265)) (lf 3293473)) (node (node (lf 18143888236557) (lf 13690912808) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 125359358738518) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 1335331) (lf 1035947772606201946) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 7453250294686092181516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 8781623070961850581072) (lf 129207851638955) (lf 129207851638955)) (lf 102258474024971)))) (node (node (node (node (lf 548883) (lf 11543429131) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 125356808290356) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 8781541968785162420236) (lf 114912455614661) (lf 114912455614661)) (lf 860209)) (node (node (lf 647185) (lf 15302492299) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 8265123229802647207990) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 8781415873493153955862) (lf 6510223433) (lf 6510223433)) (lf 3227907)) (node (node (lf 12282159251) (lf 9150566931048665137180) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1008918480139583560) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 6494019613846566944800) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 846764701413179532) (lf 13691617332) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933327044768) (lf 1117019166726881382) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798918) (lf 7969885249331675054128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 119856096297012) (lf 2483134469) (lf 2483134469)) (node (lf 126456052433063) (lf 1117002666804314164) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443769540) (lf 828750302298767380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8121147495)) (node (node (lf 1695919) (lf 1117012562409111563) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 900822185827434554) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107619411) (lf 7674701301061115166742) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 1777813) (lf 105557411659816) (lf 1777813) (lf 1777813)) (node (lf 846779546229620890) (lf 9150593976835685220424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 7674737335355692335136) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 10671579287) (lf 981886984891613242) (lf 10671579287) (lf 10671579287)) (node (lf 178125716103234) (lf 7969660049559096819724) (lf 178125716103234) (lf 178125716103234)) (node (lf 9076870068535266394310) (lf 972891881070067792) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249))) (node (node (node (lf 319495) (lf 128655075401782) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 128657490919476) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 8560081965106489327636) (lf 114912724082885) (lf 114912724082885)) (lf 206716307046488)) (node (node (lf 11879587985) (lf 900805692213231644) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 14497120404) (lf 7010483408616565243930) (lf 14497120404) (lf 14497120404)) (lf 3277083)) (node (node (lf 120407060603027) (lf 981886979388424232) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 128657894506592) (lf 12953575611) (lf 12953575611)) (node (lf 123710025113761) (lf 828759099599880230) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 12953329823) (lf 123158993928288) (lf 12953329823) (lf 12953329823)) (node (lf 15369609413) (lf 6272613637970259607564) (lf 15369609413) (lf 15369609413)) (node (lf 136904835916005) (lf 8191327254005001420868) (lf 136904835916005) (lf 136904835916005)) (lf 864776894657298443))) (node (node (node (lf 1206980094371930122) (lf 981890277923356683) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103915728511117) (lf 8043645207327418089526) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 8781587009179482718228) (lf 7449731147) (lf 7449731147)) (lf 16577847487)) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 128656552230976) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777865) (lf 8191120065332397817882) (lf 1777865) (lf 1777865)) (lf 3227943)) (node (node (lf 1279039888305635340) (lf 15705145384) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 15705342038) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 7674737340853250474026) (lf 15772442819) (lf 15772442819)) (lf 3227993)) (node (node (lf 11208532131) (lf 126459139424358) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278210) (lf 7305703363693911605260) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 129207784521898) (lf 13691346984)))) (node (node (node (node (lf 1204357) (lf 123156846174304) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 981890277923356724) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 8781587004781436207116) (lf 119311039013063) (lf 119311039013063)) (lf 974899)) (node (node (lf 647199) (lf 136353133035531) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1026943872557383734) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 7305703369191469744150) (lf 123709085573321) (lf 123709085573321)) (lf 3482023)) (node (node (lf 1237141) (lf 1117018062383415324) (lf 1237141) (lf 1237141)) (node (lf 34638576050203) (lf 1117004871196672072) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7305703374689027883040) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 4228128799) (lf 15302230068) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 8781623053369664536624) (lf 131407277777123) (lf 131407277777123)) (lf 3424615))) (node (node (node (lf 4630814725) (lf 126450682724363) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 15302492212) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 7674566191972782178324) (lf 120410416455883) (lf 120410416455883)) (lf 7986798647)) (node (node (lf 3288473613) (lf 1117015860944044043) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 9150485882748046737466) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 8781532967083465801750) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 14564139169) (lf 119852807651368) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 1117021363871088712) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 8781541979780278698016) (lf 53332690018337) (lf 53332690018337)) (lf 3506497)) (node (node (lf 14966579351) (lf 112163072344128) (lf 14966579351) (lf 14966579351)) (node (lf 178125716103172) (lf 5682272791614206427148) (lf 178125716103172) (lf 178125716103172)) (node (lf 9076870068535266164902) (lf 1071975470918910040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506553))) (node (node (node (lf 1138699) (lf 102263910219834) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 128657893621812) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260804) (lf 1044936278552674324) (lf 114362968260804) (lf 114362968260804)) (lf 136904835801273)) (node (node (lf 1543675923) (lf 981879287236476956) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 9150593969139103825978) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 7674566195271317061658) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 120409073868947) (lf 125357210992680) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 136354744336504) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976446263456) (lf 855785095410728998) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162443)) (node (node (lf 15100813469) (lf 136353133461624) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 7674566187574735667212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093924) (lf 8191291226307494019142) (lf 136355080093924) (lf 136355080093924)) (lf 1008892084880637963))) (node (node (node (lf 112711552868493) (lf 1035933474257109003) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 900819986804178998) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 7010456384819777716246) (lf 14027448523) (lf 14027448523)) (lf 140753999085758)) (node (node (lf 1220755) (lf 1026926278626246684) (lf 1220755) (lf 1220755)) (node (lf 105015642841239) (lf 128655746056256) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 7969786158045244817434) (lf 16711950553) (lf 16711950553)) (lf 3457321)) (node (node (lf 103914654638235) (lf 15301525544) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 8486511200076538052698) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 882806693846089776) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 11476983971) (lf 136355146727544) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8781442889593360089100) (lf 1646665) (lf 1646665)) (lf 16040943847) (lf 15301148683))))) (node (node (node (node (node (lf 286725) (lf 100067101990966) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1008906378532012084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 972878683977744396) (lf 57729796874311) (lf 57729796874311)) (lf 16040911055)) (node (node (lf 6346382602072256233604) (lf 109960491614280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 128656552149046) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7305631311597431685142) (lf 14966972619) (lf 14966972619)) (lf 2105569)) (node (node (lf 10537312389) (lf 1117004868243882012) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 1026943873228472384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 7453376403172240179226) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715)) (node (node (lf 103914654638229) (lf 125359358738472) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 1117018066544164954) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909249589412) (lf 1071957878195994672) (lf 125909249589412) (lf 125909249589412)) (lf 3211615))) (node (node (node (lf 1597579) (lf 136350985707640) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1116998268757737524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 7674521155976508391444) (lf 15638012103) (lf 15638012103)) (lf 2023635)) (node (node (lf 1433745) (lf 15704612950) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1053968768856539190) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 855785094336987158) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244301)) (node (node (lf 1515671) (lf 109962706092072) (lf 1515671) (lf 1515671)) (node (lf 105016045559963) (lf 1117002666804428872) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393488019486) (lf 7231979448788838760480) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440955)) (node (node (lf 4228112407) (lf 112162401255478) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 972885284000301124) (lf 135805324288199) (lf 135805324288199)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 123151745466420) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 6494019607249497178132) (lf 129207314800843) (lf 129207314800843)) (lf 2023655)) (node (node (lf 1187981) (lf 136354743804024) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1117004870257147962) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 8191291199919214952470) (lf 14564352149) (lf 14564352149)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 981884780365135912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 136353133035606) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 8781650066171335786528) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227973)) (node (node (lf 10625612834976808796176) (lf 109962706206792) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369543875) (lf 7674521151578461880332) (lf 15369543875) (lf 15369543875)) (node (lf 7047274537) (lf 8781623061066245931070) (lf 7047274537) (lf 7047274537)) (lf 3383707))) (node (node (node (lf 1155211) (lf 128655343173643) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 128658296324148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 7674737328758622568468) (lf 1695823) (lf 1695823)) (lf 2105533)) (node (node (lf 14161191059) (lf 125354794975260) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 918844288031850560) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7453232287984164061210) (lf 66526426882121) (lf 66526426882121)) (lf 3211553)) (node (node (lf 8043618172539877081226) (lf 125357747929128) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 125358956036182) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 972878685722574886) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 15100813457) (lf 136350985551958) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 7453232280287582666764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 8781650087062056714310) (lf 131407411962059) (lf 131407411962059)) (lf 11543052299)))) (node (node (node (node (lf 286731) (lf 109962706092043) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 900822184887795764) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 7453376395475658784780) (lf 57730333745221) (lf 57730333745221)) (lf 7449944113)) (node (node (lf 139271) (lf 1117002668079775816) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 125356540084278) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 828753600967917590) (lf 16040845519) (lf 16040845519)) (lf 17248821441)) (node (node (lf 10256777044238822162438) (lf 1026940572277620764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 1117021363334217792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 8191264180520473935898) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 846764701413228692) (lf 136355146301480) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545776) (lf 128658163105888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 7674728336952530599984) (lf 61029942616103) (lf 61029942616103)) (lf 3375457))) (node (node (node (lf 873787397950750852) (lf 105557411659787) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 100067236438178) (lf 1008916274136809524) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564335817) (lf 7010456383720266088468) (lf 14564335817) (lf 14564335817)) (lf 1728691)) (node (node (lf 1695883) (lf 125358956036107) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 8265006138411358617658) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229322158224) (lf 1071957876451164182) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211535)) (node (node (lf 12416458901) (lf 15302230056) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221098) (lf 1026943873765343304) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321423) (lf 7969876233336327274528) (lf 15101321423) (lf 15101321423)) (lf 3277119)) (node (node (lf 10805829783) (lf 128655075672118) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1044943977549987910) (lf 135805726941383) (lf 135805726941383)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 125356539822091) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 136347495612468) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456714) (lf 7231916391796985692180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1693419988264484952)) (node (node (lf 1319057) (lf 136355146301451) (lf 1319057) (lf 1319057)) (node (lf 12550856883) (lf 128655343403066) (lf 12550856883) (lf 12550856883)) (node (lf 14497235092) (lf 6272613645666841002010) (lf 14497235092) (lf 14497235092)) (lf 3162395)) (node (node (lf 102815008792731) (lf 864793387331960872) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 128657491853402) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490649) (lf 8560081973902582349860) (lf 141302345490649) (lf 141302345490649)) (lf 3211591)) (node (node (lf 10625756967207516209168) (lf 128656283631688) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369576645) (lf 828747003226963980) (lf 15369576645) (lf 15369576645)) (node (lf 8121032745) (lf 7969930296323065118788) (lf 8121032745) (lf 8121032745)) (lf 85765396856843))) (node (node (node (lf 1155085) (lf 112163071459339) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1026922981836144694) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7969930269934786052116) (lf 7449747535) (lf 7449747535)) (lf 17248936127)) (node (node (lf 12013756563) (lf 1026920781068025884) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 112163071639616) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 7305676349792728727578) (lf 16711950553) (lf 16711950553)) (lf 3326241)) (node (node (lf 15944730714125) (lf 119860458373160) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1035951066443415638) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 7010555475006696325162) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 2617548835) (lf 128657491591258) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 8781415867995595816972) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139978) (lf 8781650092559614853200) (lf 130857656139978) (lf 130857656139978)) (lf 102263909990440)))) (node (node (node (node (lf 548899) (lf 119858310889483) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 128655343173684) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 8191264172823892541452) (lf 119310502125765) (lf 119310502125765)) (lf 663601)) (node (node (lf 385035) (lf 126457528238091) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1026940574022451254) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 828759098526138390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260675)) (node (node (lf 12282224791) (lf 9150593952646429409308) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 125358017413192) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244826) (lf 8781415878990712094752) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 1302559) (lf 11543429172) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 136355147186296) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 8560181059691454447664) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 123154631229492) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 13690912820) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 7010483405318030360596) (lf 1663051) (lf 1663051)) (lf 8121147479)) (node (node (lf 927837191354318986) (lf 1117012563684425818) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751783085) (lf 8043681238323460374586) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 8781505945485701529622) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 14564139157) (lf 109955995041832) (lf 14564139157) (lf 14564139157)) (node (lf 855786745484361882) (lf 1035953272043389000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 7969885240535582031904) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408193)) (node (node (lf 12819095707) (lf 1008908582655885370) (lf 12819095707) (lf 12819095707)) (node (lf 1459205866317692932) (lf 8191020978444014092300) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394278) (lf 1044949475108126800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633))) (node (node (node (lf 581639) (lf 864793387331960843) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 1117012562409111604) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 8781442893991406600212) (lf 114912724082829) (lf 114912724082829)) (lf 141303956300009)) (node (node (lf 14027071633) (lf 981870486713860124) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1026943872825819194) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7231844337501482516506) (lf 52232775721031) (lf 52232775721031)) (lf 3293467)) (node (node (lf 120409073885339) (lf 1008908577555300392) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372703) (lf 1117015866581385312) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490593) (lf 7231916401692590342182) (lf 141302345490593) (lf 141302345490593)) (lf 3342663)) (node (node (lf 15100813471) (lf 15302492332) (lf 15100813471) (lf 15100813471)) (node (lf 13758931077) (lf 6493974566855176880140) (lf 13758931077) (lf 13758931077)) (node (lf 128108608659657) (lf 8560262135479863541828) (lf 128108608659657) (lf 128108608659657)) (lf 85767678558219))) (node (node (node (lf 1206980094170578948) (lf 1008911876090232843) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 1026926280371077174) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 8781695095570539806740) (lf 6375989319) (lf 6375989319)) (lf 16577716415)) (node (node (lf 29139004465171) (lf 1026922980091314204) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 1117004870659801152) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040025) (lf 8781415875692177211418) (lf 2040025) (lf 2040025)) (lf 3260711)) (node (node (lf 1279038238836817932) (lf 136353133035560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421881) (lf 136354743648342) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 8781541985277836836906) (lf 15772442787) (lf 15772442787)) (lf 3277145)) (node (node (lf 11476967587) (lf 15705342124) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 7453277316283856453644) (lf 126457260597442) (lf 126457260597442)) (lf 1071985919098699946) (lf 5771689995)))) (node (node (node (node (lf 1335429) (lf 15302230027) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1008911876090232884) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 5682272796012252938260) (lf 128107132035271) (lf 128107132035271)) (lf 811059)) (node (node (lf 647215) (lf 123151745466379) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053965470321606710) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 7674638250666331865110) (lf 123709085556937) (lf 123709085556937)) (lf 3547567)) (node (node (lf 12416376981) (lf 9150620974244193681436) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629418) (lf 1008916274136924232) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 7969786161343779700768) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 6375612447) (lf 126455380754484) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 972881985465417790) (lf 128108608643239) (lf 128108608643239)) (lf 3539303))) (node (node (node (lf 1155205) (lf 15704612916) (lf 1155205) (lf 1155205)) (node (lf 57727649128485) (lf 126457528238132) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509478091) (lf 8781370836397368541204) (lf 129206509478091) (lf 129206509478091)) (lf 7986667575)) (node (node (lf 5435957261) (lf 126459138850827) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 981896881435787322) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 7674737329858134196246) (lf 1728659) (lf 1728659)) (lf 3277077)) (node (node (lf 1777849) (lf 123151745187880) (lf 1777849) (lf 1777849)) (node (lf 12953559213) (lf 123158993305686) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 7969930276531855818784) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 14966841503) (lf 105564659695680) (lf 14966841503) (lf 14966841503)) (node (lf 13490495683) (lf 5903633720499123699724) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 1044957171689521246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321))) (node (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1117015860944044084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 7305793440084505690132) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410315186392)) (node (node (lf 1812111379) (lf 125355869569052) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1035953271103864890) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151174) (lf 8781370839695903424538) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440925)) (node (node (lf 6862900449933387776138) (lf 1035933474257109032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 128658297159782) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564909216) (lf 882806693175001126) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195211)) (node (node (lf 106113677893777) (lf 119858310889558) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 8191075021639542636556) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 8560226107782356140102) (lf 128108541542600) (lf 128108541542600)) (lf 1035913683047514123))) (node (node (node (lf 95118293049477) (lf 128655745875979) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 1026930678417653814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 7674539171474529533974) (lf 14027448519) (lf 14027448519)) (lf 140753998954686)) (node (node (lf 10537312403) (lf 1026930676672823324) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 8265123235300205346880) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 909828290133966874) (lf 16711885001) (lf 16711885001)) (lf 3522857)) (node (node (lf 86322065875085) (lf 1008926169741606952) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1053965472737525850) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474179749) (lf 891813893100847152) (lf 128108474179749) (lf 128108474179749)) (lf 3440987)) (node (node (lf 12013854883) (lf 864791188308672564) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 882806691430170636) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994831) (lf 15301959720))))) (node (node (node (node (node (lf 548869) (lf 102266124582923) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 125356539822132) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1044936278015803404) (lf 57730333745223) (lf 57730333745223)) (lf 16040911023)) (node (node (lf 7526974222789667537028) (lf 981894679258415176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1117004869988712502) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 7674566193072293806102) (lf 16040714443) (lf 16040714443)) (lf 2105537)) (node (node (lf 1237015) (lf 981870486714236956) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1035953271506518080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 7674737332057157451802) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867)) (node (node (lf 103914654638221) (lf 126459138850856) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 1053968771272458330) (lf 106115288670369) (lf 106115288670369)) (node (lf 127558718357668) (lf 7305766433879904206896) (lf 127558718357668) (lf 127558718357668)) (lf 3277151))) (node (node (node (lf 1335443) (lf 100059182432267) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 112163608395828) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399365) (lf 6125012668180596998164) (lf 14027399365) (lf 14027399365)) (lf 2023603)) (node (node (lf 1695889) (lf 136347495612427) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1117021362663129142) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 891813891356016662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260685)) (node (node (lf 1777815) (lf 13691617320) (lf 1777815) (lf 1777815)) (node (lf 105015911276699) (lf 1026940575230410824) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 7305766425083811184672) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506491)) (node (node (lf 6375596055) (lf 100067101556790) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 828743704692031500) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1044942878038360132) (lf 128108608413863) (lf 128108608413863)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 15301525556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 129207314768067) (lf 7453250299084138692628) (lf 129207314768067) (lf 129207314768067)) (lf 2023607)) (node (node (lf 10805715085) (lf 128658296324107) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 981886979388653626) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 8781587010278994346006) (lf 14161584277) (lf 14161584277)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 1008906378532012072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1008926176989413466) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738332016672) (lf 828753601907441700) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260741)) (node (node (lf 10625756950164884652048) (lf 981894681473007688) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758963909) (lf 8781325796003048243212) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 7674737355146901635140) (lf 66527500755017) (lf 66527500755017)) (lf 85771235328007))) (node (node (node (lf 1269899) (lf 128655343837242) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 136355146301492) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 7969885233938512265236) (lf 5436465227) (lf 5436465227)) (lf 2097340)) (node (node (lf 10403111059) (lf 128653329858588) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 900825484362317888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 6494019610548032061466) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 1286173) (lf 1035937872303685672) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 1035947767908483158) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 999900283486847014) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 15101075617) (lf 1008926174841929818) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 6494019602851450667020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962027) (lf 8781587038866296668234) (lf 131407411962027) (lf 131407411962027)) (lf 11543863336)))) (node (node (node (node (lf 548875) (lf 13691617291) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 112162668757044) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 7674737324360576057356) (lf 57730333810761) (lf 57730333810761)) (lf 7449747505)) (node (node (lf 253969) (lf 119860458774618) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1035927976699150390) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 6494019608349008805910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162371)) (node (node (lf 10256777044239291965446) (lf 8486484144393913319452) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 112163608510536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 8560199061995336056858) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 846764701413228684) (lf 100067101294644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545760) (lf 1117018066946818144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 7969876242132420296752) (lf 57731273252903) (lf 57731273252903)) (lf 3408225))) (node (node (node (lf 1089541) (lf 5771788299) (lf 1089541) (lf 1089541)) (node (lf 126455515504802) (lf 125357747929140) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638077641) (lf 7674539170375017906196) (lf 15638077641) (lf 15638077641)) (lf 135255098540210)) (node (node (lf 1433759) (lf 125358956437594) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 1026926280639512634) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229187940496) (lf 7231979443291280621590) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244303)) (node (node (lf 14563942549) (lf 126455380754472) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844221082) (lf 8486511190180933402696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321375) (lf 8191237162221244547104) (lf 15101321375) (lf 15101321375)) (lf 3309887)) (node (node (lf 12819112095) (lf 1116992774689718326) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 1071965575314260038) (lf 135805726941351) (lf 135805726941351)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 125356540518454) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 125358956036148) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 7305703368091958116372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 206716307161192)) (node (node (lf 1450129) (lf 136355146457208) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 1026940574290886714) (lf 12282388643) (lf 12282388643)) (node (lf 118761350267028) (lf 6493974574551758274586) (lf 118761350267028) (lf 118761350267028)) (lf 3195163)) (node (node (lf 120407194837147) (lf 112162668757032) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405495) (lf 1117012568046501978) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 1044936279626416164) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)) (node (node (lf 10805829789) (lf 1117002670294368328) (lf 10805829789) (lf 10805829789)) (node (lf 13490495621) (lf 7010456379322219577356) (lf 13490495621) (lf 13490495621)) (node (lf 7047028777) (lf 8560226106682844512324) (lf 7047028777) (lf 7047028777)) (lf 837755296490422283))) (node (node (node (lf 9887580933094851559428) (lf 105558888153099) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 1053944579600367670) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 8191291198819703324692) (lf 5302214727) (lf 5302214727)) (lf 17248805055)) (node (node (lf 14161240211) (lf 1053942378832248860) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 981896881838440512) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 7453250302382673575962) (lf 1843417) (lf 1843417)) (lf 3178789)) (node (node (lf 18143888187405) (lf 123158993305640) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 128657893621846) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 7305703380186586021930) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 2885984291) (lf 1117012565899018330) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 7010555458514021908492) (lf 127007486189767) (lf 127007486189767)) (lf 130857656139946) (lf 105557411561483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858311290970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1116994970222805044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 7969930265536739541004) (lf 128106595147973) (lf 128106595147973)) (lf 7047094321)) (node (node (lf 385031) (lf 15705145355) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1053962171786674230) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 7010555464011580047382) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 100066162565266) (lf 1035953269090598940) (lf 100066162565266) (lf 100066162565266)) (node (lf 136352328261814) (lf 1035940077903855688) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489179290) (lf 7010555469509138186272) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 2214846491) (lf 119858310889524) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1117021365884354662) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 8781541988576371720240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 15301246987) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 119860458373172) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486230763019452426) (lf 7231844334202947633172) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 8121147447)) (node (node (lf 1187857) (lf 1035951066443415563) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8265042167208377647162) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 7305793441184017317910) (lf 6107586579) (lf 6107586579)) (lf 3178773)) (node (node (lf 1515681) (lf 13690634280) (lf 1515681) (lf 1515681)) (node (lf 12953559227) (lf 128658162909256) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 8191246169420499304480) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 14966579355) (lf 125356809224250) (lf 14966579355) (lf 14966579355)) (node (lf 1459205866317692932) (lf 8559955859918876213260) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8781695141208057757862) (lf 1071971072872398928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3449251))) (node (node (node (lf 1646737) (lf 112162668757003) (lf 1646737) (lf 1646737)) (node (lf 129204361715875) (lf 125359358738484) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 882806691967041556) (lf 112713566560397) (lf 112713566560397)) (lf 136905775456441)) (node (node (lf 14027202705) (lf 125354794876956) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 8486511182484352008250) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 7305631313796454940698) (lf 52232775720983) (lf 52232775720983)) (lf 3326235)) (node (node (lf 102815008776339) (lf 125356808290344) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575607) (lf 126459139686502) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 7305703377987562766374) (lf 141302345441489) (lf 141302345441489)) (lf 3424585)) (node (node (lf 10805813393) (lf 126457528811622) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 828750301761896460) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 7674755370644922777670) (lf 136904835915977) (lf 136904835915977)) (lf 981870486713761803))) (node (node (node (lf 95118293082253) (lf 125357210992651) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123812) (lf 1053947878135300150) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 5903651740395191353366) (lf 7449731143) (lf 7449731143)) (lf 16040845503)) (node (node (lf 1243008891726479364) (lf 9150422815860589019164) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 981890277923536960) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 7305703371390492999706) (lf 136904298930377) (lf 136904298930377)) (lf 3309863)) (node (node (lf 88521223397525) (lf 119852807929896) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 136355146301526) (lf 106115691421873) (lf 106115691421873)) (node (lf 8634112179769926238370) (lf 7674755355251759988778) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342681)) (node (node (lf 12013838499) (lf 136354744074360) (lf 12013838499) (lf 12013838499)) (node (lf 126457663258823) (lf 7969786150348663422988) (lf 126457663258823) (lf 126457663258823)) (lf 1957999) (lf 123151745089547)))) (node (node (node (node (lf 1597573) (lf 126455380754443) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 125357210992692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 5903633724897170210836) (lf 14027399367) (lf 14027399367)) (lf 679987)) (node (node (lf 81605370723245044590002182) (lf 15301525515) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1035953270835429430) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 7969786155846221561878) (lf 114912724066449) (lf 114912724066449)) (lf 3383707)) (node (node (lf 14563860629) (lf 1117021360918298652) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 125357748043848) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 8781442900588476366880) (lf 52232909938767) (lf 52232909938767)) (lf 3522871)) (node (node (lf 2080595991) (lf 15704883252) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 1044939579503476798) (lf 135805726957799) (lf 135805726957799)) (lf 3285391))) (node (node (node (lf 1220741) (lf 136347495333899) (lf 1220741) (lf 1220741)) (node (lf 10920940892388331929636) (lf 15705145396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 7674584206371291693076) (lf 120410282221763) (lf 120410282221763)) (lf 2040055)) (node (node (lf 3288604689) (lf 15705341963) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 1008918479200059450) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 7969885235038023893014) (lf 14698569923) (lf 14698569923)) (lf 3326229)) (node (node (lf 972878685320429716) (lf 15301247016) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559197) (lf 15302492246) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 8191291205416773091360) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 981890283426496576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 6493929530858903093260) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1071984267011932264) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 221195) (lf 1008908580441292858) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 126459138850868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968260748) (lf 7674728321559367811092) (lf 114362968260748) (lf 114362968260748)) (lf 1153058410315186360)) (node (node (lf 1812127763) (lf 1116987276057837596) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 128658162794554) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 7453223280784909303834) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 8043492070650799079562) (lf 112163608395816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1117019165116268646) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564843680) (lf 891813892429758502) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244363)) (node (node (lf 123705863938193) (lf 15302230102) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 8781370831999322030092) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 8781587036667273412678) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 128653329661963))) (node (node (node (lf 112710479093893) (lf 128655746490432) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 1053952276181876790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 6493974572352735019030) (lf 14966989007) (lf 14966989007)) (lf 140753462083774)) (node (node (lf 10537312389) (lf 9150485866255372320796) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 1026940574693539904) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 936849887898239002) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 103914386186389) (lf 125358956036136) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 9150593986731289870426) (lf 141300197744817) (lf 141300197744817)) (node (lf 127558718603460) (lf 936849889374634032) (lf 127558718603460) (lf 127558718603460)) (lf 3490139)) (node (node (lf 15235080355) (lf 112162400288820) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 891813890684928012) (lf 48933166964805) (lf 48933166964805)) (lf 131407411994799) (lf 15704612904))))) (node (node (node (node (node (lf 155655) (lf 102266125246522) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 128655074705460) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852101) (lf 7969876222341210996748) (lf 48933703852101) (lf 48933703852101)) (lf 1076488969238724782)) (node (node (lf 7527046280383705464964) (lf 125357748478024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 981884780365398070) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8781370837496880168982) (lf 14966972615) (lf 14966972615)) (lf 17249018081)) (node (node (lf 10256632915856606773254) (lf 125354795253788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 128658162843712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 8781541976481743814682) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251)) (node (node (lf 103914386137229) (lf 15705341992) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 1117021365079048282) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7674701315354766327856) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 1597587) (lf 102258474123275) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 109956934729780) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 6272586620770541846548) (lf 14564270277) (lf 14564270277)) (lf 1859795)) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 918839889582620730) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 936849887629803542) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221)) (node (node (lf 14564139159) (lf 119858310889512) (lf 14564139159) (lf 14564139159)) (node (lf 105015911211163) (lf 1053962172994633800) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 7674701306558673305632) (lf 15101321435) (lf 15101321435)) (lf 3522875)) (node (node (lf 6375858207) (lf 981884785868357686) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 7010429357724455305228) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 936857586492899398) (lf 131407143526599) (lf 131407143526599)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 100061329932299) (lf 13221601413) (lf 13221601413)) (node (lf 1342097980609806346) (lf 126450683002932) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043708269824413548682) (lf 8781415872393642328084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943)) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 1008908577555529786) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 8781623039076013375510) (lf 14564237461) (lf 14564237461)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 125356539822120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 125358956970074) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401054597152) (lf 7453250307880231714852) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342661)) (node (node (lf 10625756967207516225564) (lf 125357748748360) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907840344261) (lf 6125012663782550487052) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 7969885260326791331908) (lf 66527500754985) (lf 66527500754985)) (lf 94568469200907))) (node (node (node (lf 1400971) (lf 1116994970222805003) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8043618185729653817398) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8781541973183208931348) (lf 5436465223) (lf 5436465223)) (lf 17249001695)) (node (node (lf 12013723795) (lf 1116978477548339228) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1026930679088742464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346977352) (lf 828755800259641370) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3277089)) (node (node (lf 18143888236565) (lf 1117002666804314152) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 128657490919510) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1044936279760633894) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 8265006124671624773776) (lf 125358956707930) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 828755799320117260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 8560262142076933308496) (lf 131407411765419) (lf 131407411765419)) (lf 100059182333963)))) (node (node (node (node (lf 286739) (lf 13691617419) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1008908577555300404) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527527676485877828) (lf 7969885229540465754124) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 860241)) (node (node (lf 385041) (lf 15302492171) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 128655074967606) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7674611229068567592982) (lf 1712209) (lf 1712209)) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 1053962170041843740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 981896882375311432) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 828753601639006240) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 846763051944411276) (lf 109962706092084) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595480224) (lf 1117021365481701472) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 7674737344151785357360) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 119852807651339) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375714) (lf 128656282812468) (lf 126456052375714) (lf 126456052375714)) (node (lf 15638143177) (lf 6272613642368306118676) (lf 15638143177) (lf 15638143177)) (lf 2023543)) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 4362477609) (lf 918844287629197370) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 7305766419586253045782) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 1515669) (lf 136350985551912) (lf 1515669) (lf 1515669)) (node (lf 855787295844155546) (lf 1053965471529566280) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 8781532972581023940640) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 14966595743) (lf 112162669690938) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1044946176573243466) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))) (node (node (node (lf 188423) (lf 1035927976698888203) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1035947767908483124) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478159274122) (lf 7674638249566820237332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 206716307161176)) (node (node (lf 1712273) (lf 837755296490520604) (lf 1712273) (lf 1712273)) (node (lf 12282388627) (lf 1053962172055109690) (lf 12282388627) (lf 12282388627)) (node (lf 14094467220) (lf 828750302701420570) (lf 14094467220) (lf 14094467220)) (lf 3244315)) (node (node (lf 102814874558611) (lf 102260353220648) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 125359359623264) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 828755801064947750) (lf 141302345490641) (lf 141302345490641)) (lf 3260743)) (node (node (lf 123705863954589) (lf 119860459044954) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 7453178237092054122508) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 8781587035567761784900) (lf 66527500509225) (lf 66527500509225)) (lf 837755301926486044))) (node (node (node (lf 1206973497100812292) (lf 105562445103168) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 7379562420672666271798) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8560226080294565445652) (lf 6375989323) (lf 6375989323)) (lf 16577847519)) (node (node (lf 7748434236364146507923) (lf 918836589034422300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 125358017347648) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 7674611231267590848538) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 1279039888305635348) (lf 15302492200) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 126459138850902) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 7969786166841337839658) (lf 15504007331) (lf 15504007331)) (lf 3178841)) (node (node (lf 2886000675) (lf 125359359361120) (lf 2886000675) (lf 2886000675)) (node (lf 113263121064130) (lf 7231916387398939181068) (lf 113263121064130) (lf 113263121064130)) (lf 130857655943338) (lf 109960491499560)))) (node (node (node (node (lf 1138821) (lf 123156845821963) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 900825483422728244) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 8191291194421656813580) (lf 13490512069) (lf 13490512069)) (lf 1657385142991847472)) (node (node (lf 385055) (lf 15705145483) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 7231916392896497319958) (lf 123709085573325) (lf 123709085573325)) (lf 3449251)) (node (node (lf 10805764245) (lf 128658162548764) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 128656552296520) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 7231916398394055458848) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 2214846487) (lf 123156845822004) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 8560262124484747264048) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 15301959732) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 123158993305652) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 7305631310497920057364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986798679)) (node (node (lf 2214731789) (lf 128657893621771) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1026930678686089274) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 7674728322658879438870) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 1777825) (lf 5771788328) (lf 1777825) (lf 1777825)) (node (lf 12685107373) (lf 1117018065336205384) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 8560181050895361425440) (lf 53332690018385) (lf 53332690018385)) (lf 3473729)) (node (node (lf 12819095703) (lf 900825490133680192) (lf 12819095703) (lf 12819095703)) (node (lf 1459205866317692932) (lf 8781316788803793485836) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076843046387410583718) (lf 1044953873154637912) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785))) (node (node (node (lf 13422952580) (lf 102260353220619) (lf 13422952580) (lf 13422952580)) (node (lf 129205167055019) (lf 1035951066443415604) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 936849887495585812) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185273)) (node (node (lf 1204243) (lf 112161730035740) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1053965470590042170) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 7453205266386399789082) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 120409073901723) (lf 900825483422728232) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 15705342156) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564909264) (lf 7969786164642314584102) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457353)) (node (node (lf 12953329821) (lf 15705145516) (lf 12953329821) (lf 12953329821)) (node (lf 15369543813) (lf 7010483400919983849484) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 7969930297422576746566) (lf 136904835899593) (lf 136904835899593)) (lf 981870490002604060))) (node (node (node (lf 112710479126669) (lf 125357211607104) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 918844287360761910) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 828747003898052630) (lf 7449862223) (lf 7449862223)) (lf 140753999085790)) (node (node (lf 10537312403) (lf 8043645193033766928412) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 125357211172928) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 7453277323980437848090) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 88521223397517) (lf 123151745466408) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 1026943874973302874) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425541) (lf 8781623050071129653290) (lf 128108474425541) (lf 128108474425541)) (lf 3359067)) (node (node (lf 15235063971) (lf 1117019162968784998) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250626) (lf 8560081960708442816524) (lf 126457663250626) (lf 126457663250626)) (lf 1648378493358686254) (lf 123154631229480)))) (node (node (node (node (lf 1204363) (lf 15704883211) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1035933474257109044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 6493929535256949604372) (lf 128107668906183) (lf 128107668906183)) (lf 1666396739890462770)) (node (node (lf 1187979) (lf 126450683002891) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 128658162761782) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8560081966206000955414) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 1319063) (lf 11543150632) (lf 1319063) (lf 1319063)) (node (lf 1414162721943142426) (lf 1035937872303800392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 972878685319921696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 4228112411) (lf 136350985551924) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 6124985642184786214924) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1071961177267748926) (lf 131407277777095) (lf 131407277777095)) (lf 3309935))) (node (node (node (lf 1351813) (lf 136348770959412) (lf 1351813) (lf 1351813)) (node (lf 1333122667527872550) (lf 136353133035572) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 129206375243971) (lf 828753600833699860) (lf 129206375243971) (lf 129206375243971)) (lf 16712130791)) (node (node (lf 5436088337) (lf 15705342091) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 125358017298490) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 8781541974282720559126) (lf 14698569875) (lf 14698569875)) (lf 3162391)) (node (node (lf 1269787) (lf 15703900200) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 126457528238166) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 8781587015776552484896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178821)) (node (node (lf 1318945) (lf 125357211877440) (lf 1318945) (lf 1318945)) (node (lf 13758931139) (lf 7305586270103599759372) (lf 13758931139) (lf 13758931139)) (node (lf 8121032807) (lf 7674737351848366751806) (lf 8121032807) (lf 8121032807)) (lf 3219847))) (node (node (node (lf 352267) (lf 125356808290315) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 15705342004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713499443340) (lf 7969876226739257507860) (lf 112713499443340) (lf 112713499443340)) (lf 1153058410315055288)) (node (node (lf 10403094675) (lf 112160655441948) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1117018064396681274) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 6272640667264605274138) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 8043618172539944263818) (lf 109956934729768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 136355146989688) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214162190496) (lf 909828290939273254) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342667)) (node (node (lf 123708011454621) (lf 126455380754518) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 6272631652368769122316) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 8560262136579375169606) (lf 136355080093896) (lf 136355080093896)) (lf 1116978477548142603))) (node (node (node (lf 112711552835717) (lf 1116998268757737483) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 981896881167351862) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 828750302432985110) (lf 16040730831) (lf 16040730831)) (lf 135255903944894)) (node (node (lf 1286293) (lf 125358017052700) (lf 1286293) (lf 1286293)) (node (lf 135802505322663) (lf 1053962172457762880) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1044936278955327514) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 103914386186381) (lf 1035947767908483112) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744801) (lf 1035953273251348570) (lf 141300197744801) (lf 141300197744801)) (node (lf 127558718603428) (lf 972878686393663536) (lf 127558718603428) (lf 127558718603428)) (lf 3539291)) (node (node (lf 12013887651) (lf 100061329932340) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 909828289194442764) (lf 57729259987013) (lf 57729259987013)) (lf 16040943823) (lf 11543150603))))))
set_option maxRecDepth 524288 in
private def p27776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0230fc7ab0c3d005634980148d231a4400a4eef80a23c4a748c0dd009e3a420a1c1950285392e0338e4a9c8f019c7234e4980ce392271ec0671c793af60268e149c0b033c7024e1b81a6386a223c069088d021e0318086889301a4224444d80d21132131c06704c5096e033825a84bb019c12e425f80ce097a6fec0671bf909860338260810b018c042408380c6020a6fcc0651bf10576032815c82b701940ad416180ca0582713c3a31c4d385e01f8e169d47033c7514e858d0619923afc2a71d911ca62b383ac8287017406d816702851bfe2b8802a85630a1405e836905611b0e3458e308d57067c02882e31ddd027638086ff0f5a1efc36186ab013a042228ece9b0e51027628e809c8e5b0cdc19746f18f0e1cb21c8c28f033e0c64742834b0de21eb439443898722198c1c446cb8e5e1d7a354c7bd0d951a3e05e80611d7a14f434786a89e6703640834f3184f6031c15e4f2f861e0af2796c065036a3c82795c297057537fe0338dfe9e5300fc02b46af8d5e027275ec4651d793c9e27b855e9e4b108c02b4f2381aa11ec0594f2181aa3c7e23e80b29d5f3abc03746bb8f3a1aea78ec36903853c6e02f8ebe9e331b343a54f179c7216ea773cee703913c561cc84369e270a247424f1181aa3c32787c74b0eb71efc3ad4f0d80ce0a54059444b80d2112a74cc09d1d320422227c069089d3c2e14b80b29e13029405882ba9e0f0b8c75f4f05814a0af2359c6b301393c0e05080ad05753c061e085829dff1aa404e4e879d0e087a77ec36705791cae3ce872a9d07027474181c88e0b1e1c38247438f5a1d0a77dc1f304f11d4e39787529df30de415e4eaf9d5e027277bc04504d63bd60f9820e9de71aac04e4e11813a124c70886a89de33b641b842b7818e0ada749c1f11d253bbe06e8106848b0c641224eed8962146c2814ee5815a3b92775c05f04893ba611e86f90f6d1c863e087208d7f1afc3de86b501e93b9e74d86e49dcb028415e4ee381a20af2770c7690e5e1a9a76fc47b1dbb0e6c1f74eb7852e0af2137c063018e09bc75b4edb83ca157a76cc7b30e693b5e14b822a9dab0f442c146f98f521be2769c2970f4d3b4625685408ef31f043bc4ecf8ba215fa733c2af06d51c7e733871e8f671ed43d946b18d620272766c2c505b51a7634e871e9d970b1416c4181818a0602764c47f01653ab60618eac9d8f07c41074e818142029c7404ec582763b1275dc2c51d753b1609784ca9d1b091c04e8e8d0dfd1bf63de86fc9d8707bc2c782229d831eb43784ebf809e027474c810e9d7b030404e4ebb85b2397c18e4eb98f861c7a350c7bf0d413ade02280829d53017c02881ef1d52091c3778eb58f7e1bfa759c0511d513ac60ca8169013a01b4757c6a90f7a1a7a756c0630076020a356c6ad01393aae04e83e30d5a1d363d6874c8deb1bd43c387509d5307bc10f4ea7873213641f44ea581ba3a5a751c03f1c3d3a860348e9f88f202ca74ece9901393a5e74b809c9d371eb43614e998d861eb43564e978d5e38b4083418180c606047404e958f7a1afa749c2a305de08aa368c79d0da13a460ce81069d1f174c10946cd8f7e1b323a4c7bd0e913a363df86aa8d1f1a3c745c6e103893a0e74186e082bf01940af46c58d8a1e743794e898dc61ade3df86b6842f019c10b4e2580d2389234ac6950de93a1e37a809d0d2a1ac210bc29f04bd0846108801b042d058e03281629d0b07bc10e416381ca058a741c7bd0d513a0602180829cff0a8c3d3c1f104551a6634c87a69cfb0e6c1f94e7b803a00a41074e0d8082383273cc06502c51c7627284910b92390234dc69b0e39397e72f871e9cef07ec0fe862c9ceb05040b74e539ca61c7a739c7b10e1b1f043864e71896e39be1e284c88d2f1ecc34b873506d539b6154836a9cd718dc1ef84da9cd312dc26547319c5200aa34ec69d0e61399e34e873106d9399639887178f861c5a731c1c106d939860ea80ff03151c3e387836d0d2e1cd272fc7c30e153976161821b05c9165610d83df05ca186c2ca47778eee1f0c36b4e5b8c7a19e272cc77d0f261c9272bc7c30eed39563bb8e538f861eba3b5c7c30ed53946196832f05a209722bac5750c59393e36d8e4d8f6a1c3a2bac025004e15d2725c20105420972724c29f04b5391e14e825c9c8b0f4422c468d89d61a1c32d44b5896a0ecc00a873f0f7a1a32721c44108b13906325853f095b1ecc3da878e8947128c05284ac9c7f07d40f983309c7b07cc134825a9c770d441964e0f8746383a71cc06909020e8c2274b5596b216fc5aa4e37866e0cc271ac0a1014a14ca719c6851c630cec3324e2f8e9e38b63ce86c49c5702ac0154e2983ea07dc3164e2789020fba712c483089d388e24580b29c4306bc29947818f7a1e0270fc42d00ad387631e865e9c37154470cc47d0955385e06680569c2b10a402b4e13870a0af2708c7bd0ec1383e0348481088d153e2a786649c1301a41ce8e089c0b11ec7024e0d819e109402b4e0b88f610741f84e0988a211e42234e0788f610741f74e05883a12aa701c33f0cc9380619e86649bff0a8412f4dfd83f2096a250c62b0c4606c40d983068933126425080b29bf71a1c18884f90cbd37e6076815c9bef18d43274df5897212ec0154df385920d1418d4df18a3612c42804def89222d4a6f6c3df081d) (q (ReplayFast.packedGroup 6 0x14dc2914dd19ba214dc29e8d2c9ba3374429d8d2aa02706cc193815aa0230344807c1ad01654036068900b835e02ca804c48907e9401e14a8265200b07cc12d5003980a00bc62c50019fee02cc03283309fff034c0628bae9ffb13fc21b4ffb8da21a940364ff9806e03d27fbc067053e02ca7fac5ed1c713fce151822a9fe3036406e8b989fdf03ac73c4e99809e3a627f6c04d1fd715ec1094fe9809a00aa7f3c6830ced3f962b68fe38c8e18b27f0c28103da091a7efc0b1014a08b400d80569fbb06c47edc0e502293eae2408faa9d3b065c74e810c9fb306cc193829f06c90afe1938e4885730afc05182b89faf393439a4fd5869a0b2c1954fd3810206427e8ca610b9624f27e7c0df02b53f361e284d09f97189c2be4fc9896e13227e3c2a11c793eee06484a89f630c4c32f4fab87460fc2721c0c9010d231e25b84ce918b02040a9818e917712dc45ac3d1099d22be1e584d0913f1c8c7268ecc9127094c71b48898aca17aa43cc4410a2121863c6853e909f054c289481d8ad200aa3edc7b90c9d1df634987628ccf224c45d8fab0d0a21e434188b50cce1c9436e8fa50fb6016402e806100b6207446280810efa22bc2208f4b08be2f3c12883c107aa20e60a8802a8efb22ec33387250efa1c8c726805d00c23f1c283861d1071199e33388ba90730f4426780f105b620e2334c5690ace00aa333cfab0d0622d433487b90f221a04463884f0cce22bc44f863309c2146438e853f1112123c44983c71c862312334cfab0d02231c44f86330d0622d4270864e8ccf3eac42786670cd2017402f8fc7103a22ec46285650c5a17b416082531f61213e7dd88af1f561a044638683116a21843d8884f09c2227a430cfab0d0622d402e87791dda227a427cfbb115e3f1c7d58681118e198c6fb884f0c8a3f243168fcb10c20d6c33f832b0bca23127e5c05d00be0c7c30c864e9f93017402f82c105963ec27e3cfab0d0622d434088c70d0a21e402e8061095e141c3bf87790dbe1e347d287db1126207445d808107a2227c230851b09c2123c29f4fc5896e14427e1c4b70a253ece31185109f573ecc3bf8727103a199402e805f066e3eaa7e0c64f1f7f3b641b641cf83ba073c0594fbd81fe132a7dcc3370cc93ece7dc88af1f6622d42938fbb896e1444449844111893ee602e80610a0e12c444f4fb786860db27d9cfb710c23ecc3ed805d00be2074719883910f20b147d2831f1d721b5a7dbc665066e20727dac2530bd93ece332833f10393ec618f88609f5f0cd43324fad84a60caa7d5c86110723ea6162831e9f4f07cc12e4fa580ba016c7d1c1c102e13e86776877b0f66193a7cfc0510ea21d3434a86ad0016087a7a8c019041d104e1cd841307dd070e7a881c29f3b011c0424f9b86320d2a7ccc6a10e952fb6143829317d93e5e02784d90f3e38bc0874f95805e013c05b8f950f3a3a5434f4f9582da01b21a3c28506d20d1a7c9c56b0bd53df605c8f7c9f2302e47c7c0330f593e3601d80849f1706c4072815a9f13142c6fc4f8789ee15627c2c0cd1c2b010470a4f8383460b8c0834f8181be06a40ba815a9eff02ec7bec03300dd3dee0ad815f01da14427bcc03f085e015a37fc5730dfd3dde27e85328b4f169c2d5862c9eeb12dc28b4f738c8a19da7b8c3a7074a18b27b7c29906f23da27b6c58707e50df623d83f086eb0dd41be86649ed714d42554f6981aa0af27b3c4690eb13d961c086649ec739941b54f618bfe19da745ce951d153d7e2b2857c9ebb06ec1b24f21853206ec7904f5b8376388a7acc56b0be13d5e29e84929eab0e541f0475f836e1d7a7a9c1c51ea301b435086e29e9f121c1fb4e23854e388a7a6c48707e93d2e2b285f09e930e6c7a3c48707dd387e0678e1e9e8b05ac07a4f4388f60fba7a0c2d90e1a1ccc1b54f3f8a7a071279ec1090d8a088a79dce2d00293ce623d84a49e6f09cc3324f3580520f62799c4d9021d3c563ac8e8a8f6b1ed40e24f13837614ca757ceaf06c93bfe18b83649d87161c1fb4eb19c520852757c2a70ced3aa62c68ea7872a0f8a743c0b106c938763b084928f6b1ed437247c3805e1ef23e0c57b04211efe0648457010d1ef603686a30f6b1ae407a43a187420e7c316430b8d023872181c3030c4a0c2a37ac6f507c502760d2809c8f5b016c75747ab80a23a1a25ac0b71d6112ce25984b4872301441c8424580be09123d4c0611e291e860298ec28f3f11bc753479d832e3cca3ccc2891d511e5e024820e843b014410e406f80b601ba039c05b00e5091e02f8246828b01740a2414780ba051a1f2c05307c90f8e02983e2886b018421a43e180a60f821f4c05307d10f9e02983e684470144111421f80a2087a110c0510441043e027810e8213013c084410b809e042a086c04f0219041e027810680db016c036407180b601c221bc061086d1e4e3da87988eab1ed43aa471b8f6a1c6a36cc7c10db11a463d686908ee31eb43b846b98f5a1ae23acc7bd1dfd1cf63de87588e771cf439d47278e7a1c9a38ac73d0e291bee39e86fa8dbf1cf436f47918f261e423bec7930ef91db63c9876c8dbb1e4c36e47578f521d5a30fc7c30c3d1e263e187968e5f1cbc3d047878e5e1e223bac72f0ee91da639787688e8f1cbc3a347858f0e1e7a3b9c79d0f091d063ce87728dcf1e7437346938f7e) (ReplayFast.packedGroup 6 0x3e222f2c5e51c95396e3408e5a9bfb0a746fe510d8896112425b839d099d442e0a98514a213017402f8fa8a20f122c15080b2a20b121c20951038c4a0caa880c0f105bd43fe27485568cbb174432e865b0b6616c415182ef090e104c3d38580a1fb0b2c18250fb86a219e287cc355207143de14b8230a1eb009400c8212a1e707c411750f1888e3d2a877c5650afd43b631583089d8f00fc76343e5872a0f92875c4850542179c3034f6583de3d92874c6830cf517062e085c91721439e32385630b6143962df85cb12c9438e06682bca1c3437c59b85cb12c5437e2e685c91311437659b90db8b7e2cca285c0ed0a15388e0618e22a1b300ec2168c76843b07ac147821c9f1b030c7c650d7836a3f3a86ac56f0055434e1cb84369fb7167c8264e4783f2391a178c1b305e23f6a868c03908120ed27b9cf7306c9433e2b8843f0bd543362da85b106020452865c25304e943260eb833d0d0a0e32863c29704591df61d9877d0925414e2c79052a18b1a7c39e8434a14f00bc853505d83d64172861c6970ca143062a48f76a17f14340ae4e3d864238f285eceeb0e0a408285dc16d038702dc0e150b99c5e0fa25f1c05b00c22f8a84bc4d9212e42c285bc7910a8d42d6341855ea1670dc42a387910e7142c60d290af89b20422856ce691c1106160c286648fb7036407a476d89da157a26dc63309b61db43ed50ab82da02dc0364f45805e3d12854c6b90d9d429e0b68f52a14b188c26547bd805e02dc3de50a38afa428631384cea13f1554332509d8ac615f284dc51f0f0e1b22291c74f0ee6148a84cc33902b9425e36487870a454256319864ea127193473982daa1233da425586c305753ace1448eb286e70dcc332508f87023da282ec23520b942360cb81c89087210c7665071a0e21322845c7b10e1a40da844c74f0e9a38b435680090211421e2b1857ea10b17842ef85630b0512d602e84b48b731c3416f45b58b7218842da5083801a0fa23dec16d0f79420622085eaa0ff0b8c1478e9ca0fb02042305017833a405a83dc7b10e1a0b623e4c7c90ca141e631e865aa0ef0c4c18550758c820c44340865e9e830b0c7a05073855e0dc2838c4b70a6541be1ca83b2a0db0c4c835c4f306153f4e19f8fd2a0d30b6c833ce4d0f1d41961a89063866a0e3a830c5630b6d417e735853f0ed61e2a1a3c199068d417614187aaa0b7189c3158202a0b3098c12e82cb20af0cdc1965055872a0ff41f050538522087a828c01d004600a46fa84cca09f1d0c3ae504d89120fc22f9c56b0be5412e2fd856b0b61412622a9047873a111a81cc6450cf1142e2858e78a06b0ce4332503389fe051a818c19d01ba043a7eac3ab0c593f1e2868e0e9ecb0a241114f5981d2045263bc0c300ad30c61eb80490b0530be24285e307561122614c3351fa93096116802101651dde3bb8170983b190c33b4c1b89a212e41ec4bd18c8a0d548184bcd835a3fda42cc5651e963f1c2f548238882117a407c563101d20662b2824d0bd90f3e19f808104f10ef61de83cf005520562768e68900f01a40338f5885bb03c416e43838a32150a0efc8070706077c411480f8ba615f2401c06900ca14520efc63d0d12077c279865e8fd7126c2af47e58a6619f23e7cc31185205a45d2438383be02a4031802100ca40ec40a822b0fca0e0c40182c90c6a40cc032814118ee33841718c2e8f931ec43868ecc870730743e441dfa066077c3e788030152008411590390f92203c1b98383025e1faa407c80f10b22062407c0ab013e01a40318535101e117c22e83c509552ee616d88438e2a1eec3274387870e3d92414c063002e019c010821304f51f3e3e783871c611fae5e88bcd06322ee23e7c33b00c6019c13c438589d213220efc807105240cc18990351086077c3e7833b0c6a02a403180670042019411587eb0b9640f43db86f9184a081413c82a906f20e1411e8bcd17720b8c60d816702d62eea612c33b184920a618990351086201c19d882910ba21663458664905303c442c87b10e1a20a481bc2c305b5077e0ef903710ba081482380f110520b0c16e87150f762162823c33b208b018c032818ea087018c03280ff031d077e19e806300ca077a42ccdf709c22162820c5cb0ff52ee6031806517722f32617cc2f063940fe3428664985f1c8c3d9903c984f01a403285270a292f460338c2717a205a40b58c2e97a3309c03180671742059c5e8503d8b9619320efc1df031930760eb80ff0311306e60d8b9702d2307281dc06900ca3dd281cc33d00c601940eb818ca06f0cf4031806700ca09dc1c2818ca06b38cc4114c2580c6019c13d4bb9984a0b8c60d8c7502da2ee2819c0a7003e0452818c6850cf5332628c85028b3316643164c2580c601946648c2502da2f1a613c06300ce01945e48ccb02da309a815c279186702a404f82bc97af005c0108212912f01a403388971e9622425e6c06300ca2f5c5e642e78c6a0b9a5ebd02b186605ac5eb4bcd979a3342615c71518550b9e173864f0d371a6c3dd502f89561172816c0a9013e0aea615c7bb0c992f36615816d179940ae0b38169174d40a614e81f90459409e14b901ea04b011c043502383fe0804316502180be0a04358501f83e208b280ece43067e021280dc46d07320fa47878436a03311c41cc858f07d1405e06e8e98a02b))) (q (q (ReplayFast.packedGroup 6 0x189c2c1470f8e1e0b6292cc305024e0c3292bc2a3045905260a4818b035603ba92ac4d9202d38ae25f81511c56494e8f885169c571444289844902a238aa0a6c14d0a25494692180fb0672493e0a780ef0242062a926c647249718b4924c2cd24911efe02387bea4930b3c015524788fa1292922c2a50459490e6fa802b01f6132a920c191031e073473c523f8102117291ec62b0609366e0ec85589a3f366c6bf83691a3d48ee07080e30c59451e27d865a83ab07548a35239831a04b40c75237858a0b0c5345235897e144a7c3c3451e8114a62948f86a4670cfc74252318dfa1b82916c2531c660cfc91680a300ea438c13c522f8ce218b2916c56504a617b42f8848500d20cfc30080b306be052c197522b8c461322914c4b9077e13223f5c68709ea1faa7d8c68709f23ec2913c33906be052c1964f2789363c9a8e3c35d238e0caa24bc49f092e02ca8e0d1c113e5489621e802aa1ab15b486a5223877e133a910c3af09a13e862708fa0a43f3b84249521d8e7a1a7a85ec2812179486e23e8532a4331a0488992110a65485e03e8190a42b03fc27984caa4270c4432f52118d02396c2459112a41f0f148dd520d890614ca905c4851faa113a8a5c49522953dd60a98f74a3a70ce48e9520989f6481e2eb8f889f4318cc7d0465d8ac61972902c5f50a32461a3f2c0b105421f92901c5cb1281480624585328fcb1a143f251ff8c8619e2430c2af136d14064308500a3fb1adc3a551fb868645528fcc2af124d47de023818ea3eb0ef42be51f385de0caa728c3511ca147c62418448a3df0a9411551ed8ac616028f5c5190cf53f8e2b18fe2a23701f488d51e9803a01f41ea9162a05f018c034809f015640ba8f3d1d1065547962798f88a04b12445124e619cc240940c751e389c2289a8f0ceed0a3621828efc0fb099d4636241918ca3bb28d428d8a32a3b717242e58932a3b30cb4197806723a1475e0328067065d47562458e20a3a71a0433251c1a3820f444eb51d185a20b4c01551cf83aa030c0c851cd8ad2080a8e0d1c923813946197832d00ce189472851c1a34647044eb5163a2c6117a8e5c479089d470625c91bb2382113c722845f019212aa8e0c0ff09a2189c2be91c11da9472625b91a29ca31a141a88e51065e471e1508678951318cc31a8a88a38b0cac2f2862ca3871a141a8867aa38302947bc51bf873a11228dec51b10c237c2752c04f1d4946ee07f84f109a146e626e84d0a29f12bc30e914ea1fb0d3487e45b78b6e16cc8dbc48907dd453e8a784cea36b38a410751a789e6469a8d9c2cb06b60cb28d8c2cb06b60caa8d7c6310c6a2a8a8d6c4910b9237b2226c39d0899463624291878d02461a88ac335222a1a148c651ab8086020a8d4c0f109ba16e62dc8650a34f03fc268416f899e03c40b751a589c2139459051a381fe133a8d0c45509a1467e323856f0c59467602180c7010544b631386232259466e2728b1ca25b089c2dd4dc5838244b2206c40d081610146e251998c520caa8cbc4f10995465625b9193809a012426750fd861e43f234bc6970c9946461658332a3130aa48c4516ba2d6192a8c7c1c116ed46361a891029daf006c76b415782ae0d7c28986230cf51e263c487ae9f6f06fc7db518b84360f7c6aa481d8b0a15fc1ea881c9cdb0d0c736507ba0f637da8c4c1bf06e1461e31e8676a30b07942ad518385860b627eac3a91fa9460624280b2a2ff0cd4165834d065945f6154827486df1b7c39d81c1066e38dc195813f06863e8c1b7806b055209e28bdc20505b145e623c8448a2ef0d6c322867aa2eb0b2c7f25103a20619ea8b9ce3722e30cac0d9815ca0f70b0c83d516f88a211e426484b9096e113a8b6c70d22c945ae3d887791be145a623c84aaa2cf029422751659d9a0b6c1618a6a8b8b173c2e289849ce739cc3285163889e11e423051618a361c728afc027089d45767c0855aa2b707048acc4910a8d2db627284e316d9455e1a29122a2ab1a048895085a10a16128a9c025004e098c058844ea27b02b4057913c90c31de44305151827e3ea28a7c0f105b545361a182e4a297127405951498d0e1992778cef10c9d451e0e680b2a28b0eac22751438d0a19da8a0c6430ac616ea89fc6430b7544f61318029089d44ee1e3880ea2730c1c89bc1b101ca057289ad07b0ca144561a89114a26717442b19132a13b174484e51338c7e16c2898c1d106260e322dcc5b90f6144be81b8fd79fae0dc2896c3711db33b64326478b9cae1e2a895c01d042544a60d4838ea22b1a1488a44ad8a8e12b43284e5f9f52397c76551278a8e184c1b845d58b7616cc2ea83eea24b0f1c2c143c987921182845d08b1bed448e7df8df6a2430f5488fc20d0b0544760d480b2a2370f542304e9d809e3a7288cc295057905be0e0816ea22f07e414e8262a22b19f433d864321d5444e31e867a9ea702dc7a950a7816e429a80ac46920293e5e0d28f969f370a2c7cd4e2380c6388a7a2c0db1e894446018806ea0670684819510f817601b2808c2992021231619c88c4848b0a2c12247a988da1ea23d0c28d0f411e7e029879ea1a7119486950f9836a42fa855c02f21553cae0668f2aa03b032480e479d809e1e72792c0cd1e4938ee19a8e3aa0f31a1487c450b836a142a71ec29f1c793e26340907898ef00ec63b4e4b836a) (ReplayFast.packedGroup 6 0x1442994c62d0b7639dc994532d849e38da995c5f90b613cd600d8f34a6530a8c17b822aa64f0f442be53258bf241e232ec6811cb619748c35323840a3b52990c3d109914036245900ca63f17e48c3510b8882442a98ec48b09063e4a98dc6430bf216ca888c21b22214c66233846b1b294c5e014802100360ce48f35315a30e3c8472d4e418c66146c72047b581b2065c3da504f872e10d482783b4a51b00ec946530f8c6a40f2667c253065e0cac31480eb21f217c25e5d30f199e2f2a989c6ef0d4202e2988c0df01c6144a987c16d17952f1e0b68167178d48f6311923c9fe707c417e8ff2a61b066405f86b2a617181c245867aa6130a8413153078c72086c865530588f60fd26a6d3051a9a360411a8d66a60b4c1411d82371aa14c166a482391a894c0e34292970cf54c062ab80d30ab531ce2c6858f18e54bfe7a192fd803a015a37ac4750de92f565d48b9f175611d40f586f5872a0ff437a4bcb97aa059c5e54ccf82d6333a97dc98525f626224c2c5cb0b7e261297dc5c317214be6118822d05ea39da97bc0dd02114bd606e8144a5e7408c12d4f7b83660c9c7bd52f183f2168411652ef8a3e035c976c4fd02b94bae8118e48a5d319242f04e83850a3a0a63cc19918f14b9e171810c9dbf135c273441188223b7a972c0a1015e129a7acc1b91eb146fe23c91bea5c3006497052e385920c7210ac1b502b50136026802b078608525e4c05f00ba2f22970c02707b13b9e0cb8ee7020d4b7e706855ea5bb1d1c35352db807e15f41094f3f817e3cfa767c5631d9d4b660fc829d04553ade0668eb69eaf12041d183f68f57003400987aa9e7710047ab42e988ee17da172c2e905ca013c79d52d78882145a96ac5270a254b4e15282308a83146c2a04215809a08521d5c6270a26145c1d591f085cb0b9417481a302114b462418446a59f147c0a286cd0f054b366fa84c886a707441a98388a59711142884fa385923e8c1a286d71d720c727ddc4531f754b2634384f50cb5396672c8502a3f714648fd836c9d3f06a403280d31d3d4b1e0d4815a802b0e5c01c8014a58b069426a9260a58711cc82a52c188ce135c82a4f1f819e06ec78f52bf8196157a95ec46d07320f8295dc4111e914ae606d81950289097e12f825b040217aa95bc0e521f13cce0d28f32a56b0e541fe83b2a56710ac0678549248d4ac6064847908a6021400e8446a55f15942f645978436165a8f5c34323d54ab63198842a55703c446352a98ad63ed2953c7bb0e760dc4952c7b90f224a8e3098546865b0ce4196529f88ea07ac37a529b8d0a38028d7c1411dd9465e3428faea2f703fc8cb5131858a0c72889ce530639444616482e49faf13c47eb50cb85920d141724fad866e3eb2844d0a10b0541fe7da825323313f5e1e58fc89f370f2c4074e978542408c82c4e758b5e4912344c689226139ae0cf8f9a9c47020422f4dfb8376388a551c337219502e605c9110892f1a0424b4a6d8c8237ea4a4c05120fd21460278e96813b013c04e47eb809e422232ec63f0cb91bd62c786f520a51e960cb92608f47017480b476b807e1cc22c8cfd71d990ace15a82b30165125e31e8677054e444a095ca8314da1dac5528e5b0bea39d4247929b14ea13b4341863d0cb616f44a482af0c2e1e943c987a30e1a2a3c8898a070a5a04ac42887eb092e29f43028aa30bb618dc1ef85910ac2186c8bd8ed48ed729b45478e750d062144319929f0a32149c2968a9509622a0c24d849714fa46bc32787af0ed639ac55192a18c86181433c529f89da04ac7e0c6830ab529b6276812b0d06156c94d8a75068629b455284ed1cea2a0c24d8a7d0b9226ac7e0854e94db252427686830c7a196c2de8e75091e0abc1b589ab0e661cdc3bc86990c2e17d433b854f151e14642938337067e2a5453688ed253b12c40a08502a5373a1419d89aaa35f138c5474fc182561a0c19f83370ab623b453685190a4e2a3c54a8633096205043268e550a0539d6095877b8d061db2095c68310a24a6c095867721d206b4153877b1c9f034c764477b8ef62a94095868309d6155a3bdd29b025643a40d686830cee0a9c0f28a75068606fc42881e3016611fc301855709ba3f02095ce4f02562a9454786330a4e2a542588519037e1a0c3bd81d911d91dee3bd8503028229b47dc89aa8ef71dec3bf87b30e76193430883709c9f079453a465f9cea393c766412b8d06153494d865f153e2a0c1e8812b09a13f068d78fc0a53718f45528643154618bc31186830b7e19343d8870d13563ee45368a071d9a03c494cc4ed09953efe7df864ca01b0a6c806529786b20d5c059518589da461294ac1c10a814a4e2f68dfd0b754a46031806908bd4a3e311862501dd4a360618086a517159c1e1857ca513498c28b52878c52188418341c3805e06640e145ad8b5a18b2928d1d124a14a1625b84bb1cf149466fa925100554a0e2b4820b0afd4a060d48e78a4ff054407b818ea4fb0b3c73c527b835a062293cc02b029e476293bc0ff03b213b42ad81890a16132a93ac3d108c149ce1e184b9099d49c60328067066149be3318190a4c701a4931523582a248d2936c29504bd49ae07885b8a4d30a5414d85eca4cf01342be510f8066443a932c1b31cf13d460128f50a4c70e74015526181b2042292fc3a9088d497627684d0a4b7)) (q (ReplayFast.packedGroup 6 0x84c2b192db1c1a4e52797c0a1015a407c1168231173a006c01482e100ae50045da823b174a3cbc5d15401a7622e6c2178e15279610b45d88ba917562ebc9c58e2f25814ffe15d8ba2a7f74e6c9fd53fd9c5e04329fdc0ad045a16845da8e75175608ac170858703262ec42028113172e135c08686c90ea60f941f38ba908ce38345d7452389a6148c96153f989b20f9a9fbc193052611d49f984d9176606d45cc8ff127eb017442853f38fd63a7402f93f1801a2e841f485872051099613282baa7df0b8411553ed815602cc14c93daa66717b499953eb836e04529f4d3e725b13cbe06682971e5d4f9e06682971e5e2e929f2c1f11fd50bee17d93e39bea18b29f0c397086942e615284890c0d3c7e15180cf27622e6c0cb93c91c1a015c78f8ba900362ecc1ca822d09b2161c85c810ca7bf4f6c5db4e0b883a4bf470553dd8c122eba9edc60b17453bbe1718eef0dee1d4c26b83e480470a9c7ed8489004602ca810c587053a2e8414b8ba3054a2edc027827f20424f663c285f6a7af0a5c5d182a5276d3cf60d1804f05c6002c3568ebf1d82003c111400b8012002c79e53d584fe0a5c14c8b9f174e07bc171903184461b1481853d3832e06645cb82fd174d4f462d093cf976a4f3605280a10146027c06793c727662eba9cbc67517654b9e3048bb49edf033c5d780cd1746108c9c34e119c1a2ea406780571e5238445ce8bab046a16745d28ba30e9e3dbc71692e7174d384601f8b9d046a2e8c5d280cd026a2e6c11b8bb5003a38447038bae9c234e5c2328061017e108c70a8057175200747ed8bb727962e7c0288291174a04ec0918bb1172e14f420381971c214f2e21185a51fbe0fc29e4c01700d2027c0558bad176a015c2168baf08463bf45d553c7819a02ca9e2c199050a1d629e1c05f05161ab2788c28305122e8c7888ba0a77b3dc47034fe98746381a1d0c3a11fd14e1e30a8bb49dfb4ebc77e93bd17453bf605f839908ca03349c38bb31dfa06640cb8195174e2e5c5cc812500ca2ec47ad8f3b176e1d943a683e30b1e3f7417e8b9e9dfb03349ce80bf00a61194030853d1e761d843b387590dce09fc77e81c8a70f02fc232853b09261d943a69386a77b4ef40cb93bfa7222e5a9ded2f100a6018423280bf0eb21d849cd80bf08ca3cec5d852f184fe0a04141828717422e7c9788bb6a75f10049ce5387a57a13642698b97024a2ec2709c60d174516060fc81f104ee2ebc2338053176a384c5cd80bf0b020cec0c8938706f22e929c3c1f91742017c0fd81e9004a2e9c19593af0516056c779938717311bb62358bb68b0307e40f88eb704ed082601081f1173a4efc0fc801b00ae108c5da81fd082e16049e08f0b175200e420e8029277a2e840f482090dda1bf49e181ad03522e9c1228b98a7872ebc5d88b9b0a7a260c2968558a7832e745d1827727814efe0fe81f9040a02940668ba304ee4efc2118417176a16049e0c23b12554efe01483eea77b10849ddc3ef014a015a9dcd0551c1a2ea29dbc60d176d4ed63068baea76718545d14e13974a4ecc14d80cb1c254ece3048bb6a76304d45d253af8332068c5cd811f172d0bce1798ba49daf3b5c02b53ad89064cca9d5c113060d4ea61778ba4a74f0e641cb8bab17524e9620b8f18a7473a8c9d0c60b17694e7e11c8235176a2e743068ea3175d4e765d8939b82762e928dfc451237d4e662868e38a72f389c5d653958c2a2eba9c9c33903214e460918ba4a71f02ac304860b175e2e8c14c8f228b3b163c1ca847507d116662ce8598a71b0cfc03a8190979703fc7e747cf97961f3a71bc3371c6d4e2e0cb84d702194e2606c8850a70f3ad412253858ec64e0e3ad8434a70312241fb537f9d321fac9bec01107c14dee27c865a9c6f38dc0d9832a83a7074c2ac504183a6156a7e5c0eb02b53c6602080569ca710246eb40ab9e3241042de8e53117e13c40554e539e32394c2e587ee9ca7172478c4df79bee394c6f947fd8ffa4d5c3fd48bf87963f2c1c2480f900e22fa055c3cb0156027c01193790952203c1fb8430a6f30f449485377866a49c22f9c06900ce17ca9bac6250c5216c278ccf1926e723349ab88c2a05f40bc1e39290a6e30b2c938536f80ce01941658e36a323019c032835b23214db60b481c4a6d71d341f1536980ce01949b3472d80ce01943965367866a0cba78cc5bd23c91e7e3cf8f1920654cae321856b26554d9615e8276a6c713bc7e653618052009c16a5225896e133c08080ff21ae03e491250a187a2428476a535f804e12f410ac517042a14429aec0ff1fa54d6e19b935b049e479a9adc02b02b247629acc565004e094c1698fb51e9638dc2428159088d4d5e03380691e95447e1eb911ea6ab094c19b8aa3018f09ec0638084a2df15a41058ed4858f0f44040907d1c4645bc163916301fe49ca91cc3290c590b1e040833702a648e2079c2c701e60b6a9a9c2671d594d4628c8878a69f10ec2f5534d890a14429a5c50d1c41042e06c810aa69318d46159182a68f1d243b753458e7e0eda9a1c283043d4d063a4873ea67f115c7ce533d834649827dfc6351f7d4ad601b92b4a677191c18653398ad617b299bc56b0bf217b28bec3451be60dac121917ca66b0bdc3165333875214242275331a47600aa739c0f11d9a1374739532f86a20e2a86bc51721ae) (ReplayFast.packedGroup 6 0x3adc76b830f174925de14d8ec892cb08d411c8b9d1d462ed2440c50b26511dd6146824687034e74067847d043a2eac9d88b9b001e0e045da80ab080a02cc3ba8ba3017a220433a82a505422e9c5cf8ba103320da40e9858d1d661bcc3738f6b039122065d18bb50c162eda3bac47d019e003c5da80ab01662eac785829b173e31cc2da81d312c90e06067847d043a2eac9d88b9b001e3a8c5ce838117463e149e48ba901663c2c790839507fa0a6c5cf8ba7176e066494f9391172e135c70843819c1a3a8c067847d043a2eac0078ba9072a0ff41c08bad00d202cc5d292f127622e6c05e82a9173a048c5cb819709ae116c23a8bb7054a0a845cf8277046a248a22dc7eb07c10e0610e8bab17520ff497893b1173602f4030846d174a048c5cb819709ae4dfa10ecf47003a08745da8e1f05df00747928ba325e24ec45cd80bd07462eb4030839b17520e94013800f175e116c232939b176214f4203849311021d8c3b0875b0eb24f148698197032a2e9c27e8b9717323d3408a917524c908767a383a3175a0e6c5d48393043a2ebc232939b175e102435593b117362ec429e84930eca1d0c8688b9d1c2e4eca10ecf47019e4bf20fdc00f04fe0a1c9e38ba283a708dc11c8b9d1c2e2e8a049c6951ec9003e00783f9043a2ebc0508ba502762ec478c84071751003e10e8baf001e11945d681fb1756024c5d881ab8842389a049c1d3173e08745d7800f08d22ecc0dd8ba703722e5c17181af173606d47f886ab0a7a1dd4773400f843a2ebc0c981ab1736003c5d381b7036606ec5cb8ff1176614ec9cd8bb109aa0bbc084400f843a2ebc3558381012606ac5cd81d3173e01440c9828f0d5e1b9c0078b9703722ecc29d81c90eeb0284056836706d20af45d1400f83a62e7c028821d175e1aac0498193051e1ab476082e30446003c4284093843a2ebc35581fb1756074c5cf80af00c201740498bad17320e8c0d881b3036a2e5c5d38bb31e7a13541f7868988422ec20d5c21d175e1aac0e98b9f032606ac0d481ad0d122e5a355c0bf04110e062c381fb175608745d793b117360e0420b842117522ec429e81fb17563d5c10e8baf175a0e5c9c28492870307ec5d580af07e907ee0fd8b9707020494355477387f63d52355c21d175e07ec5cb81ab173606e45d9853b1762156420084d316350e0610e8baf08ce07ec5cb81b1173201740c981d3173e01440d58b9b017e06dc5d3828f0d5e1dcc356874d03722ecc1c08bb109a64052344cba717323fc414782e327e90e061fc842f084e2ed47548ba883f74e7410484d7043a2ebc200853d03f60bbe364877509cd08760e98b9f01424ec45cd821d176a0bbc11b8ba5173a04ec7948123176210743448b9717561d3c71681fa85df4ec45cd939b17621aac3649391172e07ec5d5841d070107ee0e98b9f271607ec17746ab8ea60e04344c21d176a074c5cf83f9085610742128bb117562ea42c683e509a6135c3558bb28703028402b801d00323ca410e8bb51c1a2ea405780a709564b9440e89630816437c27c8bb0843b4ec45cd81d3173e0e045d18283017a08721c0c42d015e02840569090843b10b40e98b9f0d122ecc1c0897700ba00245cc81b103662e5c5d38f1f05c60872344c6890d5706e45cb4689836a2e640dd8ba703a62e7c17186ab043b1b1410e438188e60e045d5421d974e074c5cf8ea3173a07ac21680ad043a088c11a8587174a2e8c8478f690d12177a4bbc1d3173e01440c986af1c5a4e445cb8977176606ec0da8ba70d562e624bbd3b11736074c5cf8f1f1fe206cc5d3897712913c7e0c9810912ef13549ce438188ee11bc5db8bad07463f6a17ad02304c50bce2b585e70b650bbe1718ba685db02f4104d3b1173507ee0c981b7036606ec5cb8ff1215e2eca0e9c1d305e607ea0fed3a9174d074e9cd81fb276207f4057813d05da0bd40e982091ee24fec9e58bb7176a4f9c9ed41d3a76204f45d88b9703f60b845cd81fd1756135c9c586c90ea60bbc5d984730a724ee40e9897685df2eac0fd82f505da0bbc0fe80ad036a0e040fc902920b24fec2c3856b176e3c7c2d84381836a2e645d391ed174107ee0fe80af015a08ac96c81fb04122e845d58f2f172e2e9409d8bb109ae0e040dd81b5174e2e648f6c3330632253a1c0c1fd25b202b411581fb0142006c057820917563cbc5cb82310f4e015c5d2813b1762135c9d88b9b176614e44bb85591c1a10b41c08bb523da4f02797cba1036e06c40dc8125174e2e641998bb317620c64269894e83fb4efc79781fc9e571b243a983e683fb02b41158029003608c4050805703fa4f2c2d7841d176a4f745db41fd815a08ac00d80a100ae0fe49d88b9b25b22e8402f81f1173a08c42c38193175607f42d08bb504762e945d1813b1762135c1c08baf017e119c1f3937f0e9e0a2c7168ba7021206cc7f84381815a08ac96c81f11ed23cac1c0827a83fb2eac056822b0036028402b92d91742017c0fe823103262edc23a828d27ee190c2d853f787f24ec45cd842f085a2ec45d784d7017e4dfa797cf2f0b0e50042d085a5176e2eac78fc475014238545d482e127622e6c0569403175e10b478f8ba727ee02f45d28ba3061e3da2a01c475072a02fc1fd93f707c62e9c3a781b3037638b47f88f33176550061138bb527ce2e8c11d8b9d007e)))) (q (q (q (ReplayFast.packedGroup 6 0x3be0fe85f7176e03bc5cf9391172e067402e83ed175603a406b801f001e0a6c17e8245016603545d7846724aa21443448bb2848b17dc5db9391172e067402e83ed1756013c0748463090a122c23f86b3175a2ecc5d78753048907f62fb8bb727222e5c0ce805d07da2eac02780e917460bb420d86b30ea607f4242848b08fe2eb45d98baf048b0e6426c93af07c107f65d182ed27222e5c0ce80e900ba013c20d8ef31d6a03bc5cf81fd174a0b8c5d382e1048a14945d080ef173e07bc2fb8bb701d2003c3358eeb062e0dcc1b2452587da2eac9c88b970bee2edc5d181fd01de2e7c1718ba70cea2ecc26c82ed033a03a402e804f08361acc3c380270a4a13f427f8bad0bce113a20dd391172e03bc5cf81fd05c62e9c2fb8bb707da2eac239939683fb2e8c12282ed08360fb45d5801f001e07f2122c2ed0bee2edc0778b9f27222e5c0ce83ed1756035c01380b1054e0a845d38ba105c60c64122841b028e11b427e8bad0c02113a2fbc0ef173e4e445cb819d00ba0fb45d584750bee3b5c5d145f78bee02c41f68bab01de2e7c2c79391172e067406b800f052a0a645d08ba703de4f5418c82e31df2135c3d086af17662ec437786ab0d9a2ebc86081468bef0fb45d580ef173e163c9c88b9701ae007c0078e970bee02d435582ed129202cc5d78ba305c611f423c8ba7174a2ecc5d683791dfe1e7a2fbd391172e03bc5cf83ed175611d40ce80e900ba013c35887850b1e17da74bc3ed175611d40778b9f0b1e4e445cb819d00ba03a406b82e110a225261f68bab27222e5c06b801f001e02d435580b3175e11f423c8bb31f2e2eb2077c02501de252417690c7174525260778949004a1b4c20d4e6b88fa1524299494987da2eac00f800f08c611d42338bb7175e0a941fbc0cf016503be01280ef05464ea411540ef81de2ed41fb86ab05da2ebc37ac6f517450fde2c380ef176a16845db83f70d5f0fb45d5847508374e445cb805d033a035c074885087ef0fb45d58bb708ea4e445cb819d00ba013c0748f6b17460bb474b40ef974e04fc1f68bab2722007c00785bd01de0a941fb81fd88c6119c0fe80b287ef4e441f6813f0b7a03bc15282fd0b0e2e5c0ce805d1756013c07480d7003e003c35886b30d5e1bc43a98e2d1e223ccc5d9848b016607f420183e307322eb4735834b17420c5c2f3911681df4a3c9ba85b10c4e03ba1f6c41b05c24e445cb802507da2e9c1718b9f129208ac20e93d7175d0fb64a483f7003e003c1f684231ede2ed405982a705324f7a4a4c02700324eea376c0a507dd1a261718675174d169e9c88b97003e003c34443f7804e169c1fb46899e4203545d38f0b05c62e7a2d3d391172e03a406b8463090e120423d8bb3175a2ebc0d280610d563a649c88b97090e2ecc01384d50d120fca20dc41b090e2ecc9c88b9708c6069423d8baf0d56035c0748481175a0184428441b804e0fbc20d86c90ed20fe49d8841d082e10845cd8baf176214f44a48ea917463b0c34786ec88374e445cb8027001e3e0c5d38ff10132065c0ce8b9b173203ac07683f7202a169c5d78fff176e106c9f68bb4a02b3b0c5d1802707ee169c9db4ff1a7222e5c06b81069f074e445cb80d70346041a761d391172e013c07480d7004e3fc414d829705320a545db8b9f174e2e840d1805f1d861ab43558baf07de106c5da858b1eca1a543638f828d8b1b147b24ff1803e003c9e34f6b852e3c4601293ee9d873b047618f648e0b3afc369c2e1045d0916369870504893b5e176858f20ba2e7430693a3175d3a5e9ec86b0848b07bc12246d58bc60c06337862c85fb007c00780b50d5602cc23f8bae83fb033c5d740e983fa2edc07485f90daa09fc012822c83fb1b5413f802504560a4c5d393a90da903a636a827f004a08ac36a80e9176e0a4c0fe40e98daa09fc06b80251e2211fc244848b090a2ebc5d58bb3175a3dac11982e1275e03a45cb84d91e6638bc95e40e9804a1b5413f8f6b04660394074830105fa2e9c74b8ed69ed7180c788c6d504fe007c012800f01664f4411645ad8b5216b236ac27f003e003c5cf828317464f1c5cf8291176e12145d6848b17663c445d7828917420a3c5d3809b012e09fc06b80250bfe098c18b8327173213fc81986d50f0e148429d82089e230a445db800f08fe3c42797c41b1e853c7e166912d233d3be614884d90b1e40c276bc28b1741148e23582930d5910be29d819b1756119c3048bb5085e148c5d84ec997522eac1ca846700a601a41fc86ab001e120c7648bb727622e6c06693c71e163c3414c8b9f17422e9c2c7819926d64f0a764c00f09063ade14d93c69d531d4c5d483f90a7a1aac7548bab00a6119c1ca90550c1a0f8c2698bb70b0e2ecc875867517422e9c02f819906d23a0a754c6150c1a2ed45db8e118b3e3d5a4a4c6ab175a1194249468f8912003c14d93c7002e02ac7928bb48047018423486ab09124ec45cd800f09aa25245d382a70d1e2e8c06693c7004602ac5da468f89aa0144030819b08d214f4355800f05061a3c35990171d3205943c392ef173131ce0668ef88deb4ec45cd842d01aa003c9e48977176e015c00e8f8517523a8c5ce8c73173e07ac37a8f4317551bd69d88b9b07022ecc0cd86f527222e5c26c8e108deb1bd48298bb10dee04943a98b9709b21672639c0d5085a) (ReplayFast.packedGroup 6 0x11d45d483ff072a0f8c3a58eb5174207b43ba40e981d211ec5d781d380464b9a074c023176a02ac00580e903a62e8c11c823b173e2e7401f81f100560e6c1d392da83a703a40118bb5015607ec9d88b9b001e033478693c71e162e8414c8b9f00be07bc9c88ba700a2074c5cb8199083a0b8c5d782230d563b0429140e980462ed4055800f01d22e7c1198ba3019a3c2a119c023274103a60118bb527b603a45d98023176a02ac0fd800f019a3c345d08eb30dee1cbc17440e980462ed49d88b9b001e03a40cc938f174d03a60118bb527b6008c5da80ab03f6003c0668f0d278e2e8414c8ba701d20b8c9df420982462e5a074ceb30de61cac377875b019a002c007839106962e6418b8e7909fa14345d68471274e10da011c0e9175e4e445cb8233176e08245d584230b3e3f6c7d5802905de2eb473a8bb3173e008c9ce420984122e8c9789391172e03a45d793b117361aac9ce810f88ce065c20084d7021e00349bf423384122e8c07493b4821f1004087421d884616947ef83f484134ec45cd93c9043a2edc1048ba4843b03a45d793b11736003c34781fd17563bf45d64209a7622e6c9e482091f0a2ea40748baf27622e6c2118bab085e3bf45d98ec9175908267c28ba927222e5c09d8bb10412135c26a8bab043a2eca104c0e9175e2ec420393b1173614f423586ab27222e5c0cb8b1b0ab208745d58efd072a116c5d6848303f503a637a80e9085a033c97f40e9a5e20bb42de80e9176e10b49c88b9727622e6c1c08bb308ee065c5d58e1f09b2006c02087eb175216741ca8b9f07d2161c36993f283fb121475b410f832e135c22d40ef88ce0fec75340ed8aca160a074c0cf176a2e940748ba301da387c09d842d1c2a00745d8812317523f6c5cb8bab07fa135c4af40ed88fe003c0768965173d03b615285a1184903a614d80d51ed238cc15d40d786d20722049c0d512ed002e01383ed175603bc5cc80eb01da002c231847508e611b45db8bb3175a143436a844e80170824049810f176e09140058bb304c60a749c88b9701d2035c0cb8e98821f002c5d9809304c60a749c88b9701d2035c00f800f021e2e8c0fe8b9b032e4f1c2418bad00c23a620fec09300162ecc0878ba3053a4e445cb8233173e098c07483ed1756163c1a3410f87da2eac1198b9f0b1e002c5d9809304c60a749c88b9701d24e7c17e81fc81270a741198b9f07da2eac9c88b9701d20de404983f7176e163c79e8ba705320a7c5d18ba1273e18347598baf0dee1d4c80c859d175a38245d4409381620a741198b9f00162ecc1f68bab27222e5c06b808d0d560bb45d78ba30b4e0a6c14a810f176e2e84363858f01250fde14e8233173e4e445cb80e901ae0a9c1508ba71742068c1718f1a86f30a741198b9f00162ecc0778b9927222e5c07480d70a1a2eb4030837907ee2edc1538ba703463c1a1fbc0ef1732002c5d9850d175a13f414e8233173e0fb45d5858f20350de6058829d00162ecc9c88b9701ae023435582ed175e2e8c2d3810f0d821d6c1bc42fd832e082214ed391172e2e941f68bab09ae04ec5d84233853a4e445cb8233052e2e8c17682a3174e068c810429d80162ecc119829d1742017c074829717460bb49c88b97009e0a8c5d381a30d661b2c1bc87590dc202c400782fd17360da40d185330a6a07221bcc0ef17320fb45d584fd0a1a1ea45d642fd84660a745d0805f01d20a5c5d182ed27222e5c02782a3174e068c35986cb0162002c5d980ef17320fb45d582fd09ae2ec42a682ff1c422eb427e87a885fb08cc14b8ba305da4e445cb82a3174e068c14e8ba100be03a406b80250e0908ce17e800b1766098c0778b9901da03ac9c88b9701d2035c01293b11736065c1bc8bb70b5a091411982e110a10de6012822b27ce384a17fc48326950bf60058bb3003e003c5d7847d07ed098e00f800f016a1aac059847d175d002e012800b173e098c15193ef00162e7c13182a327222e5c0d283ed175613640778b9901da03ac07480d7004a3ccc364875305fa3afc02f8061001a2e845d683e9064e161c88b82330bd20bfc31642fd804a0de2131c00b173e009413182fd05da2e8c14b83799292161c11642fd974e0bf41f68bab01ae4e445cb82631e661b243a98e9b00162e7c0d284d901de2e64075804f01d2009475f93c3001a2e841f4829d0b0e08cc322830685fb0fb45d580d727222e5c1318f330d921d4c74d800b173e069426c804f01d20bf475f93c327e10bf60778b9901da0bb45d1829725f2161c4a4426380162e7c7b58ba305da0b849c88b97034a009411790210455002e9c88b9700160b8c20d8ba68017098c5d183ed17560bf45db858f06f24e445cb81a509b203a406b894900163afa20dc26317460fb45d582fd176e163c1bc8c7317490de61f68bab27222e5c06b829505322e845d382e30d8a3cca1a3cf3d174e2e941bc8ee285fb098c5d19391172e06941f68bab09b203a406b829b05fa3a64122c0ef1732009c012805f00c22e841228bac84c74e445cb81a507da2eac26c80e901ae0bb49d88b9b068e2edc74c802500be01845d08bad04c60dce2f39308868f0bb49c88b97034a0fb45d584d901d2163c9cf81fc84c703bc5cc83ed17564e445cb80d7062e0c9c5d382e31e6614741a34245890a179c1318159089d07f67cf87ab07d1)) (q (ReplayFast.packedGroup 6 0xa7452c84fb14ca13843cd8a2103824a542a385410a3212445288fc3147a28bc25b813f078a05ba3d3c29d14b228f43d38491127d1e9e51e84fb14ca18cc14e8a5909c2192c3db87570f4e37b449fd20f145d1e9e27d8a650c660a7452c84e10c9626743d88779075e388c2198df12392294227dc68109f628f22ebc547037e4d744ce44fb94be13ec1e891a689f7297c3cd8a21053a296447281c10f4e13ec2eb893e89f713ec310932689f71e6c510829d14b207043d3865b09f624fe49f8a2f055e1244859496589e6484a3d3ca49053a296426f8a2f2412297a3cdce3313390e2e342838a8f2703e4334471b9da2425237dc63f2266418484382a50f4d18ee52f913b147917363a980ee8b8712dc8bd459782020f342664595844e080a14ec29d14ca165451785cd2592175c52f4595853a29944b28a49127e17342e1829d14ca1a1c31d84f91f62196c5108597055e17d472d834306d61cd438d879314be17442ca8a628b2f24fc2e685c3053a29943438a2126f6165c53185d114bd165e157821b0b2e1e6c37d823e8b2f18ec1ef85968b9b0a7431e8a648b870a7453285c3053a29942de92c90b9925de31e8fb092cb29b4503495b877613224a4c4ed1f7924b632291b305960d6c89c429d933a0a742938a51149212c431986830a321eac32687b10ef2140c7dc8e0314260504472483b8ac63b5214ec6830539170e31f893f0b86298a2e6c5cd145d1fae7e491bf1f8917362e6893e8f57172c49f479f868a4b8c0b39122853b13b42ad829d03ca288214ec55b037e1e7c8aa867b0b822994322829d140e3a144ce83371f7e0d14509479f8aae156c980883b0f421e7c8c38a648f3f20ec980855b0aae1e8433b862f183a1e7c14e8ed88f4311fc11d479f9f6e156a3c3c36120711e1625b91951d611dd631582cb059a056c9444751887a0f0422f472f88fe12aa395c52f0bfe450a384c5f91f251c1602f8e8c8def13443df855e8deb4d847b846f384b2080a377c31120d51b566a783191ab10e2e1c5867a87ef0d0c1fb46d38d0a0cd499746c580660ecc96e806c8d67138484a46b18322062419c92848d5f12dc22090d7099d180e2d092d2871b190c29586030ced0e2e342838d0716403433c46ab82b605840da85108d1f11c49f046899ee20fba2fbc2a31eb902663458fae8123139c3b787710e921b941f08099012207122f4c4730a72134c1f0934709cd1706321867a8b633abc33d451f88de14e428f45a79e7e3a247fc45a588de3ff22cec33704a64d6491691728b03037c0ae456d808602122a4c5f104f6121482445258b824372291c02904b6098415090ce8a3b00cc05b81691ff60512244c3270a15112e129833704f510be2e5903d055e3ba220dc3d3099d0fde121831a86f318cc5b0834b869618cc31a86190c5e1a0c33c8a8706860d6c1aa8ac515ea0de45b182af06d61ccc390831b04864abc5b34391867e062a1a5c34b07210fb6230845d073a113a1c8c63316cd0e3e84c832a870318cc3188b6486f318cc4ba434b8c6618c42fc8b64868f01a4152918085fb11e4229844a85df01a4241900a85db126c23042e9836a4832171c2cb24f90af6311862b060d0ac619e833502b50a762df8a628523094c2f84265888217c2131c45908be032404142458c521884182423b854e403a119c0bd046508e619e838e846f06cc93d422b88a6390c00e9178844302fc7b3421f88763e4a104c0a3045507ee0f883a083a70fe471340e98a923862011c1f11fd9003e73b822c801707ec2c381d30016087c5d1400b83a607ec2c380e91756002c5db8023176a02ac0078209175e11fc70680b317520a9415082a707fe2e7c5d08ba7273608e45d88eef277d0826011938683f7008c5da93cd01d22eac0118bb503f62e7c2c6800b176e02ac9d88b9b001e087c5d1861504722ebc23f8e0d01662ea415082a707fe2e845d3939b06d22ec44ad8eef04120e2210fc0e91756002c5db8023176a02ac9d88b9b001e024c14d81fd057a2ebc0598bad06ce1aac233840309160e645d983e3033614ec3a786e7039107ee0748bab00162edc0118bb50156003c152924503a602cc23f8baf0b0218549ff41d380464f3a074c023176a002c5db868f174603a4067939481d3002c5db868f174612240118bb501564ec45cd800f016609fc15282a1054e2e7c5d08ba7047207bc0748587043e3b0438482b081d3002c5db868f1746008c5da80e92729002e0118bb50016161c2c48bab27ba03a60678e0a8017008c5da80e903a62ebc706939b1762002c5cf81fb173a08dc5ea41fb83a62ebc0748bab08ea008c5da8e0d17520ffc1ca83e30ea21a540058b9f052207ec9d18ba327222e945cb82e3174e0a6463941fb819e008c5da82211eca08e411b8ba117462e7414a82648017002c33380e9175611d40118bb503a62ebc7068ba907fe0e541f1875300a64ec45cd902917420a3411d93d30d660bb45d1902703f508ee8148023176a43dc8798ba304ee2e7411d892c801703a45d5847500462ed40e98baf1c1a2ea41ff839507c61d3402985f501564ec45cd800b001e16d4122803f03e200ac2b685b1219a191c5cb8ed325b239fc0cb8ba317422e9c17693c2848b17d401180e90b6a2ed40fd93e927b508ce14386ac83f7008c5da81d3175e38345ce80e91756) (ReplayFast.packedGroup 6 0x128476b8580863302fc68c414783e20d240828c9321e6495c647812f250e04a48638ea9043a08b415180b1015a02a417090290bea10b474b83f90c8a19fc71586f1075a13f428688af020a067c6be8cfd009e017406e8e910d821b2474d86cd0ea6051c18c8475199a08cc69d43199ae20c646df4ccd809e11d426b8f55046634a2457d257020a067c235860d18ea017406e8e91115e1b2405f87531a3634649608d1698eb33d463a8ccc9927323c0978349020a3a5c0f88ec321e6495c6494eab8ea62942754c131191d0f966ee83e51b9d323e1a481051d2e07c464790f3045a495c0518ea91ef204ec6494ea99d2e1342741c337065501be23284931dc201ba657cdf5099d32b61ca8c7e99473aa468e4c8f83e200fc7478ec286933a5c0f88349191e3b040f8803f21e608b40888213015219a496d4c8f86923a5c0f88c8f21e6495c651812f1925328e1a48c8f21e607c492b8e97192604ec96d84cd8c4e1332649d28725b5323e1a48ec298ff014c23a8eaa86933acc8798645069130865cb84cc86930d240f88eb3045a01547bc8e97184214d405880ad20e130860f88eb324ae491433f46e9823230821a4c1f11d6608b405490f300aa3de474b803f0dd20d24610c11120a200aa378ceb50a650d2675990f303e21ba4116827f05c2491492b9029218e08742168e9707f230846478c7f069232c464986f0869302f41a44c93817a1d1437381c90c1a06646594c8f99363abc64c8c95183e323464b9319017e066401b805f072a321e3ac934498ff0da47648cb098433acc0f89245218e10b46108135190a31f43068c869843329c7698c92876f00dc1db46f1984232bc656803720dd1ba60f88eb3045a09fc87982e1248a495c81490c7043a10b40948119025e329463f80530de21ba46628c9b191e32c423a80bd00be066474146f199460da464946e99da202fc1a4c19903921ba437883489d6700fc75f4cb5993631f429e8c9c977f445c13c4bbb977e02ec05f8bba977f1a9c24987650ece1d3437383e31d6632d47be8bbe9db31a0c9504ed78c5a12f625f84bc9da718346554ed1992a3b263068cb2897b12f40154ec39d2e07c4760c03f0426158c96d4ebf83e23a3a353c6a30d4e1d343b483e3092632f429e8c829d6f3e546264eb58d0619e2759cd911a3233d45f8853d127d3ac60f890e704253abe027805319313aa60878d949d4f3a9c26b83691b1d3a9e65884d71b7d3a5e01f81f10796084a746c4751e553a2601f82129cff3da405880d499f3157c0d785568f431a0c874855b0f42155a668c291090a3ed2640c04504250a260f78289048d31e62b982510bd931d60878cf8833f067c0ce8197034633420cfcc75032a067c6404c7598f231d273ac33704a609e21c7c38f066539c67cc8f7e9cb3019c883432583660c947e54e51814202bc2554e4386a20cd419542098412015a715c03d2661387e33c900d0cf5386626b92bc81ab03542554e138f523c3c95e4e0b84a64aba6d8c08122c5333e1028eca8a030cfc28089029237121482349138c8a149c87448f584a2080a280c33f0a0224623f0c6890b751406280833f0fc245bc47a820d1bea2426276932091eb0cfc1e887e11daa189c47a4561a642189c76a45018ac2140419f89188c3f13c47e64501867e244c3f085011222187c4814501867e240c19f89090a3612c47cd88fd09be158c33183d11daa3cdc22f84910866140230fc3370c3d23d626785830f2704043c9485984a215cc1014561867e0cdc4738561121118de2788e708c3f0f448b792248ac3246c489856101e2187c48884b10a36246427d88fd0922137c82f461f896e133c31b89028ac3246c2b0861f120518de1e889188c3f246448e83d10d5d158647a8ecd0e16395c31b8913058a24442588df10c3e10cc48c85611206247442c8ed498e743bc1e385de985f177c7af4c2582822e8a5eac3451ec64c1a5e4c1b502bd1c7e1a2871f17452ede31a9092976b032c7944bb38c62171c3264bb18ba6421a1fbc6630bf240e41fb9338895b17242564baf878e03b25d6c31502792eae2428446835b06b42d845fd8bfa3e4a5d4d28323e92e9e5d386e4857b396497142a3857a0a8c3d34ba79d3623925d2c0b700dd2e8e1a292e2974318a416791f4973f295447181c114392e762c184150afd0a2e147828b1a9d2e6e61785109733039c9f54b9781f20404015440f8c9e1edc3ab85c9081d24fe0ca893e8f43034c3d04b6188e64fe2087c0bf021d10f621e935e94cb0cdc6674a13804a284a3f2c0ad0fc9165e27885968e5f03543974a638d1646123b9c4670ee516be2d790b883fb01a40fe4a5f8ad64c6a52cc4791f75294626992c29493059c95c4353861e0d4a1c6c683071928f602d8bc882c706c40b14a2f81924cfa510c33924f1175631f85d49427006471547e586ae1f92503c3351ca1055e2988156933b426c93042e98a1a0ba2398c0490e6124fe05b936c91cb067497b48af845e08b4170827f10a11eae0e883888f03143471245218a421e0437047a78c4643b23cdc49b078e116231dcea31b61175e151823089f713c4457429d838242ca0b7c4fb14ca1eac5248a3d09f62994319829d14b2138432587b10db21ee43c8816f11ca1e9c53184fb14ca192c3dc8791053a29642eb829d14b2124431d8a2e82df))) (q (q (ReplayFast.packedGroup 6 0x31aa086c03f020a015c051901f03e208247588c77019e4f940778c01007e041402b80a3203e07c41048eb1176a02d406782e10c8e166c01193e5020e03bc0e1805b021a30e469f80d908ea21440ce81a5179e33642e68d3c821b016c0828bb503e200fc10482e100ae033c05a8c77073e11d4086439f832e214406c8c56838704bc098863a81df041c011803f020a015c051901f03e208242c380b51c2e2ed463b81c3073e1284077874f1c5a1a9c097813118051a9e170800b0f3a18345ee44a1873e041463b8c0702762fea1cfc1f1020a00fc1048bb500ae02d4051901f0b0e008c08384671d62166c32382e100b60d241cf81310276128461a80d910a206740d181a519a6348c69685cda6521224285832323611286233819710a2036462a439f88ce0b84695819710a2036462f812f1b45070e0e181311b32346c5fa8d8d032e016c1fd8cac83870b840e1800b17a62fbc2e6879c8387119c02d83491a2e312c0cb9388820f00fc08280570146407c0f882091d62161c0678e17176a31dc08381c3073e31f45de8c9b193a04c41098c1f0af605b464b910f1f3203ba1cfc03f020a015c051901f03e2082475881070386161c0678c77042615ec1cf8cc507d32f141a48cb8876b0e54077934107690e7e01f810500ae028c80f81f104123ac41cf813b0386033c3068ca6873f070c01f810500ae033c663860d1981070e0828e17024604946bf8db90c1a18ea083c107197a04ec6524107820a385c5da8c771fe6046409181251a3e31946078dc11a6605b40e14023807e04140f8820905c2385c5da8c7700460e7c1f481071fe604946e082851b210fa61f482871822378469c8f950262319a1f4cd911a322fc40988eb6873f041470b8023094200fc02b80a3203e027c0f882091d62166c76382690c8e02940508c7709ba025c88b88af01364f8c9248445033f1bc433f4107997e0a1c64c409b83e200fc082820900ae028c80f8647176a3fcc74982f7033e04f204bc09f05964f8a011cec7012e00fc08280570146407c0f882091d62161c17080cf176a31dc1cf8023013604341f48d410262084c61d857b01b234bc2e6810687d3041463b8bb5007e015c06781f104120b8408680a3203e161c1f4812f026236e21f4c2e1042615ec1f48f950f3a30242e6c5cd0d910fa60058c61069339c4077410d9bd234fc60c81311f2a31c204dc09b012e0b8426b810d0d921d4c1f3905508023fac6e74023873e00fc08280570146407c0f882091d62025c2c382e1019e385c14383e909ae0d2420083fd0046362a1f4c39f007e04140f8820905c2385c5da8c770d4e00fc0828057013e07c4051901f04123ac42cd864707d11a9e143829317da34546c48f95026231221cfc1051c2e1a9c1498287073e1b347f981251b111b3601f810500ae028c80f809f03e20824758859b0c8e385c64a83e99bea4ca21cfc6a7050e0a4c01f810500ae028c80f809f03e2082475883e904d2026c2cd86470b0e033c70b8bb518ee13743668c95193632d474982f72652100409e8e2b033e0e4c1cf88af064e2eea366c2870526025c082803f00ae033c70b8bb518ee3fcc08c8bed1b0e3454624853d214d1a9e0828e170d4e32840918d828d4f026c1428b610d4e3fcc0918d9e8d4f1b3401f810500ae028c80f809f03e20824758859b0c8e161c06780b5176a31dc6628bc5196610047499329027a38ac1c9839f0d4e3df465c4b61824a04ec65546cd998e3fcc6e143e9807e041402b80a3203e07c410482e11c2e2ed463b933907d22efc3668b61024604946dc4bbf977e0a341438d1117ca35bc7ca813118852efe5df82811aee2fac68981311f2a311a5dfcd9917f234740988f9518a52d860828e170d9a2efa1f4c03f020a015c051901f0b3607c410486470b0e033c052809f1c2e0fa43668b61177f32441408ca096c300fc08280570146407c2cd81f10412191c04f82fa8d9b041470b8293051a0a1c6468ff31ad50fa604d809705c2135c08686c90ea60fa41f38393073210049248ed7089e37941468d74820b00fc0f88c93020a09fc747901e894312846ca828d1ad9128614082871ae5116e250932886933a340864105992607c401f81051d1e495a18cc1a509b24ff45b04105992607c401f81051d1e40a2082cc93007e07c47478c93043a0d2408281a5085a323c0978ea902523a5c1fc81f1218e43cc116924505c202b4366845b08d20c6426c800d021a030405f86c91a363aac68b4319977e030418c4bbf88d206941518bbf1a0d116e6da8d7d1b4e11dc0d284d9001a043404480bd0d923a6c69d8753199900369bf800d08b52f3e0cb81a31a4d2efe3068c748d9b037c7e48cda8753016c0308bce85470174752419f80d218b41d48e2a828f1424241925e820b324c2168c8f025e07c401f8147033e041475f92451b69067e649803f03e23a3c8794105828e1b34649821d191e04bc75481290692041474b803f03e23afc814822d24ae491405480ad05462efc6dc82e1025e328c0cf80df19b614346a1810f1bc5336e171838f1cf1067e0608105033e33f466d84671b59336e02788510d5a037474d8d072716336a67ec05f00ba33ca651c12f020a4a1c1d686451c552efe6518d98915f17ac5df46cd992600fc0f88e8f204d051e649803f03e23a3c0a344a180ca) (ReplayFast.packedGroup 6 0x37d4265431b9896300418d8b371656305462445038f4219da18dcc5b18022adc47d8b37164a05045168b13166a271c18d85bd0a4a0e34623431b858a2c742588633110e1a0c326909306361ec40788343068a1de42658a7b0a06188c81c85190f41316e34184b71cd24b54293915c98ab190c86a862c98a73ee44e34c49966e23ec5958b1d189207043198c4d8c223bc2625c4f31802137427690e118932cdc57388fb165619440e092a6988f17e486783ef2655310e59b8a2d269229ea61dc6430bf219fa0f3c4ed03cd30660a582b2910339a426584bb24810f6673484cb09a212ec25c83d91832011c4404c118cf6475433c4c01a536300434090351821300660089c68def03fc34181d909da1bdc0c84c0198220ce474280ff16260204462818f027e3002235c1531eea11ac262910c986f11047ba4c35a30640dc1028c3181e2303a608cc110d4e271a60fc3611db1307631e87a1230d30662ac83d8982f11043844c11a1c2300c59b8b2b182230562708b1c982303fc55b8b3715ce28b41628651226a1eec102873b1626271c607cfd323121a6a606c5f91bfd302612885f0863b0cfc18e4237a4de16c411b867a980f3cc413a4b2d965a138458f4c0198022cda601c6830dd11f86313862b0fc11ba693b894901fe13b40ec84d10abe156c02384570a161ba2600cb2b163a3e845924bfd86a21a148e192010cf12fee725815d05a647125fcc1c120e52fd637f8fb48e37146c38d4bf19c4e16ea5f7c56b25252fb605680a105760d4a18ec08104f50c6e162864d0f621eec390873b063a0c6c1b5814104860aa41e788fa97d74cac707870897cb188c92f81471ec1131619b84c497bb094c8cc829097b70f5c61884ce856f49a415b4bd997b20c9c96b4bd9888219d42f74bd390f2442c313844104ca3dec28a4bcf8bbe15fa5e2c4bd259600aa5e1c6ff0c592efe2938c270f422eea5dec5f925512eee2938fe6976f0d74300867896c317e460e4b1b888221e428a8e01097e056a4b2c355219122be2938fc091034a040c84851864e057a068c0d122311e8e078909283970f2c07641c789c23902046c1cb011a071a376c46707c11ba60c5901d03111b361618bb68d4f1a04701469b867e020413e46418d0647fa31dc56b0b9b17e489f459b84b20cc22acc04b23ed13161298893065e18a4332866b1f69128625b8df888ef3e2c87e8fdc88d714bc7e1445b8bd617c415092f287ff17e432e43e987a2428a1f2c3c70af90e7e32089648693032c09b83199e32134217dd23b098a1cc2151c56903e215fa104c34522221a6c5d941c3807a015a086c0652239041e602816d1a4104161cd84170dd9008e01f81f1020a015c05180a5203e008c10e8edd1d8103be1ff8e528137374c6ef83fb1bcd008e01f81f1020a082402b809f0146407c32380230b5216841098097a7c64a2c924402383e200fc082820900ae028c80f8587019e02d405280a11c2e2ed463b8eb10b36008c9f280ef05f6026c04b810707d204343068c96821b0d243068bbc820f119c20082e1021e135c18c83e70e9a1d9424984dd0a6a041c5ed83491ba1025e323858705c202d40868c851a522f6469f84d7072a0ff402d8475063231fc3d18d3d179e336499480970a150436323858705c202d405280a10386043404b82a309ae4e2c3648753073e11d48418e9c873f373c1fe83e48547161c6628bc3196e016c1fe8cad03320654658888118f5043626e8559021a134c2398b1b11360ff474e8cb683870b8429a8539020e04366618deb182e135c23a805b1d39041e26e9070813700fc0f881050412015c07784dd0146407c75893e5019e02940508bb5020e34c404d85350a7241c46ec409b807e041402b80cf020e37745da8d311c2e363c051901f03e2082475880ef05f632ec26e859b0c8e0b8405a80a50142043423b84711bb2375404d8dbf0de20da42868ee701ba3412086c03f020a015c051901f03e2082475880ef05f6033c0838cbb176a34c40cb8c77181a016c02780230b36191c17080b51c2e3a743ac885105461b8406c8d05038a423463181651d4e04bc17b845a820f041463b8e17020e30443068bf0820f00fc08280570146407c0f882091d6203bc17d8e17176a041c6418cbf021a14f430681c285f7137401f810503e2082402b93e5013e1ba20e1cc990232429c626410d820e041470b810d0332183464c8ff31b09043601f810500ae028c80f809f03e20824758859b0c8e2ed417d8c82820f041470b8bb5020e34e43068d18820f00fc08281f104120b847ca810718ce04bc6d64107820a00fc02b80b503e2082417080231c2e3e540cb804f00b611ac3ac869f020e18346264107807e04140f8820900ae028c80f8eb127ca04bc7bf8da081df03bc083812f026236a2083c0ef020a31dc0838c0f02762ff2083c10d01de041c011803f020a015c051901f03e20824758859b0c8e0b8405a8bb500b6070c61b8d3901b211ac428819d0346069466a8d250b9a34d20e1c10d01de041c027803f020a07c410480570146407c75893e500460b8405a81971f2a319c62d846b1f1d04360778107007e041402b81f104120b840678bb518ee30346eb8d3102623e5463140ef820e00fc0828c7703e2082402b80a3203e3ac49f282e1019e2ed407781c3021a04ec69d8c151f2a)) (q (ReplayFast.packedGroup 6 0x39c32687b10e1a05bc81b80f12692081416181150f5e1c5c39084ed102a4a642688b5707ae240444b8cd516963094560446b96ae18d457880e70c9a1ec4386816f206e03c49a48205022a11ac31a80e70c9a1ee43c8890116a22c34266c1c125463712235c4f1079613342c141158c6a039c43e864d0f621eec386873b022a30d40b7411588d62eb408a846b90fa2d5c31a80e70c9a1eec39d87b10e420cfc07f8c8302de4d24102917d16a22d0458b8ac1092211ac0e38b4a822b192408a487d90fa2bc407f8b071a4f42841e8916f1a4b08346574b3b840a4d2245fc563117d2c461a28e66961b2c3427284e316752c3658684e11621348e27284e316d5347e1e38ead05d9347632485de9a3731dc7c2827c9a33177c94146f78dee300a08ac0ff022a13da60dc0ff066e49c460d8b969a2f0d145d181671f7d25264a4919b16d134569bc916f14f64c821a4c4ed09a20d2496f4c1b85a2093c1988e370b012eb668a86630dd30ce4374494989c60af227bc1d9067e064403d8fd3129213b460d411583b213dc5d68fdd031606243318f270ab6157c0dc901d0032045268ac0ff09da13ec26883d7239e015a1dec3bd0b05344e25b92531f8533566fa862b19aa093c10c914d1d05344610280f12141034634d80d10639341e2ec8db69a0b040c07d8668943f086c50f4cfda0fa498c91f4cdb817e1ed266cc49b070a198c22c93ad21fd33566fa824f20b5055619b8e84803f007c0aa4ab78d062ada104c6310411330e2419332995b02fc661481d97322072651c625195921460d9885097bb0cdc5ee4a13804e284a632c68318c92e662b38ca2875301741d442f985f22e62669c4b9244515262a485ec8eeb0b3c3ba4ccd83424b3a37dc5d10df5147e0cd851e998f02f49e2422183360882662c13b1a99330e2338f3a802b018400a4cc18e5a4d6a65fd1d723cd32f66d28dab07f636ca3f0c6230fc132b63158cad25a92d6e1af835d200106b60d690e8966f03fc1c840e781ce2cda45fc6431dad183e3218b5a81cf183c64180e68d1713dc345460f8c1e039c2de88bf166d2d6e30285b28d171a2c76d46118d160794793460f8b7e18443078c7516b518463078f9b01cd183e4f9860f1c6618445c58b07122e2dc4270829c997718cc31a8a8a99730f142304cb7879a01242684cb59bea256e27884cb09e2256c5cb4cb38c6a18c454e4c8d9d96460c5354c7f959a146c5644155866e009c00c91e723b2092c0aa80b2951b18c45464c7d8c4e477c3344bb589e23f22546c6330c6a2a32073c0e7191d2e6e19f924e85f718845cd40e7996631f4324849918fe0c542e48563223e16f494180ab251600ac2bf82051bea15f453e864323b60bec316907b01ce13745da4c7f8b9232cc63e85bd0ac615fc361820523b6323483d85cb18fd32ce2e489ca9963312c7344cad8a4e0c948744bfb836a2fea646c499240531f632490e0893316f424c864518fa3d7c1e58c8c99570f0c92144db8962136a646cc8f0ac602ac2de928b191a15f263ec49918fa126405585bd191e158c6559283190a15f2655c5bd0932323c2b1932713ad32062bc8c80994f389433b4b9b8c4e149c5cd8bba994b4e047a7867699470f042be4ca186c64eaa64ed2af1e9617fc223422da05208b264dc64519330c3c1824c97808a01240c841d583aa064264ac56320c20e6c2db4c938c8a23ec33c82a5061932161e18c84992303c465742979bea1572116c22d052e09d2647c5c921c932362db8227190b158c1eb8c428abb2e5c94c41e7815e122c2ab81e70ab9320e1e591ba98fb0f2c2788c7c990313043164c7f92be13844b04c7d8b7a4a2c055857d0c4e15a46104c7b87ae19a25dacbb5027931d605585bd07d34a2c1e883e90afa319e2b48b9698cb19141b1852d0cf5318694a91eb1cc5317e1dd924298a7171486d425f84be17ba597d1a5165d312e25b90d6989312dc3164c439bea493260ec30502460c32184c13902420c2260ac361016530061cd91b6977329ec26584c9077e2e5a53dc4b91bea2e5c1e984d084f309d4640827892cb2f44245907892c70c3c4b24499930a172415e8a7b183e0e3405584f70d062adc24c89628a071a0c28149c786aa271a53dca7b0c9243842e5920f12dd29ee53d89850b962cdc5de892a94f729ec59b4b35822200aa53dc64921c229ec59a4b3394be37f499b4a7b8c8a02ac2de86491fa226145998709265615ac1f58a7b096e1104316924d05820f347e484cf09ba03c45dc8bf18c662cf253dc5cb12aa25e453d897c966f172c4c34b358b96260a599c5cb11a92cae19b907e831b02040c643d987b202044404b258bf6412c2408f9296272fc47c94ae7a26e0c3255bc52d20811bde19c86f68e37138438d4a7b82823e823bbc7770a0d298e2938a62945b0d5483c830f01260e224e3c645061e0e2a47dd30b0cf10af615e8e33138d0af657388fb0d02314c15e4963a57e02ca47dcb3711f60af459a89c718a6094c19b8bbd0d0646c42928b331656310c31882051b8a0aa455148fb980223ea443c2af12bd0af615e8ae68637191458942bd9802312c18d8681073e0af4340839f11f62adc5168b2b14f6258c0e082af0e3e44bc0a080f11cd22c9215ecc0111f6316c55b8887163a29ec5928c1d09620d140a0851905792c4e1a190e88f43) (ReplayFast.packedGroup 6 0x447c1e1924d09820d34124868318ca0e3405981e325bd09162b1911f078609146cc8c84848b40ec25b924c82930ce48d840c78292320c0634149852e031c08b84cd0c9236542518901067e410c28b83d70786492432288a11c060cfc2ef822d0afe4a0c3138669248603ec0a4864524b20c241b0866d0cd64e3412280b291430f0c1eb903b24922282480cd9513ad2286509866918911dd671a8e58891b1a0c70186f6845b301c116406f817601ba1c7c6330c62228215ac64505960d6c81c8c9311f60444150838e818f34d424680c70b0615a42b38897172e4222063c2971a6a275c6c68651099a191408b864907ae0f2c1e182b5112e49242ca8663018e445c3ba84c124b20d8417a47758c8a2f3c3ba42b58c8a0b2c1ad833719822b9c6c7892c852f34d432484ed056a275c44b83c307960f5c68c82968eeb18b463384ca8b2b1eec39d87b90f222d445788c611201123608b89d708ee0f2c2c18d870c4e15a42b3854888ef2d042718b16889b2db459743878bd6051c33f4375844e0c321a9ca8f13ad0c163138d05099d045e08b83cb09e20ad692d84c8848b39f4226848c822f13344b18116824300640819240822f045c54784cd048a158c18282b50b063e7419d827b00ce158c2c18647223e0f0c0909249222e0dd2182c2450ac6045c54784cd0c920c14936834d205a32148424245822e2a3c266868506aa191483c829b261504861278c42822f1334122835520f232ac1c490870b420c0c91e8121022e132a1a6c2cd0b290c1632382cb069a30a48bf8e4708ee4cea122d29b19562a3c26683530d0a0d54322907917a2259447d838707120a947108245060a48f42c18bdb0ee932ae18784cc870f0794187838886eb0dd41c38304951f34d426690ef0c9203b41e5856507864d5c1eb8a8f188617e478f438b86aa19141c54b9ba3a2490c6fa802b098e2e6a610d11f1955145e2c18d052111133628b8c21099a38cc4eb4c218c9243bc07683cb153734ec2ef4a2b871a17e432187091776411a28bc51707962a6c515833b0b06189c2b385690b2e36142a44a2b8a2e0f2c07689d68a9313c461045178a2e38cc54d451793ae43bc32485df1a7a275a0f0ca2b09ca478a0e8c1d103c235da25ec33704a61522180c44121020994128802b097a145c43c80eb060136661288c791e9617ec2234a43a6aa011c2254a2b9486138c5154d3b9a9a34ea6cacd1d21dd36460da80b29ad715946b54a9b822a36548778a9b1a7517362b28d910b99365608a8d35a1de03b43248d3491eb2a6c47a4c07a05208946034d918b3e383c4444ae795ce415a6c7d02923e536362de90ef01cd26760d2899c8a1f3da4287923e9b1709442a44d89a2961182130c66309da4c02101c2030c59067e0cf82609b0f019c031809f01524d926c2c067018d080e1018df49b0717e49574d77a6ae35ba6bac363182935ce09a92de962715ac5894d3b8aca190c2fc8d3b162535c671b815c9adf18042ff80b29adb190c2fc8b610cf24c747894d6b8c8617e46a687091c1e16ea1abc68506ae4a826a6c5f91a874b6499c4d418382124427285469a7f10cc7a54d3d8bf22a3c54d91409a774abc44485d325b20bca547ca8f0bc131ce2e98a8e917731cc076471f83821c7a022c8bb008908be1178a9b054534e687780ed1a6b0f2c2ef4cd9915e33645df4d33971a24640e08b08979f189c5e74d31815e056a697c5bd1ebe039a3f2c7e52009096e34185f926722d84320824d04b532863228ca09a5b006c0414d2b892e181a694c4850ced14b62f885eb0c02401212dc52d06c9085e6ff82170cf1067e12d8e49015a02c4300819e8a630f34463414d8a620532692d3550086112a5b7c6330c622dba66cc6231f024b5266ac5bf15390b9e164834505cd0cc619885fd0b0131f6025804305d917f619581b30661148e48383df122910362b585fd200a17c2201d16908bd03be2b885231619026e04d840d18fa37342008dc88137026c0778dcb0806371a63ec40707fa376a063c0c704e930966f78b1887e30fc48268fab0162097a5d6c027088a0852586c43f0be11516248854495bb3c2406a4a9f9c4e40244444a9ba5b2180c957458b89924de46fa45898b12162c2c68dac8b1335742c48d68951f389c2cf888895070a8412d4a758bda17bc03486fe94cf4c145338f2e8b47168c3444a678b463dc2489cf4d2012461a476c3d70206231a3c4d37907a231f2064c7890c990116850937907a249cc8b18045195e45bc04180a50192113c722412b8d0604ac332471b86b6244a27bc0ff09ed04ae1e28cd8822b04540958a671506045453a84cd11da2a6c0e080e702de0f443c98a8f040a138438d85b925562a52541c1151505133608a8a8314ce13344d54a67822a2a7a0c0c1810106127c2af4793a6f242843c98ed490fb3b2c533479f9a4a4222266c3d101fe388c83e9273118e472a08ac115099a05bc31a80e70c9a0b0c84980f10f621c348c182052142275a266c11513e511ae033806320550456235816f022a0b0c31a80e71a2a13748498d1120f5045608a846b160e18d4073864d0f5e1c5c3d8872102de0b0c84980f12692081430f8917099a13b494c84d107a621f415e8b7115ba138c3cf487d8c560cdc9388cd4899b18d4073864d0f721e445c58949099911ae235863515e2))))) (q (q (q (ReplayFast.packedGroup 6 0x20419f81cd03b2446c83e845d1b5a0f0407b818f01a2082c6dc814f02a220e48a980b11dc60f3a07bc1d920fa0f046d680f71639076659081d9205e0fa2590ce3303b240bc59080d101020cfc2bd8db924fe36c2590cb990782159c7518582963f04545858aa5068a2b8258ece331b72034241ccbc30ea220e2589c153098923264648b9493ef081439d8c30919327dc4648b9116ba09ac3c94ae5896e32c2532cbdd14ca445203ed14b00fa33f2457c4ed115d2ac61218d3f0a0d16862d082a5203d29e66d990031b5e01bc6024a438a1a4b42513d21d00d9288627f8ccc938705a4602485987aa21624afc33505964ddc4e348879e0644a2441c63304790f561ea80ed23d121663348f01144112f62b2922d04a603b425e826514851c4619b851711f508f651389c3047a38cc5724517a45a145a11ecb21163a08f458f8711164618c42df864d0f621c344e185df21de08149a48ecb14f230645584711910e257c4e1823d163e1a047dc8ab117aa0e7c53c423d847a17e4590423d93862c8411e864318f908f642c8b2316420af44af85cb25522ac463c8a270c8e2c4c10c8883040a3b2c38886f9264a08f41578ae491072c844418c8501d931f699c92d91625307e316824f0e35216632e82bc8b6f34944df43758c56188c1ba41fb8972188c31392090ba216dc25d862b09a207ec767455f8ba24792136c38d18ca307c059418389d21a0c1e28e6f0936157c0958fcd0cca0bb4315855719f231f422c81830682031479b826d1bea258c1a388589b7f032c70a4db9841a082c01541eb83d64c4c11a93429b6b482c78b4dad80c601a422e4da989c245aa184c3370d0a0d4418485169b47224c314829084d7082c1358b971a4d368619b84770aca382c1299121125a32fc8e888931c6e37e49174d9f89d23f321b2c0a301420d926ccc59f201136561028ca59daa045a239ce950e921364239937d216115367b88ca48a27153496385129b1f0abc4dd4d8b8bf22c4a6c2c0b11e0935c696c90f704ed34f67ea84469a770a6474145d78bae4b4c72d46779e9a402433b4575859e15d2063c0c70b0b0f442c24d2b98560b7a694cd5d08e63592692c2af1255348e664871b0709346e127834c9a3334ac8c34d05a052495c1954cd589920f0c5cb4cd1841a0f5c8424cc98ad2082c2c1471b8c4e447c6fa42b58d06319438d82b4998703fc660c3d124b912862508581253132f67ab93051cfa1162284c5090a6532c6220821499571e4c08b4c93896e324a651c3af1bd9326e1e89084992746548da4c7b8aca4202516cc7b060915de2bb83048b1712dc2b28c490b162f6c924468b87820f5492441e598ca0794516868a98cf0cdc8d9478b8f161502630c5f917dd0e2e19d838a8807100c2514c5f8282294a2acc9650a662f42081c1030ab2133a298c1030a61316e21f8e22989b0b2c7d64c438596306419b91c706b623ea60cc2cb06b63eb260ac1671dd9301e16686451cee24025ecc491038d2f4e12885ba966b191c9249259060e089c59a4b2d98ee3ca406784608b87348c5964485849e4c5a1e6cb25188d0eee07f833f2376170c8bd83cd0776189c25d8df5090a362a090c07b024109ae49683bf087e09ac22f43c998be4b3203ec07d07912f3e128831c914310fc01545bba46a22822d9c5bb083e16ca5e2c14f01ee062a5e1d15f1cf11cc6714873105aa3f525d6cdf517852e861778d2886130c2473a4b5ba19e17b412c802a81fb03f490b448586a6490413585f10bda121492f4b55805244aa59ecd6f165519b63368a20965f08442664b0d9ade4d3a53dc4411961256e99b92d914bd23fe2788a7b12b501fe19b8253089601fc03c892d00c6474465f85fd16b635bc21d85ee9123112c586807f23a119b612c8cbe86630964198447788820a445ee86270cd90bee25b935084c3045c17d849911fe09845a784cd15de070459e863309c21acc9528dc485f70bec08b84cd15de23fc1308b4f150218d40e08b3d09c2313217dc117099a2bbc47f8261169e2a0408a81c11f7e0d1423b8abe84c32d5408b8b57022e191424c868311fe224459782fb1d0a274c59e8b47066e18cc2588abf0c9a05043d88779199209825aac117099a045423b8117099a2bbc51c811515022e842de84ed0c92316c5f58b5497433a1431a86830c9a1b343d880f10e424a6440a862717ca17c44e98243066e37cc55f46f385a21bca5b6c683165f31943228d6f0cee40e42958c1488ef11dc4e94b0d9f5a39b45514af18ad6493217dc2fb1946312212dcbbd04b52a3e3dc84e5216d284e24c8cd48de715cc379458b896e2eb22b7c3d10b150b1e91682c6869b15bc1a649638c4e330a496c5711619079e05281e683ab41140ea43d9867e0f62480c355193522864018bc48cdb2f645e94595859a2e8228ec1950a39133671984cc8a2f094c5329102899b045c4e944c18bf2190223bc25326aa290c6928019003a231c1a986291ae2224a1a9c29119a2111a184c25317ba4d9c595848518310a5e2e5892a847304bc26841d783ae08e2124d3611fa9091609d8cbc822f031c2b183530b062ec408b833f1a3615fa08bc4cd018e158c1a98583022e361c5d88647048a363412484770ca20a5c3318594852f0d4c06385630b0615fc5d88d1a8493031c2b183530b06133408b8d87190a) (q (ReplayFast.packedGroup 6 0xbcc230905b04de0dca018c001006201bc6ad80711e72491c0988d651aba358c1fe84d3047901c60378d5b00e2357c1cb803100020fe42788d6301fe15b45f0803307661cfc3a4841d0232357470c8c8a80e300c40008479095101be21284a3006304c40188d5d08221324311862b277900c609892291ac604a468780311ab63f241fe83950bd201bc6b284950a66064c0da81b919c2322c06e84d702121b0434983b0806304642288d5f08da115c5f18be107a20f1409480530262358c64584d7057a10146b38d0f1916065c05b800101f203fc75e8f851a8a354401880b90d461a7c3d68e9b198e0a044728d590c7e353a037cf431aba0ff411e84d709a6322c6b281b92435000e0948d0e800327dc0008d650196343c0cd80cf1ac214ec23482f5016a124c3b386e7038a01bc61f80cb1a1e000c050816502d20f02037c0cf1ac200046b280cb1a1e14ec23482f5016a00bc0b6921f00d9000e00084fd1f862144038806f02ca0c946ac80011aca069c0678d61016a032c687853b0006035a037c81d000235940cd80cf1ac214ec05a81c5000700046b2819b019e358429d84690a41000603780010196343c03880a101862f84001816902da338461f80eb02ba04c47e4406f82ca000e0008d5b00e2032c68782f9019e358405a80cd018635445f0910f0d4a1b9c3068d690cea3c746ac400180e2032c68782f905ea033c6b080b5019a030c6a88be100b600046b19105084e35740298467000604c461f802f00da1a7c20f87591ab20a1c209400382da0e82000c0c317c203346a880710196343c17c82f5019e358405a80a10a7a03840b28169020a33846af8fcb08ca01bc18b83290002000c85e8d4e81c301c40658d0f05f2033c6b08f3f0dd61da428780e1073632b46ae450f819e35840658d0f00e20be429e80c31ea62f8217cc199032e356417c8c8a81c3030c5f080710c4a18ac04f8031005e351461f80e10ed504160b68104882719d46b443cf88ca357a082c50f187d01c60678d6100e235740668d510c1a18546b48d6708463662038c0cf1ac2119c0658d0f01862f840828d6300e20bd465687650ec61d343ad86a1215630fc1e7800507c2102626b811919150f3e0618be10196343c8558c3f016a0284036840902ca05a427e83c18b023382082c071020a35740618be1019e35840668d510826014c0678d6108ce0f040658d0f019a354402d8cc70d3e0f3a204c0b5014242ac03687a90811107e1a18369198e0e2443443738c2a3542082c85100e2033c6b080a506e6107c2d18f4c80e3041403843738c2a359a082cd65019e358429d881c80e335940828d5d01862f8440e805b00a6033c6b0846905ea02d403882211c3901c634d80cf1ac211a417a80cd1aa20a141408d591a9e2c743b287630e9a1d6c35080711abe0e6495e85a5086e136467084fd19160c9c0b14071816a02e46a281f306e60c9c5908070882718346b441059aca104c0828d5f10722142590c16919c104160678d6108d22c743b1875b0d420414428c0cd1aa104160678d61050a0a046ac8d4f01862f8442881051ab52146869910f09fa13fc0b2885119c12c7617a80cf1ac202d42494413882627de0618be09073033c6b0860d0c2a35a47088d668827104c40ec0cb1a1d104e02d80cf1ac2359423482f508260884000881d00de357a40ec0551c4d104e17a80cf1ac202d470e42f5819e358405283f905ea358c20384011ab63b746ae4409987e143c6af42f5819e358405282f5103a359c2048412903b0bd41fc8d990d371a6c6b444138826356a3a8c16d1d161e9234dc0cf1ac2033432dc60d1aa10bd60678d61016a357406680c30196014c23383fb1aa22f846878d5b00b60f3c35082f51ad20a1c77981970ca7049464543cfa15604c461f42f581862f8402d80cb1a1e03346a880cf1ac2119c0298131024a30fc64580d905ea1a8c34f8e9b198e42c41e7463fa0263382287c16502d2338406f90be898f43e467044bf8d4242aa1e7cd65078319d46ac43a1898e30fa17ac4c7058f42ac61f42a3854647ba154c49119450546040882302a211048408c790bde189c3148621049a4b5c58e83a104f9063e0c7824322a10a5616286510f9244d44fb87ba831b3b343858eb9058a0cfc18e869b04860aa418f8591027e06fc0c6415182a212fc96b4275986e47020ecc33f04fa09d403d8bd2839b08146c640f78c7e196a068ce0301a23f4c19f818d01be0194719808101ee0c741e78db91dca1d441638e7881ef03dc0688fd3067e063406f81cd00ca02040ec8db907821d447118fd5065244f47f741d981a23f4c19f818d01be07340328e330d3607648f486690b060f04015824f1071076634d8295067e03440c68fd301be03dc0e68e3302a6143c17a40f781a23f4c19f818d01be019431186250c42448407b881d0b06194c1e381d8963b48fc796851090733b9473c40f781ee03447e9833f031a037c0e68065010236e41e087511c4620e489e8e78907303447e9833f031a037c0328db91732194c10580f70c42448431286230496052c03e81d998aa177a07bc621224218940688fd3067e063406f80651c66020418e83cf041636e47728cfd0ea23da469d8e7881a3034407b80fb039b07342b2912126ae36e45e7802a839b0f0462d40f781a24d5c69340d19c66) (ReplayFast.packedGroup 6 0x30fc06d800d17c2358c7fc86b51d2a1aa49628145191613f422384531ac2169c0174071801a2f8401d80131aca358c0018c3f000235742698071010a114c22a8d611ab61dcc9a092b480e3004c6b28d631aba134c6948003187e002467080db001a2f840b280e31ab611548568d6103a614dc11e8ccd085213f46b3891b0b1216d46cd8b6a805f047c6874013800600345f091a1028e000c2654009801a2f84034800100123594241850d036a02cc009816521f2057c0128019004e03ac04187811f5a092c19b8f5b0532206413c4013805e35846b1800d17c200246b284830a1a41246ad8407000630fc01b81b5000201a40598071191603647fc86b50d7a1bf43a48747258235749cc83b30026021c5e481771a1e14f466d408784fe0c5c12b8eeb1a9d01c60068be10012359495b81771a1e05fc286816301ca120c8248d5b036a000403480b3005e35846b1803b00e21e0412b866d1eb629d2038c407000630fc01b839307460ecc6ae806d8e861d94656406b9ade2fd2004c02f1ac200345f08d630866000c61f85370112022c0bb8d0f033601ac05f81c50dca3a6c3b892c5191606c407280091ab611540e9806d00d2000405980870891002605f85370336071437287710d721b840348433000630fc00084071ff2001c004806d00e20882045c00d17c2000c8d08f8c811300345f0802f1ac2358c29b8469000630fc0b28f8d08aa356c01b84070112124c3b28743077102260178d611ac600345f0816508663e3422a8d5b080e000c61f80371d5a14dc234813f0116022405f80c11a1e354408f826704de322c6a78d4509aa07b44ce84b30eed00be01780031cd1021e13f803b251a00ac12681e918f2353c123923103f901ae29c8393073a0e8c6ad8d5d07fa134c048402f800200345f0802f1aca114c23c8d6325624124707844702ee356c6ae83931a1e0ff42f4402f88a601a428681b514860bf4013801d0ae239e40438d6f1f6900360018c3f00d600bc0068d0f016e05b40d38d65017633840828c8b0f6a14d417441058a1a0be495b40bb801a343c0d38d65000630fc0b680111ac6070c0dc80bb0d72041205dc6e50285003600683a31c0e00340d1848100d6358c0018c3f1ac200440b58ce1023e322c71380bb1aca3f1c28682ed1c4102ee05d846909aa04320d1c001274900366b180031aba068c6ad90ad1ac2100400641a39aba358c0d1811f1916000c61f83fd0252003470d8d648347000c1fc800d215a1342094d2c51c5e2942006cd5d1ac6000c61f8d61002202ec0b2816b19c2047c645800d05fe359429b8128801b135c2338003187e000429a81291aca14341778553179209fc00681a30cca0c8c6ac412988ce069409441a7800630fc6b180b7033605b429c8011038a42b43728d5b0e9a29440d3406d8a6e357c2408d5d09a6139a008cd610176000c61f802f00da1a8c3a683b11ace0dcc020837d01b6338403280d9191600440008057023e0fe421384171a1e358c6ae853d1ea6119c1f18199033616246ac8f5b1ac90ec61b980011c290e867348e0e83a710040e98d5c86fb358405d80030f8630fa1b9cd61000630fc0178d5b221e1a8c35c837d080e358c1b980f486fb35846ad8003065230fa1b9c003187e03643294329a21e1a8c35c80bb1ff20044362432588a20aaa086c05b000630fc00080d9034a3a64930827f0d82043435090ab1a1d0be69c9816285e7000c61f80d902da00bc35f87a4846710cc22884530466356c5f086a30d4a1a8402d80b71d361b9c17c8ce11fd20bca17cc003187e137424780db127e14748de88e50ca50bce17981b50a1a39aa17ac7a519150bce6ae8053000630fc0008d651a52066c0188ef324c209fc64581b11d410aae23c80010856129a082c003187e059c06d8ff9020908ce0018c3f08a642ac5f0414380023a8423c8003187e1b3c0a182331aa23c3414c86d48467000c61f80db032a1b3c0a284fd00023a840fe8d69017a05a40e28d59053e0aac6b182331aba0e8c20c8e391fea15ac1be4233832a0174029847504650aae29a84790a7214cc6b241fd85360a9c6a881691ab1070e0df800309ba04f20d3cfe91ab905a605e8f1c8253036484b4105a15a356a071ca5123fa3fe2070c0d9216100c626984d90ca6358a001c0e11aba00c4098800302521324311862b277a1dea070c0311ab604c46b180ff000614d41fe84c901c6046464584d71dbe1dbc3a48e9508e64af44728d65098e357a025cba7127d00c60188e0d1ac100c60188d5d0262358c2008467091e000c29a8409047a139c21483c50ede359c3a48615257a0f9c6a88d5f0b1207f448d81290a5100c60988d630736105c08c8c8b009610446b080310479035e22a83cf092502e620b8f4881571b8415581c880e309fc059406f8e923a541f080110211012e26a8f471ac9000e0018001038500c600084071ab6012c02b40038262358c03784231aba1024037800308463572001c0711ab60fe40988d63006235843b9874f0e82139c29e800280e310a4037c1311ac600c46b0806f1aba10c41e581290232343c645853d09ae2da2037c13100de198420b922a80df03e40808d67015601bc1f483cb0cd23d7c5d489d680df03fc6b380ab0262358c0188d61082e3f240948d0f0a7a4bec1f58b97169e39bc31184591c72))) (q (q (ReplayFast.packedGroup 6 0xc61f8e0d1ab600dc00380091abe004467080db02ce13fc00f80f480230034003819b000630fc0188535214e2f8400880bd1aa2427c138801280230034329800d0062155429a8011000630fc7068d5b006e00246af800708de066c030800101b21ed43de8e9902ca2f8426c8d5d1e86009c00e83a50d563ee40414031801a00440048d5f000630fc003846f0336018400084ab08f6357402980850d5a3a6c092803105e9004e0bf8eac801b358c7068d5b0012357c0018c3f000e00ec6708065001a01b400984fd226e058c11e840b1ace0ce40df90d9032101960048d5f1c1a356c003839707f210742f48d5c8027001c6b1853900ca1dbc04383f90026139a043cd63000630fc0048d5f000e38346ad803b19c211bc1cb800d00da147c3c1875b086d01b60d885190012134c7ee8d5d08f63d0c1fa83a51fca144417140658012357c7068d5b000e11bc1cb873d086d00ee06d816709fe3fe400fd0a91491004600380010022004c00a92ff1ab900560188006802710742158d5d09a6358a008c0091abe38346ad8397000e00441fc841d085635742f48d628023004464580131aa209fc7068d5b000630fc00a80db19c201940d88f231aba08f41fe806c802b004464580131aa2385c6a28095011e38346ad8007033600246af8003187e000400f8d4f05160a340f68d591ad200543af872f0dce01940318535178e071200fc0111916004c6a8827f1c1a356c0038003187e019c00f8d69052635640db8f231aba00ec071806d824a358a01dc003187e05940b6935317c1007e0048d5f000e11bc0018c3f01261cbc0d8853519c2059c510401380020a1414082871ab2353c6b480670ebd00467068d5b000e0bcc5f08c77000630fc06c80091abe11bc1fc841d00263572003c0091abe3594003846d08ca35746b080892576356a006c003037e04f2003c00d1aca001c00880871ac100460088e0d1ab500460088d69001a358c00383f907fa102c6ae8d991acd001e0088d6900da35640068d65037e000c0008091000e007c145803b1cb1001e6b2804f000e014c6458d5d0172022c6ad40919aca00340df8003017e02dc05e8d6117c235440318093007706e409e401f9aca00446b4848b00da35640cc800d1ac600246af8061000630fc00086ad1de61d643a186a10dc202445f080630076007c0b38ce1036a02cc14d8d5106d2072429a853d00ae358470284251aba4ad46ad401f833200246af80610eb21b8435687431e2a05a479f85351aa235843978425003e356a048c003058d00460488be10022000c61f80b70112356c0368d59052606646b280091abe018495d8d5d00a612fc77940918112356c0068d65000202441fc80871ac211f43df8a2f08ae02ea048c0891ab601b46ac8293001a358c6b280010172357402980911ac211f43df8a2f08ae109405dc33f0a9e1292048c1990012357c0308001017e14f49868f150ed2059406b8f9c811700246af8397000630fc01b83b30e7e1d1439e86bb086e03d427e816502ce44dc6704089801a000c910401f8012357c1cb801e80db000c61f8d65000201b46b48dfb1eb62f8403287bd01b63382036c003187e02246ad80371aca06ec000806d08fa3fdc6a781bf051a022c790806500c633840c487cf17c21f1425a408b8012357c6a78d5b1aa2022c7518d451fc21c1c365868e811735443058d6681133834036c01117c200346b18d611aca000c61f80891aba022c6ad806d2569022e6b080011aca00445f080631eb635a43048d670852011a044c00100c63d6c6b481bb090e02cc14c865a810f358c1fc84070802356c7a48d5c801b35940068087008f004402340879aca003400080e88023000c61f816d0021021605b804798ee2f8200fc003076e30fa006c427001a356c1fc8d5d0012357c0018c3f006e11b4827400d8842121c1f783a5000644142674009801a2f840238d0f000630fc0b68011001208cc155400d801a35740d58008801b011c687808508a635840018c3f001a356c00f8ce100ba065404580910112021c034800104fe02cc0dd8d5905260a2c1428d691aa2179c1338d2d04b902460018c3f008e343c00f8ce1032a01740448087010a114c6b0800d1ab601a4000907d03160ce4045827f016606ec6ac8293051635a42f38dfe81170fec233839500a602fc01b8c86803f0224004801f02fe19942a582e8803f021c0008069011206d4059850d21f22f2400c808306ba007a044c08508a635840068d5b07f6119c0238d0f017e359429d84930eca1d340444087810a114c6b0800d1ab60fec23380471a1e02fc0018c3f090610e46b2808b033614ec0e2849302ca059c3b08ce108e644dc6454085808e343c0438d61017e02142418d650116066c29d81c502ca3e32042c08500123e34946833f0122152c3324091a51a3e34042804700060ba41c84085808e343c0438d61017e00046b2819b0a76022c0e28165010a0074223800d0006231a045c009011606ac6ae408b801a356c372874d1aca02260188772810f0aac004407189fa113a023c1370011004e85884d90d921d4c7aa400d8012000c61f800d17c2004c008816d005f04dc6874013864a0022006c0470002002421380568013000c0068be100e200246ad845507410026045816500e20e8c240800919c2004c6b281a10006) (ReplayFast.packedGroup 6 0x1384139820503d22e2a13ac4dd16e22d0468a89e084e713843198d2b028909c6138827316a109c627284e1047a13ec138427389ba3f34226427196e213845c5426f897612e46dc81e884cf191419b91b306b646c48bb81b50eea19e212ececd01e9095e15788f8849b167c7a39186848f4c547728092848b218405c423f9d9603d2119c0f10355059e89881671d99088e24884df0a7d038e0a7892d206a1bfc0718cbe844330542a0421f8c3207f624c864c839b18d472687b32306073432641ed9c9a1ecc16c8619207907a62b0811683cf13d490341dd840a03c40e9d0a1022d073e2b2932682a70ce425b8f75109e054c0e7839d23e2131473041cf918a09d20e4ce1509a107160d28c4682af1a140ab403ba6ae00ea0e1c603054506de3198da8836343cc6b841ad8796348a090c33f0241034e19c8bc4801b034c006419d833a4bd20d5d3791a4d069e9bc83e8834b17ec10f41a397f62f220d0c56911e9060602181808333188c1c3409b848a026a0cad2911b11064e2e68a5e832333243cf418f88fe079a05cc0b902ee469c15e83d112b902e615e80b90f26257205cc8d102ee0814499818f0c7a0af40c889610d1a13e42bd895d12463a1413980b908c106460c8894123061c3439987130f220b0c0bb81930626255a0c9c1c10e1e0dc41a191550a32184c2a14191862205da0c7c177061613cc0bbc17712b9062e5de8ef51b0505ee11e82c50c660f446938d2f0f4505de4b387ef057a24cc4918c751a2a1e4c69384dd040a49aa0bac9cd01a22c620b6d0f502b9058e2798e6882af0cec1a88516828b265c71980d7946e00be52a816f005e295c4cb85632242190c41985f902ae31e4015923b1a4d00be2c3802f14aa28dc0a283d101ad05160b18a1b12760abc0a286ef1405058e52a8a37132e20cc0b1416981a236820b1c0d11b4205ba017ca55079629540178a5b132e33240b78047041a13c42b78a36828b051450d415f8d0218f4621402fa4122952001c5f90c86000c01741578bf2433a0a3c4b7118e208c357817b25ad05165ea80f48287159400e83d7223e327407690050a5a02c4223413d887a0c02086ce4b247100ee01d84bc81ef3f248d488c681eb2b4c07a80e924122b62074c0f701d2283a07bc10d01ee2b62086ca0f0932043455e8ac70c6619343d8870d05be08143c98ad2821b03c407a861f157903a607489528217315c32c8c6a81eb2b4c07b8ad901ea04161028caa81eb2ad44a980f715b2173c07a810515aa18c432587b70df209044d989531c660abc555410581ee2b6455a89530b9e03d432887b10e1a283c07b8ad915a6158c652820510ba0b7c0788abd1a4e26ca07bc0f720da2aaa07bc36715a61a0455e83d109e6134407f8d150682199207acad309ba26cc68a8abc81d319240748ad514d2158c2e580eb96763292074cad315b2171c534858715ae2cec69a400998924b8479a82d4800f22bc61385270d06205407481dd02ea4b5428a8623000e2e8400440e98a4e20549888a630d0603a407581ad19b2188c28940eb8a4e309c341815701d6188c28892d501ea155c9808e9f06ba19f46b787ea81eb04b440a40eb902a04b45df40e98a4e20543418c6522ee3f3c7e140e58992134431584b906622e5a071c66b0bd903661e58d2e81830f2c06040d7985e05ba064c68520c903062e98f5e817f174407b40bb8d86084205ccea31f11025626c8750812304540b78b1f1d762b82047d2670afd022e67f89c31a4102261658ae6810f159c2c140859cf63bd4878406d869e418a032d32707a24de4182402f8d0a17e41ab8b610c8600ba023cbaf022d00ee2b28291041608349ac8445005500e68b1808322ce098a01bc63307a234bc0e38da9091e10cc722403184360002017c5631b062fbc98e8dfd25e640145ce87e0803f0cec41489c6802b0cfc040818f0639004e31880c90b25004600885e107f217642c385b704220ae4214842d0846004c6a48d791afa35ec01c83b4802700442f084290026137411c40118b6e00444fa82110572352c6c089bf062a0b8400a802f1256048c64f812f18a2161c3ce86c70d2a007c32687b713321be41038697047e0a3c111402f802216dc4fa89bf06e21cd43d9864d003f18cc4ee4015802a0dc439a87b30c9a18c44f8401585c236040978c510246327c7ca8bf718ee187c94640138b6e004415c80130bb200546c040138b6e004415c80131b0235fc27885e0802716dc4fa8011137e0ae418a80130bc2005609d8d968027430c1a184f1101e274c30f8bb9078a132408d837480230a5c4fa4009839e001e2938bbb054e43a2001c68521f5000600081a3000e000c2684007800e00ba000c0071a1e047c6ae80071a1e322c00084d7026e358a000c0091abe35741cc846d002200246af8d5d1916004c95e83f9073211b40018c3f01b2014c0038d0f00c20004930810b2162239499e819305c235946708d591e52351401a84350eba1a440f481ed1a9e3f645e68327057e0dec1bb837f0a5e057c0c2827c802700246af839908da4e0c3a54011a7061b02006c551248d001e003800d008d001e003800d1ac214ec05f80091abe11bc0018c3f07f200446ad8037072e1df2008c011082e3572008c3f90012357c1cc8007001a358429d80bf08de124c3b280150e9a1bb2006c00d0856)) (q (ReplayFast.packedGroup 6 0x36405c417182c612640be817902e24c9432686310ccd05c624c817083cf212c8c18834839320d4884885e82fb05e40be8e330391074e0d588548393072440f41cd840a074a0e4c163103620042b28ca50f621c3410291830ffd06ce0018d3482fb05f40bc418782de4424431417d82fa38cc3ff417d8f621c84884895f1c6620120bcc80902fa1ec43908179063a306443d41858e363f8a0bec16302f21264326863310d905e64158809108a058c08a805910ea05e40e68723063a3684435417982c6017402f922d01a2214c0c3811682e7058c073817184e219420b1c17105ea058c404417182c61f8c0b8816302e6205c7d286dd0e722fe20b9c1850d0e058c0bc82f500b2017427c87e305720abc31e80071036140c55b881103ce02fc7a684a11016199c1ef8cf482e305e43e38163830a05e403081630d0205c40b987d50fb21f2c3e98df10efe1c9c8848fb90f9905ce0c281710d02058c17a817302fa229c4388fa503821b6c36b86dd1c9a3ae439c910910b6099c424903706da03c41a184f322aa3e2471a81c882fb0bd40b881850d0201840be887310da37c43bf87271f720c720bec2f502c605c40c281730d020174030817d113612c4283877f0e4e44247dc80f482fb01740308fa503821b5c36e8e570e7247ec282417380ba018402d882f1056051441681c109621dda0b8c1850d0218f40b1817900b20174030805b09d63ee4281851902e61dfc28287d5105e216c88482f90e4a03c436e8171037e05f20b9c1850d023ee40b1817905ea017436f8727063a05cc8848ba314da20920b9c05d00b61f340b88173037e03c40be41638366058c0c286811f72209a0d9c185042e080402e805b036607fc38941b3836640da10bc1850d02058c7dc839f108108060b1818502f21f343408fb882c705e410087cb05f203c40b18184840306141008007028a06cc17c42018402017402d8fa51f461b5c75c9109030a1a041cf8824840306140bc82f500ba016c3e8882b22121c940ffc6dd02e606ce0788162830f081472f41859042232c0c281870dae3ae417f886708ee22620c3c18505ea21fc0bc87df00ba016c0b98fa501e2205445c418582f21f7c17a887f00ba016c458818502e23e9445c81bf02e603c4341817c830b017403086d71cae0bf20bec76d09da497494c8a2f1c12156c72583a882f305e44108179113205e406888c082f30bd418091d30d4e016402e805f0c7a1a040d9918d02f205f48aa9187092e0614678818706ca08ec6658a3d00ba017c52c8cef0a76205a0c3c36302fd06162f3821682ff016405980c3147905f60bc81b30d4e1a0431e805d00be05f40bf8e5b030a061c1888ce6830b017c02e8ce9147a178c0c282b7199633941b48808830f092451e93ad23e2199422a8187099d05fe02e805f02f21a9c0d9817d147a05fc1158cef0cea33cc0dd918d0c7a016429981ff075601dc05982990c1a33920ffc96300ba017c31681ff05d6339a0ffc05f00ba33cc9b085f719be17543338f570b1e33aa0bfc1b30d4e05e40be867500be017467985ed00ba017c2b585730cce3d5c675858f24ae337a0bed18d0d0218f410b85e71cb606ec28492ea82f306cc340863d0d4e05e410b85e7230e396c24492ea82f306cc0bf86810c7a19940be817905d20c9411b417f8d0205fc33241b3864e07fc0d99285242907fe19386a70d0218f402e806100be33b410b829f04be018402e805f19da1a9c1938e4903e6337410081ff1bfa338c340863d042e0bc433a8c0d1a16061415b8cd719ee08d467d83311a1214e43fa43318cce1a0431e805d00c2153432c8d030b1a3432193c6a705e21a0431e805d00c2017c72d832719da34046fe82171506179467181f3030a0adc66e8cd719ee08d41b487ec864f4554285921485e31a0431e806100b6017c5f483a9042e0bc48aa8e5b0a16179422d42f18d0218f402d806100be2fa410b83a91c924bac0ff848918264c7c5ff854d05e2302c15c8bc109b22fcc6c787f2864b016c02f831117cd0c8e449825305a60cbc1af806a863b214c884882a86272e8c4124301a2921a1c37442fd85fa141a17fd10910790bf625888a485f3227c88442f5a0da38cc41042f384a62f7433585ee8243189c25d84b709720a8c1a9812100550b8e7d082e31be10bbe6f990cb16221e62171c13f0866368a0ecc33f03b2325c2dd415382a6231a16acfa50f95097612e8144858f240c57981c116a5084e1518212857f317c50a427d9df609f2155c2df02dd0a8e014857305450a9e033828e83ef084c0fb82a384a20a3a14bc02b23a24cb2149c06911410a3e2f68bab0be10a3616c814481d3035c76580e8851712148e0428597262d7c06889f88083134402087a0850315ac2cf8e0f0bd501b6781806c84f3137c2a242158892085213ad0111c3d09c626e827104e609e427186c30502084413a89d6850307a42668611057909e626e827903d22dc213cc27304f20cec13884dd042209d45a0427f9e061eaa13cce8504e109d668a8cc3007109ce13988a304e609c408a8c650c8a1a0c26e85030a562d045dc81e3059a02cc1b082251839078e0f1849f0ed909ce27184dd04e609d415e427384e204ac1394275962e34544e5427396ae225c0d689d6807348a402283d102023f2401c427189ba039c13880f104ea) (ReplayFast.packedGroup 6 0x46465484d7021e065c03780aa805b348429e8d81180a316408390ab0d4a1b9c157808c802f004c00680cf1b66119c02980cb1a4203346c080b518ee30140928131195231640cb80171b7605b485583690d3e36743ac8675050e36f200bc1970a760252006cc77180a015c78c803d1b4a31640068dbb002e36ac07086a3005a36dc09b90ab1a4100b61ca83fd025217a4654811f1a41005e0068dbb00ae00f400c8f1918ee00b400b8da518b236dc6028059023e32a496286c10eb61adc7a28cff0352057471384fd1b5e0e5c237843680b331646db8c051a42066c29c90a6805b015c01e8c591e32007463b8137020e05cc1f7401780ae007402c83ee801b015c00e800d1e8e36aa006cc771e32015c00c801d007a005c00681791b6646e46db8137256649bc0c49035036a39e4286845e802f31646d28c0502ca041c0b58137023e06bc67f8db71952057487c84fd1b5e3d1c6d583fd09ae384a006c057003a01cc00683ef1b55003602b8f191b4a00b400c8017003631dc602839502f236cc0068d21016e036c67f81b502ba43e427e8daf08da289c21b40db98ee301402b801b002e00f462c81791b66003469080db0f79003609b8bb9001901ce243847d1b5605e46d9405980ae00f478c8c7700b2062409b84d080b305940588057007a316478c8da5005a005c63b8c0502e636ac0bc8db300b236ec07086a300e503863a68e9b14a236dc09280e1195105e678c8da500ae00f462c8c77180a0fec194417388c63694602848108f636bc6d98397218a443a0b8c27d1d1105b663b8131180a400c85d8c5882c715fc1de85de81f70ac481f40df970e2474570929d16e9020e297934d0cf901860a292370519017e73d8f510429017610d89ac80b7449408b405988fa3642021c351067a1a14184825322062cac03a832f036a35ba013cd6f0ce206f2009c04302c6004c3d8802703fa18cc44e4043808605cc0b180130f62009c0fe86310cce15ac31780591b061c24128805b0ba6165489d808f164a22fc69e405b82c6004c3d8802703fa220c0b9816300261ec40b8802703fa18c433385f90c661ccc02d86410686399c3f9405b82c6009c00987b10932194427281fd0c66226a021c16300261ec4013806103f9009e00987b102e6058c01380430c6a19342de85bf0cce15ac02d8d8d011e062a02dc1630086004c3d886350c9a16fc333802702e62ef440d40438fce058c00987b11766199c0138173177a4c3c400402780261ec40b18027108218d481e87e8804f004c3d8871902e6058c0b880270c6a432c32682190b7a297c2df8666804f004c3d88163004e05f43264027904a017c02e8e5f040a058c6c6884a8027016c0b98043183205cc013820500b6010c22584bd0026058c324805901060984589807b02f20a8c326864f09ba2ef41e48524810701fc0b940438e4205c402e804301060c4c41340838086009c10280130e42058c88488410c6a19346c681c88087004c390816303fa18cc416910910ad009e0098163004e05cc02d870d0106010c412821703cd010e386804302e6016c00981630c6a460c32685bd106a159401d928b06a5010e06f80430106016c386817300b236840f340df8086020c0b9805b0e1a48b40f3408380b630640b940438026058c013c0270e421c340b8805d00862e8c8848824804f009c0fe405b80b6206a030c6331021016e0b981630aca329410280130e1a058c3ff918305b2087c4004043904e460c42040278e421c3402e805f0c320c7c16c88268027009c02180130ef21b640b9817106ce058c0aa80d705aa2c4c41682e3105d010e01380130e4205cc0b8816300b2017402f882717460c7c41282c10c8a07242b28ca5223e18b41058df4804f1ffc009c7212212004c402802700261c840b98043040a07241e880ec80871c84884870d05be03c40e981c8804f004c390910910a9004e0b6880d02da004c01383d10421009e3868013040a0b7c07882d90c3a05b446388130ef201740308506802705cc386801307a603b48a7804308821de401340438e1a0f4c8a7877908be010c463802780ba018428388aa80270164386822902e6004c0148027097248a4867843f0ae20efc1d68bad08b216ac20c8cbc802705b411580132142206a009c01300b205cc12c8b9680270b0c30d816302e6016402d8083002628f406f86ff0056329411b408382e6016402e806100be33b42f880df0dfd004e0b9805908761154076884b002600ac07d80df01063a04051817e80b70b0c30d80592142016c11a8455195e08de009884a846b018402f8d4705ae311202dc05b00be2f7c16b800a8027058c24c817300b200943798573069a2d6c10c86670bea004a115c16d02e2058c38683670c920b6c07890a1002108a631582c105b603c4669841b23a105b60b887bb0e761c340b9805904a608a4496889102e60cdc23b8171042e094c10282df05b203c416088931f5a17f41a1836d037e3f4c0b6422982e61c344478217897a081416f82d901e20b040d58187807616720b9c1730f621c840c388bd02e61ec436c8171103e0cdc74288b71f4a1f74068889484030b2c8d881490666198c72585c083ff158c32280b10c0a08a4307913f0ba61a220bcc1ff02c505c60b1817102f207fe31a817d8c66211a0bcc16302fa40f432687f90b92)))) (q (q (q (ReplayFast.packedGroup 6 0x43e1028792820f133c9398b9a818f031c2bb8ca4820b081476740db943e27ea055c9ff0436291a043c3c3010d012602491b4813b12e4394408f811e3bd203bc0770ac6191c165862d013a4dbc05b871a813b01dc2b18ca5013a3e6c03b85630c8e0b2c3168c49194a0d6c0ff82011dee3e9c93a81a5015617e461d8e510de102762b18647059618b404e835b03fe3e9c10040b78416346a03bc0b70ac6008c3d8870d194a081403b80db05be03c4082810f0089041601187b10e1a041206dc0b700461ec43868563194a081476580db26ae219206dc563194a082c10280b700461ec4386810680ef158c6528205016e008c3d8870d00ee082c068812526ae048406d412580ee03442b18ca5016e008c3d8870d040a047e7658ac0820f1c6c06dc5630c8e321406d862c80ef043c083937900ed043e7cd8563194a191c2068e2718c101de7cd80b700461ec43868563194a0814323810707a239ec6498f5101b647a40159101044e0f443238c931cf6458c03b8563264e133c6da8e4514ce44b423f8cc10955041e05b80230f621c342b18ca5020b0814070cecb135d036e31582c105ba133a05bcf9b016d02fe1e88b2c816f02dc2b18ca50c8e008c3dc8791017e05140f090251322082c29f851902de225c6c58c3b0e364cd205fc647015605ba05bd379016e1a0c0f1826c816f158c6528647028a02dc05ac993006e02d205bd3790ac63294135816e816b324c4ca409d8bf2158c165835b03323f8a011c1fd0932194413886330c3218bc0118683013a4c94260834306b602ac57b8ac912f21994733869d07ed02ae260838d0ad6001c6c180ab1d0a38f476a40ab8bf222240c982f71a79027624c865103fa2dbc1c784dd0c6218cc4ef826f26422cfa011c1fd0932194413886310c66008c5b7838f0b86011c4ef826b167d008e24c865104e2137432493250bf217cc011809d266e2ee41288010813b2fc40fe40238932194413884dd03fa18bc0f480c10046362a04ac20d2242045a049c21104c1004e00982e4811b004c04e408b9d72395c0a08ab11f5101be38d8cd50995016662588c680a7014c02c8a6d15250166029802d07f225dc31e82e10d1a176c4f3825b1701014e4bb86810c7a00b41fc84f914da1a3405f89130bae014c02c806f002e022c493802d231627a2045c97700de29b44d3406f94da13e40378d1514fd01be27c806f1a2a2bb2037c68114da13e405f85d7005a01bc0458d151691022e1ef806c80df34544b5406d84360abc6aa4059805a25d457a8a8716ca0abc10d89db17aa355c6aa8b67158a0ff4551857b1aa5014e340863d12ee3b946c28c3304ea1db40499314807b0abc49c402f982201b2016c03d00b238cc029802d005e2c3c08b833708d608341058cb4805f00b419b8e3301a200bc89d846b02d20454322835b2362016e8148088805f00b44428169164d00b6719802f005a016c442817b156500b6017802d161e045c102808b00fa023438a87bb207a193c037897a811b460c43e407d83fa1ec43868ecb1575016e03e80d900b60e0489d85d317d501f607382730ca21ec4386807d0c320e0416c82051761022e7cd838080fb0414045405b8c9a1ec4386804726ae081416f83cb01e20642016c02d005e0d2c0aa807d00b608141a5808b26ae06b2045c0e70c9a1ec43868ecb159d016e341804700b6045c31486210ace1e6c9058ca680fb2acc0bb82c50b9640f484987b101e21c340e682d880e71a0c08a864518ca0d6c1658c67207202246fc85ad0569014e01e80591c660af40298155168e22b40c14053857a38cc0178afd168e2d8c039833716ee22b435984e10f621ee43dd870d0f221cec03e8c3515260d6c60c91b10596319c145824b00a501f65bb890b0382449a039cb77159a2d8c27092ad01e2187c5a3406f89c225d2021c3510086299202cc02d165200f402c806f1706082c1068b4d09e215ba037c1cb1705005600a869d181d01660168b8680a7489c0a7807c807b00b44f6803d138a279c0298017124e273c89d89e917661edc4f586f9008e081412040538932039c2df8d2f13d20f1c6b5403d805e00b44e289e713da00f402980e70b9616fc001897e80a7269c9a486cd040a03c430f8116807b257c4f689b112ca00f45f68558807b0d2c0fe87b10e1a3b2c1028117008e016c8a2879a805f00b45148a35007a294c49c802f241e2382017ca19055e014c01783790d0640f43dd873b06e206fc7934053838241cc39a87b31766293489d8a4e807b1a147188994806725945e8830f03ca0e2c5f68532805b00b415e8b0f110a0f444e2916f0e3613cc264402d805a4824526402d89de41dc9048681115a25f457e89e7168e0abc70193630cca242c0788337159a060c8c78590802f47e44de400d822e0f543c48ca4800b31dc00680a1014a02d406780cd019636cc6c08017005a04c408c80131a4232a40cb804f1b6e14f4602803302ca022c2c08e2709fa36bc23280050dc63bcc156908c800b1d6c3508437000a2e92019c1971ea600cc76e8da4805b003400b80cb1a42033c63b8c052006316408390ab0d461ae401687db195100b66028c5921561a943738db3024a36dc29e8f3f033636ec7a48e271b4a101c53c40179b5600340678db308ce032c69080cd1b0202d463b80171b6e14f420080b9005a) (ReplayFast.packedGroup 6 0x2d4644823d1226135c03640b5a2aa046c7ac81b91cd24a6490c409b857a0abc5ea8a0b013605ba054d06d012502660688117041a082c04a856724a1025e9a481dd0d99024e04b89cb057a025c049809914fa008c3d8870d162e06ac078810f055502660b780e726921b346888b16812f0af404b85650132024c03b85df0151025e04980990aca4d5c04ac0950c8a329403b820b0bbe025a054d327138102662b2809915364c9c53b4099813202e4049930f0f761cec58885cb0aca32941029349131e026c505409982ee024c04c85650b9602a40758a168153000c049409ba6ae05a45124099800629ba049ca310126026447e40658bbe0192049c093057a2ce42b2809b1662001c594823d0962022c3858ecb26462c6204dc2bd16721594049831702ca222c4e6809b1632448409e409b81362ba44e681c1057a024c594865f01e206ac58c40939572024c4e6409b9c66273204cc1750579024e44582bd167205a458c408f8c72399c7328e5c810b000c3248c19002101ee4cd898d0436247a034c5650c9234d42ef808e80cf019c03485f080eb0b442cd406b86720064001922d1626094c031827b08d62d5487a803f03ee038c14b40638672018c03a807b0646053c0a5806a810702040ea406180461ec43868117040a0382024c77911be2834519929d146900be09d80048057047c0b7402782d2061a00cc0030229004e12a8a74801f1a1471889f4800738cc00980270f26000c0098027253600640228049098600e2001c013004e006432493570006003c83c86011176407c480862b0d160124267400f805602641a88019001e1a140178bfc8057004c0d980130aca000c01380930032081432493270bbe2a3430f80f10c2230ac03082df0169009e00c8013001e1a1408b80270056275c2b2852d17ca0924714819f193900ae009807706aa259401381170032003c342802b11f6050c042402ba0f20d5405482a51cf6326431591932491009e34280190132009c8e08bb706a2470c00781d71c6a0aea013c013022e006434283510cf2470c9b48335001e19240d18e3b140e38fc31582d3000601347af8e7b0a92177a00cc0130d0a18940418117004e0cd41a88e3b0136221c00c80fa804f009c322862303be00ac00d801d0ab900ae0098083022e1884007802b1cf63bd4147409b9dea390a041c0270026190c3108649010615f430885de81070f4400940278026190c0158d35001e020c3f28e7b193a188c990809b002600ac00780830c8634d43f292af004e35dc33880cd02760e2204dc0130c8600ac69a8027001e020c3f292af1aee39ec64e860126ae03147279274804f004c321802b001e34d404187e5255e07440158013001e020c3218d350fca4abc78180a10cde19c494d8f5102c24d5c1c48027024e046c85240938b7a0f946474083802600ac32186250d0a0cd41a88e3b1a6a3d4444380fa80571914138862100263654041401f8cf6122c33c4013a536004c01580930c220d540078559061e007c13f40938056008c3d89197006b0984102870d14723b2c55f402b9c66024c342800f0026465c01580351ada32cc719864925f6187c32680f10f6245b44cc405fa6922a0201ac0130c2202ec130402b9c6627ca009ce33232e04a43248525025a32cc32687b10e1a004c4cc868522ca03c41a44013933204a415e85c5025a003c15e812900561a14974894913de2b747d78012805725244f792e90252314c007812d057a017c0158013133100ae34283510da604d483140139966192c3d787170f621de4386802b0222459401a82d713e626d407783f101360ebc4d488db1256279c4f880f3235e086c1038491081e0f6c009405f801e04b40948cb325d2314c32587b90f22123c2a381bf019214fc28c87b10ef21c34342805f0cf619f43118c7f25a604dc52688e3235e291209bc21122ca03c42658cc51255017e007812d025232cc62981bf0192192c3d887210e1a0af41a1805f136a059c46d412da5d212641878004825338cc094835125d22ccc4f941298d0a190c33c85f91c6227ca02fca05149a238c0a28a1109ca0b240a091130c95003e719800e80570984102812c801f017c94d81290a32465c0038b2f001e04dc078861f00550446765907b14d500ae65d82bd0e3a27ba007d29b232e017c597843d0c8a0d5483c903b096e301c007830f17722e5c20d802b166a15d2007c4b70c8a305c3008ae5001e0444167830c826f32ec09b91650e2a1eec326864f01ce137453d41379976051438e816f057a0f140a34129a32e1a140948137029a028458d805f025204dc0aa814d165e076c0508803067a0acc03a827d03b105360aa88030d0a4a5c981867d0c4605346b7415588863ecc395413780be1a140949197026e19ec1ac8b1b04c238cc3c241379c6604a402f862310f2024a096ca3920f62a02094ce3300be27ca070c0e11321035603b85de810705bc83d89aa80bf40ec25b86490d0a3f5c6558e01232e04a42bd88c71f9204cc09680f921ae017c1ac835517963f0c339873080bf15ec4638e33096e001c3428083071203548ce900724ea177c99b805e825338cc0d386851956380409484b71cf63d4402f8d311a2504a63428cab1c023f5c7199195096e3d7c8da8f511dea4abc3378fc302b6028478c4125847e051206dc0db1261)) (q (ReplayFast.packedGroup 6 0x3449168117040a0332069c0a90b9601f400b803d001a08140698635269210bc4ca8219043603440c98a4e81a700f44d380d114fd01f600b80bb12fa004454980a9261e1eec39d87af0e2e1ec4390863501762bf403e8acd04120bba03ec03d00d602a200bc03d0176005c05480230f761cec3d8870d00fa2bf44be8a4d055e0dac1a18c4d159a3b2c1028015168d01f601e8017245a01f2066c0bb14323b2c554407d807a034451a80a9022e081401187b10e1a0b6430c807c802f02a401187bb0e761ec438680bb002e00444de892720e60dac1a189cf019a00f40df899526ae0b6476582c113620ce4195825901fa034c1078858819b081406640a981522d32062c6f7238102a60548b82802b00540c640a9807a03444f640538052096464e403d80a602a4459803d170e004c5a640a9807a02a406280e126f245bc38d890881c30314130820b007a2234276806e818b273c01e83d10f26347c59640a9915a00f45a380131701014e029803c811f36340f48e73214100f604780e1018a00f455480c5005a038c5808afd137a02a457640e3818a286427285c90f922bf44de80f103562bb201ec08f01c62384520802d0922137c01e829c81c7038404780e311e20b1401680e7122213942e487c9226a03c410282612142242a073c0e1011e038c047802d0922234c157890b01c223c407383ff121d039e46986810c7a0fe43eb80c5121a2f544748311120a19dc1ef8d7b048e369a071c1c1005a124407980e301ce0a742a382af0f1a1c344a8897d124e3b3407881ab12d5039e24884dd09be3e242de897503822fe415787370e721a643c88617240a150a071cb8315a227b45a68233038216441578980811f2ddc0a280c501c203d457d808f152200b44f283f90dde22a45be80950aca2dea047c345005a03ac5be897b055e023c7a0810516f103860708b77115227945a28da116f5038606280e701c21a047dc89bc81c3039c01683f901c60384086858701de176c8f240ef81c603840738111038203bc3869183040a046c3c98b4a8237038c07080e702220704077870d2306081407684bd07a2273a088c831149a05bc51a8169132904360868a4d149e0ffc0b7410d838203bc3869183040a04345c28b7f097a1e4c4ea410d8abe2e045de89e681df1ccc3c6836d068600b48aa84910705038607180e1018a28045388a9112862fe4399870d152a044454940e781c60384062810d01de039c5008a7115222fe43998a930e1a044610b89a681cf03bc0718111018a01d408d80e70289046e98787bb0e76031408d8bf91431046e2e580c5012e01d2088c10d01de03140718b0114a62df45fc873313da1c3410b8b82821b03140708115170d03be07180e1018a03bc50c8b0114e201d405cc0b9012d03be01680ef15222a5c07dc1c101e7124427284ac81df00b406280f301de01d45c140f394a6051431a85c90c9a07042488a8e81df00b44c080eb8b92025a071c0e1018a238447480e3122201d446980e78b96025a071c0e111d2234c48788e1018a23dc340890b07fe243404788d906860cdc28b40b7816e0612070c0e101c61bbc5be40e381c2038c1ad80e7038203ac5c38c4d13d903ae01684910c8a0d6c16580c51cb6455428c85430f2a1cec1b8801718ce3a0c044815f0b520432073c35b121e313446c40e386b6031457f8c4d1379038606280e11832039c0718afe81cf038460c8b7a81c70314139802d00461ee43c884910a8e070448740e1805a008c3dc8791018a26f44f28d4111b1033603b88ba819331e414940c5a0da02ee0018e3313d902e62e480d900d901d603a807f15dd01d6170807f15ee23e408a8635143a01d458184e10d66422c3d887b901e21de43c8861f044201b457e84b710f2146438e407585c201fc43b8013022900962b9802504b20b4403a826522e1006e2b98025003631e45ad8340802713b45dc8573004a006c3418ab703c62c346b78013016501fe05d85870c92176431a80bb018a02e432687b100fe20dc52280c90c3e03c4386863709e248a4737862b025e266460d8db70306138412e40c9948a161c0368cbd07be138c6d58ddf027213b45cf8d3680ff18d417081150176031405c864d0f621c849a486cd040a03244838d17159201fc4ee40c9818a02ec05c86cd01e2187c062864905c202ec05c86cd01e2334c2c3806d07e60f7c18a8daa818b098410280bb01724d2451c40bb817616f4170811512b6261205dc2e1022a18d432687b10e4202ec9a486cd040a098406289151a2e2b6c03f89f0818b0b8408a9349040a098436680f10c92190c30f85e1079902ee31a82e10c9a1eec39d8115017629741b58371068613045cf40bb855e24f205cc587130902d625b80b50596009c1d581590cd2165c66840b5916a45bc04d8567172d026e19b82cb0c8a307c8d840938bbe4c9a036c09b00d90056078801480db024c15e863d00da427437d865d07fe17442d78c9480db01b404982bd09e6272468a8b14815313cc68a406d80da026e377809280db0af4054806d016a345457182bd00da02d468a80b9055e29dc5ea80bb057a01b405c80b51a2a026c53b40bb81260af4340863d0b0e023c1a18b17155e2edc38840b589e6024a036c0a9136e268405480930b0e02e42eb82450572479410d80010cb2355c4c7808f0686) (ReplayFast.packedGroup 6 0x5c76588cf0442253a05cc07f09ca138403680ab806625a2027cc83009e045c102808f000a008c3d8870d1d962532027c6490066013a047c93d126a00cc02e8004810700cc64d407f80fe023c041805d8066192402e4083926a020c1308205011e01fc01187b10e1a0b7c078896d0fe24a64276826f1249023e4c187fb12de004c4c34083811e0cfc7428082811f1bdc041c9290fee260c03f814500461ec438680d1022e0814105820d024a0b7c07880aa81033b2c102808f022d01fe001808100fe1ff404181ad0009020e03f80d701722512040c07f124202e448f407f8c92260c4a3801112b248cc03f4067896e12e431382a7024101665eb8d86805b3f0c00b4015805a3202007cb59001e230c0098b92801f003c5c6801500ce34cc019806d00b2137c5b94059806601b403384910a8e1e3c4fa875517262dcc60b844108ee232429282a900b1005600a80bf002a005c5b9801b00da24640078b8d14c22c24461851b09be033494a87130f2a27d4114836f04a62e4a00ac017001e2e3456f8015123234cc019806d16e6137c3c591ae802b2b7c00b800f171a298458489f5002a081476587130f2202040b2850101fe22047e981bf01a5019e46180670cc627d45c98b5902a217fc30080ff0105019e0338664817f02fc5c940d389ba15045b940cd8f22088c5c640bf93ea230c5de806318320c2446481b115420c540188988817b018c22540bb813615e49b7864501360d6c1828088816b4dbc05a809a816f0cdc165820b049e4734614822c81571c6c08340a9a6de0b2c05b406f89d601bc18586871ae501f61cd8415049901be11c830a80cb2bdc57c8aeb0aca21bc4dd826b1da9017606a81a6809f001403b8064806f001c00b4033806613bc9b1812f061500ce30f80f1009e483c02e8033015202ac01b9237151201bc06c9092806f00cc02780a9241e187c02e80f1006e01be001806e806f02a431b8017015601f401980d9012e00dc4d240ab8152187c078804f241e017431b80170066051405d806f022a44ec1178037062a000405589368177000c054c07d133e02a403e89f481530f14907861f020201f4131843300ba13c42648627095e03c40278637002e00e476a89e3040a237416f870b1cae022c6f880f480fb18dc00b805d241e013c30f80f1078a4a4447f8cc91c6600cc03789191a66298432f8ade80df01d465d8a6b15322a2c50284e11085013e1e283850c4e013a033c33f13e90176907801a804b1acc72a82e2803718dc00b8033078a017400d800300324a440128fb902d22ef41798075142610cc54c81b7151500961e280330036006494880670cc6009447f40678066006c00c84f1078a1324311862b176e3ab422f819506be19e433d85e71c960cca02ec3c509d2367c742868305da0cdc0c0401b8c6e0f14033929109e203945dc8335066e006c2fc89f5119200cc1178315125e017400040678c6e0f14278861f099248a401c862b183627d2027c12b00ce004a019c03319720f148dd8ead009e187c1e2803308b210ec65c84f10992189c03386230c5601e409781191aea0c1a019c61f01f20f1427884c90c4e013c03381010c4618ac5d691bb093a00cc8d58453181100ce019804f0c3e03e408083c509e2132431380670c4618ac5d681f314ea07c424a849d1ade044c6ba830c8067013c1e2845f093a187c07c84f10992189c03381010c4618ac5d68bb5224a00cc12a825103f2452c5f6811300220c443d34033975a29d41018225068e00cc7b48ca104ee0c44008404f809e13c491483c5176a46ec7569162809f013c1e284f1237600e45c984f120e9013e27883c525222ee49148bb50c3e13243158c1b237600e4313862301e2005c3248499004609c43d8870d009e089c6da8459091e126c12e81c702de3b34565404f8c3e13c40978d06800b013c01f801900fa083c004806d0b924d5c6fa8ec5007e37d4002857b00de04c4267407d8032013c0f980090ad200a4957807d017e0a3a03ec04f03ea192425b807d0b32177a01ccd15007102366398a9e809f002408b883b1a3a1612004c003009e2bdc001804f14e618d4036808d1606139432787b70eae01d408a80ff22c2005c0a988c7075e00248d68b04801315ac60b864300110236001804f14e601d437b8003009e29cc27b8074809f000c08a806d009e2814426808d0d062a2c27190950f621c344d48e031f723234102801304c102360278a0500da26a454c84e5011a01ac2e48a6b052a2a02046ca9901f623aa027c00300da01d431a8165015202ec1a289490c9e37dc17391570f621ebc3dd804f032e1c8438b873b25c6432c1b580dd050607bc14480bd0e021c0c3828e9b0da20674084808d07ba136a05dc0a9000601d4036894901fe18d432787bb0e761ec43868075017626d45088c35157d02ee035815313de277400b85c917b102a6001848d00e901f6001807d0c920c54002407d8b9201b201dc477007500f60e18d42805b0f0c1eb9248802f00b41fc8017007a01f48e9803d01fe005c27983d913cd01f600b803d234e0f4435389ce802f0334054803d00fa034408b80bb067e11ac00b8115005a0fe404a85790609033600b8b8080fb27ac00bc0a9002e01f40668943127203ac01640cd815201f400b80bb01a629c498787b10e1a02ec054803d137a))) (q (q (ReplayFast.packedGroup 6 0x44cf40618002309202fc00116b10176000937280b7000441f40538002292a026c0011509012600089d8808f000451f404580022d0a01cc00115e500be0008b528057000448140258002288a00dc001142900660008a08802700045614011800225ca007c00111cd001e0008007161638cc4fc40078002003c003801106b60b2c0068e83000a1914054805b001a001c05a8011800205bc55282c3000e001448e8011171e07045ba80090026005c28d8b5f0036011403680f120d209e2009c00116ea001448e8b8f1fae01b424884df053a0abc4c540118d06001c0008fb913f1001e0008367119a00440098b8f000e08144fc8b5f035a326a009c0010022001448e81c115c20d9c0b78b7500262c7c00c851916be011401980f100da3b348338278803300040b78005123a2b8400880130686191433f8019004700045af4019808a1e4c0d38039023a16840998302802700040e082c50e1e043c5af400780022b840b78ecb0e16395c002891d000e005c0a080df01223aec28c831a802300045c9400d800227e2004c001001d00160008284800712dc00b4001801a192400180230002191400280110aca329402e8e7b1dea324c14740058046000c32480110002004c004800d00ba23b40a140018046000c0098009001a19240028019000214c40a18010800300643248003062a0014011802b001a00442b2804701b20f2c11782051cf63bd4000807b01ee0a3a011c0090006003419f846b0046001400c83ba804700bc0048023001a000c19f846b004a004c07f83d8805f008c01586490bbe126401740258c92159404a402380120cfc006800308d600cc1dd4013801200340098c1900d5004e0098009000619246418010802700340048003005619240478005002201a40a4400980260034004856526ae013432480950009004e006804d00124d5c0d6800900260034026802b01b2008c3d8870d042e0092011c023151a1932012c04904c2081400480130056009400181ed0e6a014c04087150f76008c546903c80a703d45538bf911dd0126019802b0c92177c00681cf0013009400180090092008c3dd873b00a6241c0328bf916d1014e006804d0092192401580530066177401187b1004a000c0048c190f761cec02f849900da32f44a487b90f221edc3ab877900c22e241ef802f1bbd0186019806d00e646bc0308017160a0aa40a3407380da095c29184911b2639fc6ed4061a35e4a5417d801680bf2ab45698bf911e5014e02480230f621c34006804d1832014c0094049800601d4009802b004a006454e82610b8e0122004c04d001a001c02f8009003213a41308cb70425017e026800d1d0a0cdc34180030026008c3d880590e1a2db40f1805384c2333c55f4049840a017a01acc771c2e05c2009c03500461ec4386800d009a00ac32486451832004c9ab8565194a162c04a804f040a01240d691dd0249004e00680350006287441b80230f761cec01290731472004c5cf40358056006413090f3040a00943248003062a000406d82af147600d44fe404d8056003401286490b96000c00893570aca34d402782051ea201cc04b81ed0e6a26e44d188d70c8a01845fc8c9300a627443cb804d24b901ce324802b0006004400685651322013e0198092806b171c10d8ee9176500ae006802b006a00242b586430bf2256c0198d4d0c7616cc20a8fc9050100d6027802b00f201cc16580230f6200ac0068807059e0b34160862b266e1c241218077157e00d4390870d063e04fc51c81031d9a498c64840798c922cbc008407380e600ac3248003002101de134833f04c101ce006802b009e15ac323862d00461ec462484b900ce0d4c01a404f806600ac00686490bc20712015c077005500ee064888880570014060800c803300cc002400d8032003402780030c92004419f8e8517150066006804f1716003432480030022016400c86450d06001c632807316ae00cc01580b1031e14ac7b9801e8057001c0158c650d0602cc3c3829b054231dc79482768057029403c849f07d9003600c800d00fe081404180770056006401d8077001a01fc102804f00461ec438680030c920214074402b8032008c3d8870d056a00aa041c05d003101fe324808304c100360278019011201fc0068117107640ec063408985960d6c8c8832d029e28b404d80c480ff081401187b10e1a300c092404f8032008c3d8870d0c92013c03f807700ba045c102802b010b082c1659191066e02d468280ba80ff013c0018025160e006403f80230f761cec83981bf26ba2d5a03fc9170032008c3dd873b17f2000c583404f80061924008803b803201744eb4025804a021401d800500ba249201dc02500662492012c085009e01fc044803b002e00940558089009e023e60c80048113021402783370c92023c00282cb26e202a405b8d050c8a0d6c04c80b50111023e0198970810b25bc0278033001202144c3404f809e25bc027800312b202e4047895500fe1924019806d0012139424c8295002102e603f804f11aa023c4aa85350006256403a81c1128e008c3d887b90e1a1e44765820504c200cc036894922b1013e047807f009e02e405f806d000a008c3d887b90e1a1e4404088cf0006456c4a540bf8172023c027807f00660f2c06c81170ca208143d887b90b7203dc38687790f22) (ReplayFast.packedGroup 5 0x4c637807d002b0004007801318de042c62e805318c608746208015189e0a0c63b800b00a2195400b813500ae0c440918c3901460294611819700321bd41d383a5074631a400e8c710b3e181c2ed8291236a03b200ec4711f210066000801318de042c62e8057014a014c1f78c62802f000400a8c4f002631bc0858c5d18ee002c0298c63043a310400e803f187a3db40f540158002002462e801318de042c0298c631e4a00746c283ee8027003c00b80150026313c0048d851db900560078c6300ca0052009c00f0026005e62e804f002b04ec63540139802182c6384011a4120002007d06b000100361858000801341b400040078b62007c7438f76800b01bc000c009000a00043c9803d000d0016024800d001200cc1e88b2d01d9000602e805f004601242b280050002004c0138291177a4d64168801700e500060078005006e008c02f8565009201740008003223e00ac01a8e33040a082c01c807700ea3e1c0268645002a468a002c00f0022004c162800500560124011805f00ba0114258808b00321c2c16d8ecb01e208140c88a2b1a710046024802300be30645de8157009a0c5401d80690062004200cc04509620014015802300be003c0a0808b00321c2c66781ca800b01240118005067e004c742802f2536019c022851b004a04fc01681bf166d00b6011805f0aca012488f8039001e0b1402e802d068a0134021927301e201dc2c8402d86da1c3c39c82050f22072c02d8542804b012402f833f1d0a320c00cc02f00c20062000c02f0046017c2b2804900ba05940018bdb1c6600e4000804700260b140128043009a1c7c1a2813f06da1c3c0168739040a14643c881cb00c2150a012c0030aca2f6c014928b002e009465a808c808f159401380470521007e00f8f76808f005c8e840438c8a492a01ac08721de072c69c8af11535006602391e0800b001419c8007017a018c5eb8e7500863b9401a90e300aa0d7400c40758e3601d2002d22d000901de01c82af002101ce6dc816280db1a048aa921111f602b47bb406b8006132a032c40500d9016e248806c80a70ff4036404f881601b2023c4df00d9005e2228016807b4d5c135401b8416006a013d357004d00ee01e822e804b0f0c04e401b834243ba00cc72d1679003e007816f0012159402385f9009d003e03b8025008e01940b7805b001205a400d85652242003c63d803b00d6014c3bf872717460064322807280a7011c032816f00b600240b4800f18f62224219806b002e141c258805280ef38cc032400f801e019402380d1001101d661084c880e748ec0d5400180020b1a035c001057d01a600088c880cb)) (q (ReplayFast.packedGroup 4 0xe007801704720014001803b0f8200443c989d08023000c00289ee8013003c00b84290471000e00180090022274a004c0030a6a005c251805b001203c400a809f0042010200ac01700b614d4251800901e20c62001c0150066016c00b80030a6a009c26880f12356100c004402780663c6400ac033002e009a001c535001e005c7de80030c4600ac00a8023007600a401c80068053028470a4027813e00845dc4025806202bc01a4021804200340354021801a003c01284d1005215ec2658021006e028c00a8231004d00a601280a10186032c01480cf007e3cd422e80a500e242d47bb802f0bb500fe268800d825e0032013c0050046007c05280a100d6132c33280071eee416c1908026801704bc0074009801e04bc00540078012001a000c06d000100f60048058807747940004039a3a6000201bc1fb000100d668c8000806300242d8402fa63e0002016d147000100ae8d38000804f455400040259f120002011c6810001007e31e8000803b174400040198cb2000200bc4f300010056188800080271bbc000400b8002002c2778f890002002c277842909a1002e000800f002631bc32c86570216005400b8c631b7e31dc70a81231872002c05080a51846135c03584cb0eda1ac425d8f7725da31b461685390095005e00a8e7d0002) (ReplayFast.packedGroup 2 0x2008c7dc8002800300ec007800d0012004c0078003003a001400f802300d61344265800700020f5c31580a700361e82004c01f00460024001803d002e002c02084d100423c62000c01f0046004c0128005000e06ec0004009801200b2007c019001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27776 : (runProg 6 (evenMask 217) (s27776,get4 s27776 0) p27776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h54 h56 h64 h68 h76 h84 h90 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4195 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5319 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z6996 u28 28),Z1823,Z1823⟩,(R u127 Z2866 127)⟩,⟨⟨Z293,(R Z4469 u38 38),Z293,Z293⟩,⟨(R u7 Z1132 7),(R (R Z5458 u38 38) u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z7193,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5008 u38 38) u53 53),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1387,Z5630,Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),Z7364,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨Z689,(R Z5170 u84 84),Z689,Z689⟩,⟨Z1643,(R (R Z5824 u50 50) u53 53),Z1643,Z1643⟩,⟨(R Z2610 u122 122),(R Z7695 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4247 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R (R Z5348 u53 53) u90 90),Z942,Z942⟩,⟨(R u68 Z1853 68),Z7044,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R Z4604 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5497 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z7247,Z2074,Z2074⟩,Z3373⟩,⟨⟨(R u76 Z579 76),(R (R Z5058 u22 22) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1475,(R (R Z5676 u53 53) u107 107),Z1475,Z1475⟩,⟨(R Z2425 u63 63),(R Z7451 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5210 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6889,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z7741 u28 28),Z2646,Z2646⟩,Z3825⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4315,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5382 u90 90) u107 107),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1905,Z7102,Z1905,Z1905⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),(R Z4687 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5538 u38 38) u53 53),Z1235,Z1235⟩,⟨(R u106 Z2164 106),Z7283,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3424⟩,⟨⟨Z609,(R Z5090 u84 84),Z609,Z609⟩,⟨(R Z1547 u90 90),(R (R (R Z5721 u38 38) u53 53) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7485,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z774,(R (R Z5247 u22 22) u38 38),Z774,Z774⟩,⟨Z1744,Z6911,Z1744,Z1744⟩,⟨(R u56 Z2672 56),Z7778,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4403,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R (R Z5406 u50 50) u90 90),Z1074,Z1074⟩,⟨(R (R Z1976 u110 110) u118 118),Z7151,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u65 Z421 65),(R Z4944 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5582 u53 53),Z1341,Z1341⟩,⟨Z2248,(R Z7322 u28 28),Z2248,Z2248⟩,Z3469⟩,⟨⟨Z650,(R Z5131 u84 84),Z650,Z650⟩,⟨(R u127 Z1597 127),(R Z5789 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2507,(R Z7592 u28 28),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5281 u22 22) u53 53) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1787,(R Z6961 u28 28),Z1787,Z1787⟩,⟨(R (R Z2718 u84 84) u120 120),Z7829,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4203 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5325 u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1830,Z7015,Z1830,Z1830⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z302 7),Z4495,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5474 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z7216,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z515 u12 12),(R Z5027 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5641 u50 50),Z1391,Z1391⟩,⟨Z2332,Z7384,Z2332,Z2332⟩,Z3547⟩,⟨⟨(R Z700 u110 110),(R (R Z5181 u50 50) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1653,(R Z5838 u50 50),Z1653,Z1653⟩,⟨Z2619,Z7701,Z2619,Z2619⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4260 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5355 u90 90),Z961,Z961⟩,⟨(R u68 Z1860 68),(R Z7058 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5513,Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R Z7255 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3382⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5066 u22 22) u84 84),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1490,Z5685,Z1490,Z1490⟩,⟨Z2431,Z7463,Z2431,Z2431⟩,Z3609⟩,⟨⟨(R u71 Z733 71),(R (R Z5216 u22 22) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z7750 u28 28),Z2652,Z2652⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,(R (R (R Z5386 u53 53) u90 90) u107 107),Z1050,Z1050⟩,⟨Z1920,Z7119,Z1920,Z1920⟩,Z3071⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5553 u50 50) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7294,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3430⟩,⟨⟨Z626,(R (R Z5098 u53 53) u84 84),Z626,Z626⟩,⟨(R Z1578 u63 63),(R Z5727 u38 38),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2485,(R Z7512 u28 28),Z2485,Z2485⟩,Z3642⟩,⟨⟨(R Z783 u12 12),(R Z5253 u22 22),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1751,Z6920,Z1751,Z1751⟩,⟨(R u56 Z2683 56),Z7801,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4423,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5424,Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z7158,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z428 65),Z4958,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5596,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2279 106),Z7334,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3473⟩,⟨⟨Z654,(R (R (R Z5139 u38 38) u84 84) u107 107),Z654,Z654⟩,⟨Z1614,(R (R Z5796 u50 50) u107 107),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z811,(R Z5287 u22 22),Z811,Z811⟩,⟨Z1791,Z6976,Z1791,Z1791⟩,⟨Z2764,Z7845,Z2764,Z2764⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4219 u22 22) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5334 u50 50) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,Z7021,Z1845,Z1845⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u7 Z306 7),(R (R Z4532 u38 38) u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5481,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z7237,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3321⟩,⟨⟨(R u76 Z522 76),Z5034,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5656 u38 38),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7423,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5197 u22 22) u38 38) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1657,(R Z5855 u50 50),Z1657,Z1657⟩,⟨Z2634,Z7714,Z2634,Z2634⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4284 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5361 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1865,(R Z7072 u28 28),Z1865,Z1865⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),Z4643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u22 22),(R Z5523 u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u57 Z2095 57),Z7260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5075 u84 84) u90 90),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R Z1498 u125 125),Z5691,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),Z7469,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R Z5227 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1733 u38 38) u42 42) u50 50),Z6897,(R (R (R Z1733 u38 38) u42 42) u50 50),(R (R (R Z1733 u38 38) u42 42) u50 50)⟩,⟨Z2660,(R Z7759 u28 28),Z2660,Z2660⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4356 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5393 u53 53) u90 90),Z1056,Z1056⟩,⟨Z1951,Z7126,Z1951,Z1951⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4909 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5564,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7298,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z632,(R Z5107 u84 84),Z632,Z632⟩,⟨(R u127 Z1583 127),(R (R Z5734 u38 38) u53 53),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2489,(R Z7578 u28 28),Z2489,Z2489⟩,Z3649⟩,⟨⟨(R u76 Z790 76),(R (R Z5261 u22 22) u38 38),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1755 106),Z6934,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,Z7812,Z2694,Z2694⟩,Z4071⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4439,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1116,Z5435,Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z7166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3255 127)⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨Z1373,(R (R Z5604 u38 38) u53 53),Z1373,Z1373⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7340,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3501⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5144 u38 38) u53 53) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5803 u50 50) u53 53) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z7668,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R (R Z5298 u22 22) u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u67 67),Z6985,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4148 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4228 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5344 u90 90),Z917,Z917⟩,⟨Z1849,Z7030,Z1849,Z1849⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z315 7),(R Z4547 u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5488 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z7241,Z2061,Z2061⟩,Z3335⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5045 u50 50),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1461,(R Z5661 u38 38),Z1461,Z1461⟩,⟨Z2401,Z7437,Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z7729,Z2640,Z2640⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4295 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R (R (R Z5367 u38 38) u50 50) u90 90),Z977,Z977⟩,⟨Z1899,Z7077,Z1899,Z1899⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z337 7),Z4667,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5530,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7271,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3415⟩,⟨⟨(R u76 Z591 76),(R (R Z5080 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),(R Z5703 u53 53),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z7473,Z2461,Z2461⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R (R Z5236 u22 22) u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1738 u38 38) u42 42) u50 50),Z6901,(R (R (R Z1738 u38 38) u42 42) u50 50),(R (R (R Z1738 u38 38) u42 42) u50 50)⟩,⟨Z2664,(R Z7765 u28 28),Z2664,Z2664⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R Z4388 u107 107),Z194,Z194⟩,⟨Z1067,(R (R Z5399 u53 53) u90 90),Z1067,Z1067⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7135 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3117⟩,⟨⟨(R u1 Z389 1),(R Z4929 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5570,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z7302,Z2207,Z2207⟩,Z3452⟩,⟨⟨Z644,(R (R Z5121 u50 50) u84 84),Z644,Z644⟩,⟨(R u127 Z1589 127),(R (R Z5741 u38 38) u50 50),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2502 u110 110),(R Z7588 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3661⟩,⟨⟨(R u76 Z797 76),(R (R Z5266 u22 22) u38 38),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1761,Z6941,Z1761,Z1761⟩,⟨(R (R Z2714 u84 84) u120 120),Z7824,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4095⟩⟩,⟨⟨⟨Z289,Z4451,Z289,Z289⟩,⟨(R Z1126 u118 118),(R Z5445 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),Z7179,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4985 u50 50),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1379,(R (R Z5621 u53 53) u107 107),Z1379,Z1379⟩,⟨(R u76 Z2287 76),Z7349,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3512⟩,⟨⟨Z681,(R (R (R Z5159 u50 50) u84 84) u107 107),Z681,Z681⟩,⟨Z1637,Z5818,Z1637,Z1637⟩,⟨Z2596,(R Z7689 u28 28),Z2596,Z2596⟩,Z3735⟩,⟨⟨(R u65 Z849 65),(R (R Z5308 u22 22) u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6991,Z1818,Z1818⟩,(R u127 Z2862 127),(R (R Z4167 u50 50) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4196 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5320 u90 90),Z859,Z859⟩,⟨Z1824,(R Z6997 u28 28),Z1824,Z1824⟩,(R u127 Z2868 127)⟩,⟨⟨Z294,(R Z4480 u107 107),Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5460 u38 38) u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z7195,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u106 Z484 106),(R Z5010 u38 38),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1388,(R Z5632 u50 50),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z7377,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522⟩,⟨⟨Z690,(R (R Z5172 u50 50) u84 84),Z690,Z690⟩,⟨Z1644,(R Z5826 u50 50),Z1644,Z1644⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7696 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5350 u90 90),Z943,Z943⟩,⟨(R u68 Z1854 68),Z7048,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4608 u53 53) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5499 u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),(R Z7248 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3375⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5061 u22 22) u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1476,(R Z5678 u107 107),Z1476,Z1476⟩,⟨(R Z2426 u63 63),Z7453,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R (R Z5211 u22 22) u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R Z7744 u28 28),Z2647,Z2647⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5383 u90 90) u107 107),Z1023,Z1023⟩,⟨Z1911,Z7107,Z1911,Z1911⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4688 u50 50),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1239 57),(R Z5540 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2166 106),Z7284,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3425⟩,⟨⟨Z620,(R Z5094 u84 84),Z620,Z620⟩,⟨Z1553,(R (R Z5723 u38 38) u107 107),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z7487,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R Z779 u12 12),(R (R Z5249 u22 22) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 Z1746 106),Z6912,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2673 56),Z7793,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4407 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R (R Z5408 u53 53) u90 90),Z1075,Z1075⟩,⟨Z1977,Z7153,Z1977,Z1977⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4946 u50 50) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5587 u38 38),Z1358,Z1358⟩,⟨Z2250,Z7326,Z2250,Z2250⟩,Z3470⟩,⟨⟨Z651,(R (R Z5132 u50 50) u84 84),Z651,Z651⟩,⟨(R u127 Z1598 127),(R (R Z5790 u50 50) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),(R Z7593 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u76 Z802 76),(R (R Z5283 u22 22) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1788,Z6965,Z1788,Z1788⟩,⟨Z2757,Z7831,Z2757,Z2757⟩,(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4207 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5328 u90 90),Z897,Z897⟩,⟨Z1832,Z7016,Z1832,Z1832⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z303 7),Z4508,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),(R (R Z5475 u50 50) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z7217 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z517 u12 12),(R Z5030 u50 50),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,(R Z5648 u53 53),Z1392,Z1392⟩,⟨Z2334,Z7385,Z2334,Z2334⟩,Z3563⟩,⟨⟨(R Z701 u110 110),(R (R Z5188 u53 53) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1654,(R (R Z5839 u50 50) u53 53),Z1654,Z1654⟩,⟨Z2620,Z7707,Z2620,Z2620⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4263 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5356 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1862 68),Z7059,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),(R Z4627 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,Z5514,Z1187,Z1187⟩,⟨(R Z2081 u120 120),(R Z7256 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3384⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1495 u125 125),(R Z5687 u50 50),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2435 127),Z7464,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3610⟩,⟨⟨(R u71 Z736 71),(R (R Z5218 u22 22) u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z7752 u28 28),Z2656,Z2656⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4347 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5388 u90 90) u107 107),Z1051,Z1051⟩,⟨Z1921,Z7120,Z1921,Z1921⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4715 u53 53),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5555 u53 53) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7295,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3441⟩,⟨⟨Z628,(R Z5102 u84 84),Z628,Z628⟩,⟨(R Z1579 u63 63),(R (R Z5728 u38 38) u53 53),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2486,Z7520,Z2486,Z2486⟩,Z3644⟩,⟨⟨(R Z784 u12 12),(R (R Z5254 u22 22) u53 53),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u106 Z1752 106),(R Z6922 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 Z2684 56),Z7808,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4427 u38 38),Z247,Z247⟩,⟨Z1108,(R Z5425 u50 50),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7163,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z430 65),(R Z4960 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,(R (R Z5599 u38 38) u107 107),Z1368,Z1368⟩,⟨(R u106 Z2280 106),Z7336,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3475⟩,⟨⟨Z657,(R (R Z5140 u38 38) u84 84),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5797 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7634,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨(R u1 Z814 1),(R (R Z5288 u22 22) u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6981,Z1794,Z1794⟩,⟨(R (R Z2766 u118 118) u125 125),Z7847,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5336 u53 53) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,Z7024,Z1846,Z1846⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u7 Z309 7),(R Z4535 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5482 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u38 38),(R Z7238 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3323⟩,⟨⟨(R u76 Z525 76),Z5040,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),(R (R Z5657 u38 38) u50 50),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7433,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z705,(R (R (R Z5199 u22 22) u90 90) u107 107),Z705,Z705⟩,⟨Z1659,(R (R Z5858 u50 50) u53 53),Z1659,Z1659⟩,⟨Z2635,Z7716,Z2635,Z2635⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4288 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,Z7073,Z1871,Z1871⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4644,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1210,Z5524,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z7264,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨(R u76 Z588 76),(R (R Z5076 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u125 125),(R Z5693 u50 50),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z7470,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R Z5228 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6898,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2661,(R Z7761 u28 28),Z2661,Z2661⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4371,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R Z5395 u90 90),Z1058,Z1058⟩,⟨Z1954,Z7127,Z1954,Z1954⟩,Z3102⟩,⟨⟨(R u71 Z369 71),(R Z4913 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5566 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z7299,Z2194,Z2194⟩,Z3447⟩,⟨⟨Z635,(R Z5108 u84 84),Z635,Z635⟩,⟨Z1585,(R Z5736 u38 38),Z1585,Z1585⟩,⟨Z2490,Z7580,Z2490,Z2490⟩,Z3651⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1756 106),Z6935,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2695,Z7813,Z2695,Z2695⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4443,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1119,(R Z5437 u50 50),Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z7172,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3256 127)⟩,⟨⟨Z446,(R Z4973 u50 50),Z446,Z446⟩,⟨Z1375,(R Z5606 u38 38),Z1375,Z1375⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7342,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3503⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5146 u38 38) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1633,(R (R Z5805 u50 50) u107 107),Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z7672,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3729⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6986,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2771 u125 125),(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4231 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5345 u90 90),Z926,Z926⟩,⟨Z1850,Z7037,Z1850,Z1850⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z316 7),(R Z4595 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5490 u53 53),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,Z7243,Z2067,Z2067⟩,Z3339⟩,⟨⟨(R u76 Z575 76),Z5049,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5673 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z7440,Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R (R Z5203 u22 22) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z7737 u28 28),Z2643,Z2643⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4300 u53 53) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z983,(R (R Z5368 u38 38) u90 90),Z983,Z983⟩,⟨Z1900,Z7081,Z1900,Z1900⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z338 7),(R Z4675 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5534 u38 38),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7273,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3417⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5081 u84 84) u90 90),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 Z1541 126),(R (R Z5718 u38 38) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z7479,Z2463,Z2463⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5238 u22 22) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1740 106),Z6902,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,(R Z7766 u28 28),Z2665,Z2665⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5401 u90 90),Z1070,Z1070⟩,⟨(R Z1972 u110 110),Z7145,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u1 Z392 1),(R (R Z4931 u22 22) u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5572 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2210,Z7306,Z2210,Z2210⟩,Z3454⟩,⟨⟨Z646,(R Z5122 u84 84),Z646,Z646⟩,⟨(R u127 Z1592 127),(R (R Z5743 u38 38) u53 53),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2503 u110 110),(R Z7589 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3663⟩,⟨⟨Z798,(R (R Z5277 u22 22) u107 107),Z798,Z798⟩,⟨Z1768,Z6943,Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),Z7825,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4103⟩⟩,⟨⟨⟨Z290,(R Z4455 u53 53),Z290,Z290⟩,⟨(R Z1127 u118 118),(R Z5448 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2010 71),Z7183,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u106 Z473 106),(R Z4996 u50 50),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1381,Z5625,Z1381,Z1381⟩,⟨(R u76 Z2288 76),(R Z7356 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3515⟩,⟨⟨Z683,(R Z5165 u84 84),Z683,Z683⟩,⟨Z1640,(R Z5819 u53 53),Z1640,Z1640⟩,⟨Z2602,(R Z7690 u28 28),Z2602,Z2602⟩,Z3737⟩,⟨⟨(R u65 Z851 65),(R Z5314 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z6993 u28 28),Z1819,Z1819⟩,Z2863,(R (R Z4168 u50 50) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4199 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5321 u50 50) u90 90),Z864,Z864⟩,⟨Z1826,(R Z6999 u28 28),Z1826,Z1826⟩,(R u127 Z2869 127)⟩,⟨⟨Z295,Z4484,Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5462 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z7197,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z493,(R Z5021 u107 107),Z493,Z493⟩,⟨Z1389,(R Z5638 u50 50),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),Z7378,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z692,(R (R Z5178 u50 50) u84 84),Z692,Z692⟩,⟨Z1649,(R Z5828 u53 53),Z1649,Z1649⟩,⟨(R (R Z2612 u118 118) u122 122),Z7698,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4255 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5352 u38 38) u90 90),Z954,Z954⟩,⟨(R u68 Z1857 68),Z7055,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R Z4615 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5504 u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z7250 u28 28),Z2078,Z2078⟩,Z3376⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1485,(R Z5681 u50 50),Z1485,Z1485⟩,⟨(R Z2427 u63 63),Z7454,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R (R Z5213 u22 22) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z6891 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7746 u28 28),Z2649,Z2649⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5384 u50 50) u90 90) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1914,Z7112,Z1914,Z1914⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z362 71),(R Z4695 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5551 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),Z7286,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3427⟩,⟨⟨Z621,(R Z5095 u84 84),Z621,Z621⟩,⟨Z1554,(R Z5725 u38 38),Z1554,Z1554⟩,⟨(R Z2479 u64 64),(R Z7491 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3637⟩,⟨⟨(R Z780 u12 12),(R Z5250 u22 22),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 Z1749 106),Z6916,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2674,Z7798,Z2674,Z2674⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4408 u53 53),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5413 u53 53) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z7154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4948 u53 53) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5589 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z7332,Z2259,Z2259⟩,Z3471⟩,⟨⟨Z652,(R Z5133 u84 84),Z652,Z652⟩,⟨Z1600,(R Z5791 u107 107),Z1600,Z1600⟩,⟨(R u121 Z2538 121),(R Z7594 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u76 Z803 76),(R Z5285 u22 22),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1789,Z6971,Z1789,Z1789⟩,⟨Z2758,Z7836,Z2758,Z2758⟩,(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4211 u22 22) u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z5329 u38 38) u90 90),Z909,Z909⟩,⟨Z1835,Z7017,Z1835,Z1835⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z304 7),(R Z4524 u38 38),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5476 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z7227,Z2024,Z2024⟩,Z3317⟩,⟨⟨(R Z518 u12 12),Z5031,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,(R (R Z5654 u38 38) u107 107),Z1393,Z1393⟩,⟨Z2336,Z7386,Z2336,Z2336⟩,Z3564⟩,⟨⟨(R Z702 u110 110),(R (R Z5193 u22 22) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1655,(R Z5841 u50 50),Z1655,Z1655⟩,⟨Z2623,Z7708,Z2623,Z2623⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R (R Z4279 u90 90) u107 107),Z35,Z35⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5357 u50 50) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1863 68),Z7063,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z4628 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1191 56),(R Z5515 u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2082 u120 120),Z7257,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3385⟩,⟨⟨(R u76 Z585 76),(R (R Z5068 u22 22) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1496 u125 125),Z5688,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2437 127),Z7465,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R Z5220 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,⟨Z2657,(R Z7753 u28 28),Z2657,Z2657⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4348 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,(R (R Z5391 u50 50) u90 90),Z1053,Z1053⟩,⟨Z1922,Z7121,Z1922,Z1922⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4716 u53 53),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1276 121),(R Z5560 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7296,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3443⟩,⟨⟨Z629,(R (R Z5104 u38 38) u84 84),Z629,Z629⟩,⟨Z1580,(R Z5730 u38 38),Z1580,Z1580⟩,⟨Z2487,(R Z7529 u28 28),Z2487,Z2487⟩,Z3645⟩,⟨⟨(R u76 Z785 76),(R Z5256 u22 22),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u106 Z1753 106),Z6923,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2685 56),Z7810,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4067⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4435 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,(R Z5427 u53 53),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z7164,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u65 Z431 65),(R Z4962 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5600 u38 38),Z1369,Z1369⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7337,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3488⟩,⟨⟨Z663,(R (R Z5141 u38 38) u84 84),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5798 u53 53) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨(R u1 Z817 1),(R Z5290 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z6983,Z1797,Z1797⟩,(R (R Z2767 u118 118) u125 125),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z5338 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,Z7027,Z1847,Z1847⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z312 7),(R (R Z4539 u38 38) u53 53),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5484 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z7239,Z2057,Z2057⟩,Z3326⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5042 u50 50),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5658 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7435,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R Z5200 u22 22) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5864 u53 53),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7717,Z2637,Z2637⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4291 u50 50) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5365 u38 38) u90 90),Z971,Z971⟩,⟨(R (R Z1894 u38 38) u53 53),Z7074,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,Z4655,Z334,Z334⟩,⟨Z1222,Z5525,Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z7265,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3412⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 Z1530 126),(R (R Z5694 u50 50) u53 53),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z7471,Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R (R Z5229 u22 22) u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6899,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2662,(R Z7762 u28 28),Z2662,Z2662⟩,Z3861⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z4379 u38 38),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1062,(R (R Z5397 u50 50) u90 90),Z1062,Z1062⟩,⟨Z1957,(R Z7129 u28 28),Z1957,Z1957⟩,Z3106⟩,⟨⟨(R u71 Z370 71),(R (R Z4915 u50 50) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),Z5567,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,Z7300,Z2196,Z2196⟩,Z3449⟩,⟨⟨Z637,(R (R Z5109 u50 50) u84 84),Z637,Z637⟩,⟨(R u127 Z1586 127),(R (R Z5738 u38 38) u50 50),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2497,Z7581,Z2497,Z2497⟩,Z3654⟩,⟨⟨(R u76 Z795 76),(R (R Z5263 u22 22) u38 38),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1757,(R Z6936 u28 28),Z1757,Z1757⟩,⟨Z2700,Z7818,Z2700,Z2700⟩,Z4091⟩⟩,⟨⟨⟨Z287,(R Z4447 u50 50),Z287,Z287⟩,⟨(R Z1124 u118 118),(R Z5439 u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z7173,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4977,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1376,(R Z5617 u107 107),Z1376,Z1376⟩,⟨Z2285,Z7346,Z2285,Z2285⟩,Z3505⟩,⟨⟨Z679,(R (R Z5157 u84 84) u107 107),Z679,Z679⟩,⟨Z1634,(R (R Z5812 u53 53) u107 107),Z1634,Z1634⟩,⟨Z2556,Z7673,Z2556,Z2556⟩,Z3732⟩,⟨⟨(R u65 Z845 65),(R (R Z5301 u22 22) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6988,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2825,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4235 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R (R Z5346 u50 50) u90 90),Z938,Z938⟩,⟨(R u68 Z1851 68),Z7038,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4599 u50 50) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5494 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,Z7244,Z2069,Z2069⟩,Z3341⟩,⟨⟨(R u76 Z576 76),(R Z5052 u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5674 u50 50) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,Z7443,Z2412,Z2412⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z7739 u28 28),Z2644,Z2644⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4307 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z992 u28 28),(R (R (R Z5369 u38 38) u53 53) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1902,Z7090,Z1902,Z1902⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z4679 u50 50) u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5535 u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z7274,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3420⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,Z7480,Z2472,Z2472⟩,Z3620⟩,⟨⟨Z754,(R Z5239 u22 22),Z754,Z754⟩,⟨Z1741,Z6906,Z1741,Z1741⟩,⟨Z2666,(R Z7768 u28 28),Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4396,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R Z5403 u50 50) u90 90),Z1072,Z1072⟩,⟨(R (R Z1974 u110 110) u118 118),Z7147,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z4935 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5573 u50 50) u53 53),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z7314,Z2242,Z2242⟩,Z3456⟩,⟨⟨Z647,(R (R Z5127 u38 38) u84 84),Z647,Z647⟩,⟨(R u127 Z1594 127),(R Z5745 u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2504 u110 110),(R Z7590 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3665⟩,⟨⟨Z799,(R (R (R Z5279 u22 22) u50 50) u107 107),Z799,Z799⟩,⟨Z1770,Z6945,Z1770,Z1770⟩,⟨(R Z2716 u84 84),Z7826,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨Z291,(R Z4456 u53 53),Z291,Z291⟩,⟨(R Z1128 u118 118),(R Z5450 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2012 71),Z7191,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z477 76),Z5000,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,(R Z5626 u50 50),Z1384,Z1384⟩,⟨Z2295,(R Z7357 u28 28),Z2295,Z2295⟩,Z3517⟩,⟨⟨Z684,(R (R Z5166 u50 50) u84 84),Z684,Z684⟩,⟨Z1641,Z5821,Z1641,Z1641⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7692 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3739⟩,⟨⟨(R u65 Z853 65),(R (R Z5316 u38 38) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z6994 u28 28),Z1820,Z1820⟩,Z2864,(R (R Z4176 u53 53) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4200 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,(R (R Z5323 u53 53) u90 90),Z866,Z866⟩,⟨Z1829,Z7012,Z1829,Z1829⟩,(R Z2874 u120 120)⟩,⟨⟨Z296,(R Z4492 u50 50),Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5473 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z7201,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z514 u12 12),(R (R Z5023 u50 50) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R (R Z5639 u50 50) u53 53),Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z7382,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z695,(R (R (R Z5179 u50 50) u53 53) u84 84),Z695,Z695⟩,⟨Z1650,(R Z5833 u53 53),Z1650,Z1650⟩,⟨Z2613,Z7700,Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4259 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5354 u90 90) u107 107),Z958,Z958⟩,⟨(R u68 Z1859 68),Z7056,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5510 u38 38),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),(R Z7252 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3380⟩,⟨⟨(R u76 Z582 76),(R (R Z5065 u22 22) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1487,(R Z5683 u53 53),Z1487,Z1487⟩,⟨(R u127 Z2430 127),Z7456,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R Z5214 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6892,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z7749 u28 28),Z2651,Z2651⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4335 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5385 u90 90) u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1919,Z7117,Z1919,Z1919⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5552 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),Z7289,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3428⟩,⟨⟨Z625,(R (R Z5096 u50 50) u84 84),Z625,Z625⟩,⟨Z1574,(R (R Z5726 u38 38) u50 50),Z1574,Z1574⟩,⟨(R (R Z2480 u46 46) u64 64),Z7506,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R Z781 u12 12),(R (R Z5252 u22 22) u50 50),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1750,Z6919,Z1750,Z1750⟩,⟨Z2675,Z7799,Z2675,Z2675⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4415,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5423,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7157,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u65 Z427 65),(R Z4950 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5592 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7333 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3472⟩,⟨⟨Z653,(R Z5136 u84 84),Z653,Z653⟩,⟨Z1606,(R (R Z5792 u53 53) u107 107),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z7595 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨Z808,(R (R Z5286 u22 22) u50 50),Z808,Z808⟩,⟨Z1790,(R Z6972 u28 28),Z1790,Z1790⟩,⟨Z2761,Z7844,Z2761,Z2761⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4212 u22 22) u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5333 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1839,Z7018,Z1839,Z1839⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u7 Z305 7),(R (R Z4531 u38 38) u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5477 u53 53) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z7233,Z2030,Z2030⟩,Z3318⟩,⟨⟨Z519,(R Z5032 u53 53),Z519,Z519⟩,⟨(R u76 Z1426 76),(R Z5655 u38 38),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,(R Z7413 u28 28),Z2339,Z2339⟩,Z3566⟩,⟨⟨(R Z703 u110 110),(R (R Z5196 u22 22) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1656,(R Z5848 u53 53),Z1656,Z1656⟩,⟨Z2632,Z7713,Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4283 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5359 u53 53) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u68 Z1864 68),Z7070,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3018⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1200 56),(R Z5521 u38 38),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2083,Z7258,Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5071 u22 22) u84 84),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1497 u125 125),(R Z5689 u53 53),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),Z7467,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),(R (R Z5224 u22 22) u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,⟨Z2658,(R Z7757 u28 28),Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z5392 u90 90),Z1054,Z1054⟩,⟨Z1923,Z7123,Z1923,Z1923⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4907 u84 84),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1277 121),(R Z5562 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7297 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z631,(R (R Z5106 u84 84) u107 107),Z631,Z631⟩,⟨Z1582,(R (R Z5732 u38 38) u50 50),Z1582,Z1582⟩,⟨Z2488,(R Z7568 u28 28),Z2488,Z2488⟩,Z3647⟩,⟨⟨Z788,(R (R Z5260 u22 22) u38 38),Z788,Z788⟩,⟨Z1754,Z6926,Z1754,Z1754⟩,⟨Z2686,Z7811,Z2686,Z2686⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4436 u107 107),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,Z5431,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7165,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3254 127)⟩,⟨⟨Z436,(R Z4968 u38 38),Z436,Z436⟩,⟨Z1372,(R (R Z5602 u38 38) u50 50),Z1372,Z1372⟩,⟨(R u106 Z2282 106),Z7338,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3500⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5142 u38 38) u50 50) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5802 u50 50) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z7639,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3725⟩,⟨⟨(R u1 Z823 1),(R (R Z5292 u22 22) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6984,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R (R Z2769 u118 118) u125 125),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4227 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5340 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1848 68),Z7028,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z4540 u38 38) u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z7240,Z2058,Z2058⟩,Z3333⟩,⟨⟨(R u76 Z573 76),(R (R Z5043 u50 50) u53 53),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,(R (R Z5659 u38 38) u53 53),Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),Z7436,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R Z5201 u22 22) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,Z7728,Z2638,Z2638⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4292 u50 50) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5366 u38 38) u90 90),Z974,Z974⟩,⟨(R Z1897 u53 53),Z7075,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z336 7),(R Z4659 u53 53),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5526 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7267,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3413⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 Z1535 126),(R Z5696 u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z7472,Z2459,Z2459⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R Z5235 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6900,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2663,(R Z7764 u28 28),Z2663,Z2663⟩,Z3862⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4387 u107 107),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1064,(R Z5398 u90 90),Z1064,Z1064⟩,⟨Z1963,(R Z7132 u28 28),Z1963,Z1963⟩,Z3115⟩,⟨⟨Z387,(R (R Z4926 u22 22) u38 38),Z387,Z387⟩,⟨Z1296,(R Z5568 u53 53),Z1296,Z1296⟩,⟨Z2198,Z7301,Z2198,Z2198⟩,Z3451⟩,⟨⟨Z641,(R Z5115 u84 84),Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2501 u110 110),Z7584,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3656⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1758 106),Z6937,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2706,Z7823,Z2706,Z2706⟩,Z4092⟩⟩,⟨⟨⟨Z288,(R Z4448 u50 50),Z288,Z288⟩,⟨(R Z1125 u118 118),(R Z5443 u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R Z7178 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z467 76),Z4983,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R (R Z5619 u50 50) u107 107),Z1378,Z1378⟩,⟨(R u76 Z2286 76),Z7347,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3506⟩,⟨⟨Z680,(R (R Z5158 u84 84) u107 107),Z680,Z680⟩,⟨Z1635,(R Z5817 u50 50),Z1635,Z1635⟩,⟨Z2589,Z7684,Z2589,Z2589⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z5305 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6990,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R Z2851 u53 53) u63 63),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4239 u22 22) u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5347 u90 90),Z940,Z940⟩,⟨Z1852,Z7042,Z1852,Z1852⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z318 71),(R Z4603 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5495 u50 50) u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z7246,Z2071,Z2071⟩,Z3372⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5675 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R Z7449 u28 28),Z2423,Z2423⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R Z5206 u22 22) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z7740 u28 28),Z2645,Z2645⟩,Z3824⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4308 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5371 u38 38) u90 90),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1903,(R Z7097 u28 28),Z1903,Z1903⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4680 u50 50) u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5536 u38 38) u50 50),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7277,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422⟩,⟨⟨Z599,(R (R (R Z5084 u53 53) u84 84) u90 90),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R Z5720 u38 38) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7482,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3632⟩,⟨⟨Z758,(R (R Z5241 u22 22) u50 50),Z758,Z758⟩,⟨(R u106 Z1743 106),Z6910,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2671 56),Z7777,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4399 u50 50),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R (R (R Z5404 u50 50) u53 53) u90 90),Z1073,Z1073⟩,⟨(R (R Z1975 u110 110) u118 118),Z7148,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z418 65),(R (R Z4941 u38 38) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5575 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z7320,Z2247,Z2247⟩,Z3458⟩,⟨⟨Z649,(R (R Z5129 u84 84) u107 107),Z649,Z649⟩,⟨(R u127 Z1595 127),(R (R Z5748 u38 38) u53 53),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2506 u110 110),(R Z7591 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3670⟩,⟨⟨Z800,(R (R Z5280 u22 22) u107 107),Z800,Z800⟩,⟨Z1773,Z6947,Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z7828,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4115⟩⟩,⟨⟨⟨Z292,Z4463,Z292,Z292⟩,⟨Z1129,(R Z5456 u38 38),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z7192 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5006 u38 38) u50 50),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1385,(R Z5628 u53 53),Z1385,Z1385⟩,⟨Z2310,(R Z7360 u28 28),Z2310,Z2310⟩,Z3519⟩,⟨⟨Z686,(R Z5167 u84 84),Z686,Z686⟩,⟨Z1642,(R Z5823 u50 50),Z1642,Z1642⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7693 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3741⟩,⟨⟨(R u65 Z854 65),(R (R Z5318 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z6995 u28 28),Z1821,Z1821⟩,(R u127 Z2865 127),(R (R Z4191 u22 22) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27776 ok27776)
