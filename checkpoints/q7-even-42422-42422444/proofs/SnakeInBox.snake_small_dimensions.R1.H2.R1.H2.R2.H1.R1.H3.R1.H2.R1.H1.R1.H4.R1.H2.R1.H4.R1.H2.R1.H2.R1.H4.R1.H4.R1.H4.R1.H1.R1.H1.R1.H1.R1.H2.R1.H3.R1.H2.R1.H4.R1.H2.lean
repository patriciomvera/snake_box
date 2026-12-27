import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s27353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1138728) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 134703463465030) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 918828891447050372) (lf 1008908577555300363) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 981884780365135924) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 8191093041535610290198) (lf 1826967) (lf 1826967)) (lf 1153061708850118878)) (node (node (lf 1253525) (lf 105564659515436) (lf 1253525) (lf 1253525)) (node (lf 69823216672815) (lf 1026920777310076982) (lf 69823216672815) (lf 69823216672815)) (lf 17114603743) (lf 3522857)) (node (node (lf 8338730055520019054755) (lf 126457528238156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1144030862041055304) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526599) (lf 3539285))) (node (node (node (lf 1597603) (lf 14227767307) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 918828887084269612) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (lf 2007253)) (node (node (lf 14026940557) (lf 105563317338136) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 954868679756480564) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 828755800662294560) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 981886983751221386) (lf 14630469684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 8265006138411358617658) (lf 140200551866543) (lf 140200551866543)) (lf 1585320401457348640) (lf 3473717)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 8412724216084984234060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15168258218) (lf 3375461))) (node (node (node (lf 13221666949) (lf 4832165899) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 837764093523214380) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 7453223273088327909388) (lf 15101206673) (lf 15101206673)) (lf 2023607)) (node (node (lf 12013756563) (lf 9371720692151699734552) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 981896874993221684) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 1071957877390688292) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 9371900854828492554298) (lf 106115691421873) (lf 106115691421873)) (lf 15504023779) (lf 3350935)) (node (node (lf 162730472685604) (lf 1008900880973791272) (lf 162730472685604) (lf 162730472685604)) (node (lf 13758980291) (lf 9371972930014716657754) (lf 13758980291) (lf 13758980291)) (lf 17114718415) (lf 3359091))) (node (node (node (lf 1155211) (lf 116553870114827) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 7453178241490100633620) (lf 1744981) (lf 1744981)) (lf 2105589)) (node (node (lf 84022336846697872777953286) (lf 11543085096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846779546229620890) (lf 1144037459110920244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305037) (lf 936849888971980842) (lf 15101305037) (lf 15101305037)) (lf 3244315)) (node (node (lf 1008911880453030032) (lf 125357211287616) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5570617411) (lf 9371900858127027437632) (lf 5570617411) (lf 5570617411)) (lf 107598678076771388835266596) (lf 3162443)) (node (node (lf 1417261) (lf 954863182198259752) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1103489671180615706) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2105521) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 425995) (lf 548875) (lf 548875)) (node (lf 103915460010125) (lf 1144034160575987752) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1103490773510832196) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 1433745) (lf 112159514787912) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1144014369366392884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 936849887629803542) (lf 14966907031) (lf 14966907031)) (lf 1148553160883421374)) (node (node (lf 1515673) (lf 119858310889516) (lf 1515673) (lf 1515673)) (node (lf 106115691405495) (lf 8043735279319965663286) (lf 106115691405495) (lf 106115691405495)) (lf 14967070927) (lf 3309867)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 1144034160575987784) (lf 125907840311491) (lf 125907840311491)) (lf 1892581) (lf 3490139))) (node (node (node (lf 2483134469) (lf 14630871130) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 1026915279751774252) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 8781316788803793485836) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447)) (node (node (lf 11879587985) (lf 119856968712216) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 1035933474257109044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 891813892027105312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3318163)) (node (node (lf 4228128799) (lf 16643981364) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 954865381221662778) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321425) (lf 3408183)) (node (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 9371981929517390020684) (lf 15503843527) (lf 15503843527)) (lf 7315497005) (lf 3506533))) (node (node (node (lf 581639) (lf 119852807553035) (lf 581639) (lf 581639)) (node (lf 1369121227842879528) (lf 9150422824656682041388) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933443) (lf 828755799320117260) (lf 5704933443) (lf 5704933443)) (lf 206716307161204)) (node (node (lf 29138736029715) (lf 8043600154838469885976) (lf 29138736029715) (lf 29138736029715)) (node (lf 11585104749883086422042) (lf 1144026463994478644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 8191291207615796346916) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 9371954898024021098554) (lf 106115557105825) (lf 106115557105825)) (lf 1892579) (lf 3506497)) (node (node (lf 32438747488291) (lf 1144008871808172072) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698504387) (lf 9371972933313251541088) (lf 14698504387) (lf 14698504387)) (lf 16040911023) (lf 3252619))) (node (node (node (lf 1155085) (lf 125351036878859) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 9371900847131911159852) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509879316) (lf 7010501419716539875348) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007229)) (node (node (lf 12282175639) (lf 12885426216) (lf 12282175639) (lf 12282175639)) (node (lf 12953559213) (lf 1117019159478976564) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 999900284157935664) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 6644080675) (lf 13690830920) (lf 6644080675) (lf 6644080675)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (lf 15369543845) (lf 3457357)) (node (node (lf 59926403964965) (lf 981886979388424232) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1103478676735262756) (lf 114912724082829) (lf 114912724082829)) (lf 1007735) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 1035953265466703912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 954865381221548084) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745049) (lf 828755800259641370) (lf 1745049) (lf 1745049)) (lf 17249067201)) (node (node (lf 10404224882845061103626) (lf 136350985551916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 8265123229802647207990) (lf 106115691372719) (lf 106115691372719)) (lf 140202699612319) (lf 3522863)) (node (node (lf 55528894275589) (lf 139652204838996) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 1117018059967332424) (lf 125907840311429) (lf 125907840311429)) (lf 16644882660) (lf 3293535))) (node (node (node (lf 1155205) (lf 15301640203) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 6863008545114027376684) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076940) (lf 828747003226963980) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 17114800375)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 116553870278708) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825607806998102042) (lf 828753601907441700) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707)) (node (node (lf 4228112407) (lf 12214403126) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 1144016568389795898) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17248821457) (lf 3359035)) (node (node (lf 127005875364007) (lf 94561490010152) (lf 127005875364007) (lf 127005875364007)) (node (lf 180325276262470) (lf 8412724220483030745172) (lf 180325276262470) (lf 180325276262470)) (lf 69826438291503) (lf 3457383))) (node (node (node (lf 1179780) (lf 918828887084204043) (lf 1179780) (lf 1179780)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 882806691430170636) (lf 14698586323) (lf 14698586323)) (lf 1040507)) (node (node (lf 10182836929063844724740) (lf 9371783742546483036184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399583387) (lf 1117009263874179124) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 882806693175001126) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 1297089471455674392) (lf 126456320278586) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9445602264933595545776) (lf 1026926274868215872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859747) (lf 3342661)) (node (node (lf 11745468587) (lf 4832264232) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (lf 140203773452463) (lf 3449251))) (node (node (node (lf 1207006484530044938) (lf 918834384642424843) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 14832803989) (lf 7453250299084138692628) (lf 14832803989) (lf 14832803989)) (lf 69826438225983)) (node (node (lf 1253401) (lf 14630469672) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 8264979114614571089974) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451407) (lf 936853188446388286) (lf 69825364451407) (lf 69825364451407)) (lf 3359011)) (node (node (lf 11476967587) (lf 15301640264) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1008918473160097864) (lf 15235375299) (lf 15235375299)) (lf 13208400242012121219142) (lf 3244369)) (node (node (lf 11068532859376786292772) (lf 1026926274868150312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 1103496268921569316) (lf 114912724033677) (lf 114912724033677)) (lf 1007715) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 13690830855) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 819749693805723692) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 6493920523659648335884) (lf 16040730831) (lf 16040730831)) (lf 958549)) (node (node (lf 927837191354318986) (lf 94568200896536) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015777091735) (lf 1116994970222805044) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950549) (lf 828752502127362080) (lf 16711950549) (lf 16711950549)) (lf 2105569)) (node (node (lf 120409073868947) (lf 12885426228) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 8486529194683838267446) (lf 140200686117023) (lf 140200686117023)) (lf 1843297) (lf 3309873)) (node (node (lf 125355869642914) (lf 136354072559706) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026932878448541828) (lf 9150539935839179931724) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15235375275) (lf 3440993))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 828750301761896460) (lf 15101206735) (lf 15101206735)) (lf 2089207)) (node (node (lf 10403094675) (lf 1026904284635398168) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 126450682888244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733373595) (lf 855785095276511268) (lf 121510733373595) (lf 121510733373595)) (lf 3260685)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 9150503897146556252218) (lf 175926223028272) (lf 175926223028272)) (lf 1859683) (lf 3522875)) (node (node (lf 126456052433063) (lf 94562832187432) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175202411205714526218) (lf 8412724223781565628506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2089199) (lf 3285391))) (node (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 12953460881) (lf 1026915279751938092) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 1071957875780075532) (lf 1728707) (lf 1728707)) (lf 1007709)) (node (node (lf 83572884127876) (lf 1026904284635660312) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 1035947767908483124) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 999900283486847014) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 123708011454617) (lf 112163071557696) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 9150503900445091135552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 59930162274341) (lf 3260743)) (node (node (lf 11745452195) (lf 123151745187880) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 101165002874900) (lf 44535388872717) (lf 44535388872717)) (lf 17248936145) (lf 3187075))) (node (node (node (lf 112711552835717) (lf 918836583665713163) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703204) (lf 9371972904725949218860) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728711) (lf 909828289731313684) (lf 1728711) (lf 1728711)) (lf 14093884496544365527102)) (node (node (lf 12416393367) (lf 17046683688) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 936857586492899398) (lf 15101321435) (lf 15101321435)) (lf 3326247)) (node (node (lf 12013854883) (lf 116561923440716) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 1008922871206674504) (lf 55531042021443) (lf 55531042021443)) (lf 16040911047) (lf 3391829)) (node (node (lf 97318390292645) (lf 1026932871938015272) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 882796794684669990) (lf 936861435992506508) (lf 936861435992506508)) (lf 811059) (lf 10200743947))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 1144030862041055272) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 134704134553680) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 9961593105864873558022) (lf 1026922976333217803) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 34638307581975) (lf 1008906378532012084) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 8781388851895389683734) (lf 2023623) (lf 2023623)) (lf 1153061708850118846)) (node (node (lf 12416393365) (lf 11543314476) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672799) (lf 7822338321638029361206) (lf 69823216672799) (lf 69823216672799)) (lf 15101321375) (lf 3162411)) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 1008926169741606984) (lf 55531042021381) (lf 55531042021381)) (lf 127008828350631) (lf 3359067))) (node (node (node (lf 873787397950750852) (lf 14228217940) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468971) (lf 954857684640104492) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (lf 2023543)) (node (node (lf 1319057) (lf 10201137176) (lf 1319057) (lf 1319057)) (node (lf 105015642742935) (lf 981890277923356724) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 828759099197227040) (lf 52233044189211) (lf 52233044189211)) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 15033172020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 8412580091001303466042) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401323032608) (lf 3506485)) (node (node (lf 25841275035683) (lf 139653010145376) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217785703672605851654) (lf 9150593979034708475980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857051963562) (lf 3391845))) (node (node (node (lf 13221798021) (lf 112155286634507) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 7527109346167288709164) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322190992) (lf 8781388846397831544844) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2039929)) (node (node (lf 14161240211) (lf 1026904284635496472) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1026932871938015284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867162) (lf 7674701308757696561188) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303)) (node (node (lf 14966579355) (lf 105565599039546) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 8265123232001670463546) (lf 106115691389105) (lf 106115691389105)) (lf 1876195) (lf 3375425)) (node (node (lf 162730942472228) (lf 1026915279751708712) (lf 162730942472228) (lf 162730942472228)) (node (lf 14698520779) (lf 9371981937213971415130) (lf 14698520779) (lf 14698520779)) (lf 17114718383) (lf 3391859))) (node (node (node (lf 1269899) (lf 119852807651339) (lf 1269899) (lf 1269899)) (node (lf 3557187619) (lf 9371864818334892130348) (lf 3557187619) (lf 3557187619)) (node (lf 51132995624981) (lf 6051252713483388846100) (lf 51132995624981) (lf 51132995624981)) (lf 2105565)) (node (node (lf 10256524826167014998022) (lf 426024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 1035953265466703924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 891813893100847152) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (lf 13134604257418382180388) (lf 3195211)) (node (node (lf 26941055131685) (lf 981884780365135912) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 134702523744288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1712305) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 1138740) (lf 286739) (lf 286739)) (node (lf 846773498580123812) (lf 1026943867054456872) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 1103512763743715396) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1695889) (lf 981896874993221643) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 864793387331960884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 828750302701420570) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 17249067257)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (lf 17114587355) (lf 3391789)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 1026943867054456904) (lf 125908377182403) (lf 125908377182403)) (lf 16711999717) (lf 3162463))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 1035922479140732972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 6051225687487578062860) (lf 53331750395977) (lf 53331750395977)) (lf 8523800679)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 1116998268757737524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 909828290536620064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251)) (node (node (lf 6375612447) (lf 17046683700) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751548590) (lf 981886979388538938) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101305041) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 136354877866086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126457663250626) (lf 9372062994310682837068) (lf 126457663250626) (lf 126457663250626)) (lf 1639370194458083372) (lf 3539301))) (node (node (node (lf 10268844165) (lf 139646432772107) (lf 10268844165) (lf 10268844165)) (node (lf 1369129474381430824) (lf 9371783753541599313964) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107586627) (lf 7453250294686092181516) (lf 6107586627) (lf 6107586627)) (lf 25233924212)) (node (node (lf 46732801122323) (lf 9371765728147973521432) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559979) (lf 981901273039798324) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 828755801064947750) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 35736342749209) (lf 119859250413626) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 9371972912422530613306) (lf 106115288670369) (lf 106115288670369)) (lf 15504007363) (lf 3522881)) (node (node (lf 10994466657705893576714) (lf 100059182432296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 9372063005305799114848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718415) (lf 3375481))) (node (node (node (lf 1206988890263601156) (lf 139646432870411) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 8191093040436098662420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1810621)) (node (node (lf 12282159251) (lf 589864) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365676) (lf 1144040757645852724) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825498701915) (lf 882809992917844030) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 2886000675) (lf 14227767368) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9371972915721065496640) (lf 13624729795) (lf 13624729795)) (lf 1099004218327990436) (lf 3490125)) (node (node (lf 26941055082509) (lf 1026922976333217832) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 134702523777060) (lf 121509793849541) (lf 121509793849541)) (lf 974947) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 12886040640) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 1117018059967332392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 6051198665889813790732) (lf 14027448523) (lf 14027448523)) (lf 1108019663920054450)) (node (node (lf 1433759) (lf 1026940568519524363) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 981886979388424244) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 7453250302382673575962) (lf 2040033) (lf 2040033)) (lf 2105593)) (node (node (lf 10404368998033136959498) (lf 139649520484396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 8412697182392592056374) (lf 106115691372703) (lf 106115691372703)) (lf 17114587343) (lf 3178801)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1117019159478976584) (lf 125908377182341) (lf 125908377182341)) (lf 16040878283) (lf 3318163))) (node (node (node (lf 1220741) (lf 15435874315) (lf 1220741) (lf 1220741)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 7305604284502109274124) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2040055)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 119852807815220) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 828755800930730020) (lf 122610379350219) (lf 122610379350219)) (lf 3178765)) (node (node (lf 6375596055) (lf 112162400469046) (lf 6375596055) (lf 6375596055)) (node (lf 9371806279240076607646) (lf 7822338323837052616762) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101206689) (lf 3391803)) (node (node (lf 100067236438178) (lf 819749693805658152) (lf 100067236438178) (lf 100067236438178)) (node (lf 180325276262468) (lf 9150611997831264501844) (lf 180325276262468) (lf 180325276262468)) (lf 1648378493358686254) (lf 3195245))) (node (node (node (lf 1245316) (lf 954857684640038919) (lf 1245316) (lf 1245316)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 909828289194442764) (lf 14295916739) (lf 14295916739)) (lf 1007707)) (node (node (lf 10182981044251920580612) (lf 7822284261949826400280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276715) (lf 1144030862041055284) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 891813892429758502) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 1297089473536073758) (lf 136351925076026) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602264933595545760) (lf 7822338327135587500096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1876069) (lf 3162439)) (node (node (lf 102815948431523) (lf 112155286732840) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710789) (lf 720657312494387220) (lf 59928551710789) (lf 59928551710789)) (lf 2105583) (lf 3473785))) (node (node (node (lf 95117487743109) (lf 954863182198259723) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 855785094202769428) (lf 14295802005) (lf 14295802005)) (lf 14093884496544902529118)) (node (node (lf 18143619768341) (lf 15033172008) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244511) (lf 8412553067204515938358) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 909834889216999492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 12013838499) (lf 15435874376) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1026932871938015304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13208400242012121219110) (lf 3260753)) (node (node (lf 11068532859376786292748) (lf 1144019866924613672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301325) (lf 1103503965503078436) (lf 121510062301325) (lf 121510062301325)) (lf 1007699) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 13690830859) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 837764092583641132) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 828743704692031500) (lf 13893198023) (lf 13893198023)) (lf 958517)) (node (node (lf 1187981) (lf 10200973336) (lf 1187981) (lf 1187981)) (node (lf 135802505339063) (lf 1144016568389681204) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852185) (lf 7010501426313609642016) (lf 16711852185) (lf 16711852185)) (lf 2105537)) (node (node (lf 837756402512576650) (lf 589876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309487) (lf 9371972910223507357750) (lf 105015911309487) (lf 105015911309487)) (lf 53332690051105) (lf 3375413)) (node (node (lf 125355399856260) (lf 139652607492186) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276495052932) (lf 8265123241897275113548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15973761226) (lf 3490145))) (node (node (node (lf 11074117765) (lf 17046683659) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 8412535047308448284716) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 6272631652368769122316) (lf 15101206733) (lf 15101206733)) (lf 17114783927)) (node (node (lf 10403111059) (lf 774702702281457688) (lf 10403111059) (lf 10403111059)) (node (lf 136351858475160) (lf 136347495497780) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 882806693040783396) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 8043735281518988918842) (lf 175926223028256) (lf 175926223028256)) (lf 6913040483) (lf 3277119)) (node (node (lf 1035927981531652258) (lf 918828887084204072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 8486511200076538052698) (lf 120410416455883) (lf 120410416455883)) (lf 1958095) (lf 3309935))) (node (node (node (lf 221195) (lf 100059182432267) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 1144008871808401452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 7453376395475658784780) (lf 1728659) (lf 1728659)) (lf 958573)) (node (node (lf 116558434312338) (lf 8043735262827291246616) (lf 116558434312338) (lf 116558434312338)) (node (lf 855787295844221098) (lf 1144034160575987764) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 1071957877524906022) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 123708011454609) (lf 116561118134336) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (lf 13134604257418382426180) (lf 3293511)) (node (node (lf 12550791339) (lf 126450682724392) (lf 12550791339) (lf 12550791339)) (node (lf 59928551661581) (lf 1103472078725873686) (lf 59928551661581) (lf 59928551661581)) (lf 17248936113) (lf 3219847))) (node (node (node (lf 774698310208405636) (lf 954865381221548043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703188) (lf 837769590141796404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728663) (lf 936849887495585812) (lf 1728663) (lf 1728663)) (lf 141304358887615)) (node (node (lf 1253527) (lf 11543150636) (lf 1253527) (lf 1253527)) (node (lf 69823350956079) (lf 8412580088802280210486) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195727) (lf 936859785516154954) (lf 123710025195727) (lf 123710025195727)) (lf 3375401)) (node (node (lf 15235080355) (lf 119860458373196) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1026937269984591944) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3424597)) (node (node (lf 103915728511147) (lf 1117004865827602472) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769868) (lf 134702523875376) (lf 990906280989769868) (lf 990906280989769868)) (lf 679987) (lf 10201686040))))) (node (node (node (node (node (lf 155659) (lf 11543085067) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 1008926169741606952) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 134705074077790) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 1187979) (lf 1144016568389681163) (lf 1187979) (lf 1187979)) (node (lf 65425170161687) (lf 1026920777309929524) (lf 65425170161687) (lf 65425170161687)) (node (lf 1630359) (lf 828753600967917590) (lf 1630359) (lf 1630359)) (lf 1153061708849987774)) (node (node (lf 1319065) (lf 112161729380396) (lf 1319065) (lf 1319065)) (node (lf 96111964126363120197550110) (lf 8412634131997808754742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 140202833862863) (lf 3195179)) (node (node (lf 29139809902627) (lf 139651667968076) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926090784102505085681668) (lf 1026940568519524424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805189808295) (lf 3391835))) (node (node (node (lf 1089541) (lf 14630469639) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 981879282806980652) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 7674512144379207122956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817079)) (node (node (lf 1450129) (lf 112160387203096) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1008911876090232884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 855785095008075808) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 2214846491) (lf 15301640244) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 9150449853951027707962) (lf 140200551833775) (lf 140200551833775)) (lf 15101321437) (lf 3522869)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736546106405347334) (lf 9150611993433217990732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315693645) (lf 3424613))) (node (node (node (lf 188423) (lf 116553870016519) (lf 188423) (lf 188423)) (node (lf 35737416622121) (lf 8043618180232095678508) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (lf 206716307161204)) (node (node (lf 7748434236364146507923) (lf 6863008534118911098904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1035940071326974004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253801626) (lf 8191210142822503530532) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 12819095703) (lf 12482838586) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9371927876426256826426) (lf 106115691323553) (lf 106115691323553)) (lf 15369789635) (lf 3408193)) (node (node (lf 1400875) (lf 1035922479140667432) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 9372063002007264231514) (lf 13893198019) (lf 13893198019)) (lf 17114718439) (lf 3424627))) (node (node (node (lf 1400971) (lf 119856096297012) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 8043735273822407524396) (lf 3557187603) (lf 3557187603)) (node (lf 51132995510293) (lf 828750302298767380) (lf 51132995510293) (lf 51132995510293)) (lf 2105533)) (node (node (lf 10256632915856606773254) (lf 12214255656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 1117018059967332404) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329612) (lf 909828291610361904) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3326235)) (node (node (lf 2617548835) (lf 136352327729216) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (lf 15369789605) (lf 3342667)) (node (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1103473179177041956) (lf 114912724082885) (lf 114912724082885)) (lf 17248690353) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 1117015860944044072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 1302667) (lf 1026932871938015243) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 102259413696564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 7453223280784909303834) (lf 1843413) (lf 1843413)) (lf 2105599)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 9150539923744552026166) (lf 106115691405471) (lf 106115691405471)) (lf 14967070879) (lf 3440941)) (node (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 1035951066443415624) (lf 125908377247941) (lf 125908377247941)) (lf 2040039) (lf 3244383))) (node (node (node (lf 2483200005) (lf 15033524320) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292552) (lf 6125012663782550487052) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8523800631)) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 1144019866924613684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 936849888300892192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751548574) (lf 1026922976333332538) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101304993) (lf 3506487)) (node (node (lf 88859811120685952352403462) (lf 139653412798566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8412697198885266473044) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 3359079))) (node (node (node (lf 10201727108) (lf 819749693805658123) (lf 10201727108) (lf 10201727108)) (node (lf 106114751783085) (lf 864785691287486508) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 828759097855049740) (lf 6107586579) (lf 6107586579)) (lf 2040055)) (node (node (lf 46732801155093) (lf 7084387477402337886232) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 1008922871206674484) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321755) (lf 828759099599880230) (lf 6510321755) (lf 6510321755)) (lf 3195157)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 9372062984415078187066) (lf 141300197630113) (lf 141300197630113)) (lf 15504007331) (lf 3547567)) (node (node (lf 10994520702000933650442) (lf 102258474123304) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 9372063007504822370404) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 3408249))) (node (node (node (lf 1207006482449645572) (lf 139647305891892) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388643) (lf 8486484153190006341676) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 8781388850795878055956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140753864720572)) (node (node (lf 12282224791) (lf 13690830888) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1144050653250650164) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 891817192172601406) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 87650737709102135901454371) (lf 14630469704) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15235342531) (lf 954875276826345544) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3178833)) (node (node (lf 59926672416805) (lf 1144016568389681192) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1103486373316771876) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 589831) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1144039658134208552) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 6124985642184786214924) (lf 14027448519) (lf 14027448519)) (lf 991349)) (node (node (lf 1695903) (lf 1144039658134208523) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 1008908577555300404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843353) (lf 882806692369694746) (lf 1843353) (lf 1843353)) (lf 17249018081)) (node (node (lf 120407194820755) (lf 12214255668) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117047) (lf 8412724203990356328502) (lf 140200686117047) (lf 140200686117047)) (lf 17114587295) (lf 3211569)) (node (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839618) (lf 8265096220299510841420) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040878251) (lf 3342687))) (node (node (node (lf 1351813) (lf 16643981319) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 819749695013699628) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7453178237092054122508) (lf 123709085573325) (lf 123709085573325)) (lf 16712130743)) (node (node (lf 5570207763) (lf 774702701744554008) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897432) (lf 123151745351732) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610379350171) (lf 7453250307880231714852) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 8043699252721969889338) (lf 1581121) (lf 1581121)) (lf 141302345375905) (lf 3440955)) (node (node (lf 126455515504802) (lf 837764092583575592) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 9371972926716181774420) (lf 1663051) (lf 1663051)) (lf 1648386740299874350) (lf 3244397))) (node (node (node (lf 1245328) (lf 954857684640038923) (lf 1245328) (lf 1245328)) (node (lf 12953460909) (lf 9371810775139363586092) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 936849886958714892) (lf 14295916691) (lf 14295916691)) (lf 1007675)) (node (node (lf 117108257235091) (lf 9371810764144247308312) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 1008926169741606964) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 909828290939273254) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595480224) (lf 8265060184905422045248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 59930162520133) (lf 3211591)) (node (node (lf 11611234467) (lf 116553870114856) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (lf 1958097) (lf 3506553))) (node (node (node (lf 112709673787525) (lf 981884780365135883) (lf 112709673787525) (lf 112709673787525)) (node (lf 837769598262853778) (lf 8486529189186280128556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 882806691967041556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529086)) (node (node (lf 153933775577110) (lf 15301640232) (lf 153933775577110) (lf 153933775577110)) (node (lf 69823350956091) (lf 9150422830154240180278) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 936856486981271620) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711)) (node (node (lf 15235063971) (lf 16643981384) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (lf 15504007367) (lf 3342673)) (node (node (lf 11068532857727317475340) (lf 126450682888232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 1103512761596231716) (lf 121509793800333) (lf 121509793800333)) (lf 1007667) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 13691347020) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 864785690750517292) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 7010429357724455305228) (lf 14966972619) (lf 14966972619)) (lf 2040053)) (node (node (lf 10805715085) (lf 100065759117336) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 105557948629044) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950489) (lf 8781388857392947822624) (lf 16711950489) (lf 16711950489)) (lf 17248821441)) (node (node (lf 981871590588432522) (lf 13690830900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911309471) (lf 9371981917422762115126) (lf 105015911309471) (lf 105015911309471)) (lf 53332689952801) (lf 3391797)) (node (node (lf 1026915284114751620) (lf 125359358771296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276964839556) (lf 8412697194487219961932) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15973761194) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3489988619) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 9371765739143089799212) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 828752500785184780) (lf 123709085556881) (lf 123709085556881)) (lf 2023655)) (node (node (lf 12013723795) (lf 8043555118842196099096) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780440) (lf 139646433034292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 891813892295540772) (lf 122610245001371) (lf 122610245001371)) (lf 3326221)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 8265096210403906191418) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6913024067) (lf 3309887)) (node (node (lf 26940786663461) (lf 954857684640038952) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 9150593986731289870426) (lf 13893214411) (lf 13893214411)) (lf 1958063) (lf 3342703))) (node (node (node (lf 352267) (lf 102258474123275) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8781559983183671934988) (lf 14698569923) (lf 14698569923)) (lf 893021)) (node (node (lf 954846693886673028) (lf 9371900836136794882072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844221082) (lf 1026943867054456884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853197) (lf 828759099868315690) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 1008894837821472912) (lf 119859653066816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 8043735284817523802176) (lf 5033730115) (lf 5033730115)) (lf 13134604257418382426148) (lf 3342663)) (node (node (lf 12550758563) (lf 136347495333928) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 134702523662358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040730801) (lf 3375485))) (node (node (node (lf 918813498284261508) (lf 981886979388424203) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716796102272647188) (lf 864791188308672564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1827015) (lf 999900282278887444) (lf 1827015) (lf 1827015)) (lf 140204310388927)) (node (node (lf 12416393367) (lf 100067101294636) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956063) (lf 9150449851752004452406) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862875) (lf 999913478834339920) (lf 140202833862875) (lf 140202833862875)) (lf 3408169)) (node (node (lf 12013887651) (lf 123158993305676) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1035944469373550664) (lf 55530505183301) (lf 55530505183301)) (lf 16577781959) (lf 3473749)) (node (node (lf 97318390292621) (lf 981901273039798312) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 134702926594110) (lf 990904631520952460) (lf 990904631520952460)) (lf 111830139851395718072385586) (lf 327687))))) (node (node (node (node (node (lf 286731) (lf 425991) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 1035947767908483112) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 134706147819630) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 1302673) (lf 112155286896647) (lf 1302673) (lf 1302673)) (node (lf 11437260579116744491030) (lf 1116992771199516724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161600663) (lf 855785094336987158) (lf 14161600663) (lf 14161600663)) (lf 1153061708313116862)) (node (node (lf 12416458905) (lf 116559775957036) (lf 12416458905) (lf 12416458905)) (node (lf 96114251522628260181950494) (lf 9150503894947532996662) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862815) (lf 3260715)) (node (node (lf 55528894275619) (lf 119860995244116) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1117012562409111624) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694) (lf 3440987))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 1008900880973856812) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1026926274868150324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 882806692772347936) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 2214846487) (lf 15435874356) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 918836583665827898) (lf 140200551833759) (lf 140200551833759)) (lf 123710025212113) (lf 3359031)) (node (node (lf 56628540153895) (lf 136354743648356) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 9371972922318135263308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315693613) (lf 3457381))) (node (node (node (lf 319495) (lf 116553870016523) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 8412553061706957799468) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7453232280287582666764) (lf 6107603027) (lf 6107603027)) (lf 206716307161204)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1117004865827602484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 990912328639266970) (lf 8191246171619522560036) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455)) (node (node (lf 14966841503) (lf 112162668904506) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744817) (lf 8412724206189379584058) (lf 141300197744817) (lf 141300197744817)) (lf 15369789603) (lf 3440961)) (node (node (lf 32438747504683) (lf 1116987273641295912) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698537163) (lf 9150612004428334268512) (lf 14698537163) (lf 14698537163)) (lf 16040911055) (lf 3506547))) (node (node (node (lf 1663115) (lf 123154631229492) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509879364) (lf 828752501322055700) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007261)) (node (node (lf 10671562903) (lf 12482723880) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 1144039658134208564) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 936849889374634032) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 2885984291) (lf 139650862661696) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 9371954901322555981888) (lf 14161584323) (lf 14161584323)) (lf 125909316706469) (lf 3391821)) (node (node (lf 24741897609229) (lf 1144014369366392872) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 747687706351681572) (lf 121510062301387) (lf 121510062301387)) (lf 140753461969072) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123788) (lf 1144037459110920232) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 1433739) (lf 1026937269984591883) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 918836583665713204) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2040021) (lf 828753601236353050) (lf 2040021) (lf 2040021)) (lf 17249067233)) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117051) (lf 9371900852629469298742) (lf 140200686117051) (lf 140200686117051)) (lf 140202699612367) (lf 3457325)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1035953265466703944) (lf 117111747289221) (lf 117111747289221)) (lf 2040037) (lf 3277151))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 1144008871808237612) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252525640) (lf 6272586616372495335436) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 7986798647)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 112155286896692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 999900283084193824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 6375596059) (lf 105565330604086) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 1035930175722291258) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709890896033) (lf 3522871)) (node (node (lf 127005875298467) (lf 139654620758136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477224663142154308) (lf 9371927890719907987540) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 69826438291535) (lf 3424615))) (node (node (node (lf 10201727108) (lf 837764092583575563) (lf 10201727108) (lf 10201727108)) (node (lf 11879702701) (lf 7822284272944942678060) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 855785093665898508) (lf 1745107) (lf 1745107)) (lf 2039993)) (node (node (lf 46732801122309) (lf 8043618169236979400728) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399648923) (lf 1026937269984591924) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 855785095410728998) (lf 6241869909) (lf 6241869909)) (lf 3162391)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 918839882200711232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859779) (lf 3178821)) (node (node (lf 102816082665643) (lf 105557411659816) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1103463281961631756) (lf 44535388921925) (lf 44535388921925)) (lf 140203773452495) (lf 3424633))) (node (node (node (lf 9887797121270128132100) (lf 837769590141796363) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 9371927868729675431980) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 828753600833699860) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2089087)) (node (node (lf 819742003801809042) (lf 14227767336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 909831590682116158) (lf 69825498701855) (lf 69825498701855)) (lf 3326241)) (node (node (lf 11208532131) (lf 15033172040) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 981896874993221704) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 3211601)) (node (node (lf 11068262641749675245580) (lf 1008911876090232872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 855774097408770084) (lf 121509793849485) (lf 121509793849485)) (lf 974899) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 589835) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1144050653250650152) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 6272559594774731063308) (lf 14966989007) (lf 14966989007)) (lf 958565)) (node (node (lf 1695919) (lf 10200875032) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1026922976333217844) (lf 105015777091751) (lf 105015777091751)) (node (lf 2039961) (lf 909828290133966874) (lf 2039961) (lf 2039961)) (lf 17249018049)) (node (node (lf 120409073901723) (lf 12482723892) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117039) (lf 9371954895824997842998) (lf 140200686117039) (lf 140200686117039)) (lf 9371954918371161129118) (lf 3244337)) (node (node (lf 94569074278532) (lf 126458467762266) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284410613892) (lf 8412670172889455689804) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040681643) (lf 3408225))) (node (node (node (lf 1613957) (lf 16643981323) (lf 1613957) (lf 1613957)) (node (lf 12819226795) (lf 7527091331768779194412) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 8781343810401557757964) (lf 14027448525) (lf 14027448525)) (lf 17114783975)) (node (node (lf 1812127763) (lf 83566373699608) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 125351037042740) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 828759099465662500) (lf 121510733439179) (lf 121510733439179)) (lf 3244301)) (node (node (lf 10805829787) (lf 119858981978166) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 8412634134196832010298) (lf 35738356162593) (lf 35738356162593)) (lf 9445746397716005126304) (lf 3506491)) (node (node (lf 126456052375714) (lf 864785690750451752) (lf 126456052375714) (lf 126456052375714)) (node (lf 99739700883462732043010058) (lf 9372062998708729348180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1958119) (lf 3342701))) (node (node (node (lf 1138699) (lf 981879282806915083) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 918828887084433452) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 999900281742016524) (lf 1794259) (lf 1794259)) (lf 1007725)) (node (node (lf 117108257235077) (lf 918817891968155672) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1026940568519524404) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 936849888703545382) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 106113677861009) (lf 12885491776) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 8412634137495366893632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 59930162520101) (lf 3227975)) (node (node (lf 12550774955) (lf 119852807651368) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 134702523645972) (lf 59928820162629) (lf 59928820162629)) (lf 1958065) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1026920777309929483) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 9150611975841031946284) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827027) (lf 891813891221798932) (lf 1827027) (lf 1827027)) (lf 14093884496544902398014)) (node (node (lf 153933775577108) (lf 16643981352) (lf 153933775577108) (lf 153933775577108)) (node (lf 35738356211759) (lf 8043645207327418089526) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382577569822) (lf 999906881764573252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863)) (node (node (lf 11476983971) (lf 17046683720) (lf 11476983971) (lf 11476983971)) (node (lf 46734143692867) (lf 981901273039798344) (lf 46734143692867) (lf 46734143692867)) (lf 15504007335) (lf 3375445)) (node (node (lf 11068532859376786243596) (lf 954875276826345512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769924) (lf 134702523793446) (lf 990906280989769924) (lf 990906280989769924)) (lf 811091) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 94562832252972) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 7231790286609372577804) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 918839882200645684) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475966616) (lf 828753601639006240) (lf 136354475966616) (lf 136354475966616)) (lf 3162371)) (node (node (lf 981886983952621706) (lf 14227767348) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200551866551) (lf 9372062982216054931510) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 125355869642884) (lf 126458870415456) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 9150566957436944203852) (lf 1630279) (lf 1630279)) (lf 15973564586) (lf 3539297))) (node (node (node (lf 11074183301) (lf 102258474024971) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 7084387488397454164012) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 7010501415318493364236) (lf 14027432081) (lf 14027432081)) (lf 16577781943)) (node (node (lf 14161207443) (lf 8412490000317058220056) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 954875276826345524) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 936849888569327652) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 8412670162993851039802) (lf 175926222913568) (lf 175926222913568)) (lf 6913024035) (lf 3326271)) (node (node (lf 1333091880732508196) (lf 981879282806915112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 9371954915616207143002) (lf 120410282221763) (lf 120410282221763)) (lf 17114718439) (lf 3482023))) (node (node (node (lf 614411) (lf 105562444922932) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 828744804740546580) (lf 14698569875) (lf 14698569875)) (lf 1711434936395595868)) (node (node (lf 116558434312324) (lf 8486484142194890063896) (lf 116558434312324) (lf 116558434312324)) (node (lf 855787295844155546) (lf 1117015860944044084) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305045) (lf 882806693443436586) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 1008911880453079192) (lf 123158187999296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033746499) (lf 8265096213702441074752) (lf 5033746499) (lf 5033746499)) (lf 13134604253569890156580) (lf 3457353)) (node (node (lf 6862972516324592599178) (lf 139646432870440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344237589254090412032012) (lf 1103489670912180246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105553) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 1008908577555300359) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387172460461588500) (lf 100060390408244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023647) (lf 828750302432985110) (lf 2023647) (lf 2023647)) (lf 140203773386943)) (node (node (lf 12416393365) (lf 102266124582956) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (lf 123710025195679) (lf 3457321)) (node (node (lf 15235113123) (lf 125358016593996) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1117009263874179144) (lf 55531042054213) (lf 55531042054213)) (lf 15503777959) (lf 3490133)) (node (node (lf 103915460059301) (lf 1008922871206674472) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989720716) (lf 134703329247300) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023669) (lf 327691))))))
set_option maxRecDepth 524288 in
private def p27353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c963a687248e031d3438046dd8e9a1b723cdc79d0f351e263ce87888eff1e743bf476b8f3a1daa3d6c7bf0f611da63df87688ebf1efc3af47a78f7e1e9a388c7ed0e2105b63f6816c8e831fb43d645ab8e8216aa3dcc7410f791e563a087948eeb1d043ba47518e821d423c9c7930f751e3e3dc878e8ddb1ee437646f18fb61bc232fc7e90cbd1f063f3865e8f6f1f7c32f47b58fca197a3d9c7e30cbd17f63e385fc8e231f042fe45ab8f6e16aa378c7b30b551a9e3da85aa84571c44115416d8de205b2007c6a7001d1a8e351800e8d3f1a7c0074e17824a385a6dac61b1b6935560328d549a8b01946a243cb80ce0f2a040c0610101077e03281de9a270194689407d80c201f203dc06100f501fe030807e8ad7187c2b544758c4211d2682c0631a090476031811c8237018c08d412180c60482692c0351a4938760538da49c3700dc3c54e198d1e19b2026c0310099385e02d80b3022138562a780228e1f1c843df870e9c270ba41054e1181f2014a707c76d0861383617382de9c17145c704c457098d381e2dc87078d1a1a1a371c7070dc51cf63c9873c86af198c3358350869f0d5c332834e8ecb1d043b24d41806a3502702c0b101e60382701c139013138062bd81b48d8b05bc0cd408381061b143dc878f09e5347601b8d1c9bff105c2f34dfd8d8a020a6fdc01500a137e60568df7882e02626facda700dd37ae49682f912851afe0418deb0d7d37ce3aa87638fb61d8a6f8c065045a02626f7c257013137b611780989a4f14646934deb8fb21db42174de9887e02626f3c0a104251b2636480829bcb19c427b4de38ce20c1a6f0c5890335348e28e8d229bbf1afc0414ddd8b1206620cfc19f0355376e32782b88f871f843e185fc9bb30bd44a04dd7866e092a6ccc51d08651cee3dc873a8dc31b4c37046a1801e020c6cc86a08ebb1d043ae4da79b4e020a6eac03b0402374e0b881968d831b040414d23810610cc69186be9ba309541074dbb8c2a36ea37fc6ff0fa5373e123833e9b9b0bd419c46ff8f7e1bfc0df4dcb8fde1cce3f087329b931b4c37547078f721c1a6e3c7750e821af2384c03f01b11aee38487930d7537163e787469b8708bc0d946478c8e370632f87cd0fc21f7a6dfc7bf0dfd192630a8447099e1922356c6ad0efd36f66a585209b77189432347858fc21e123e7c7d10f9d1b1e36380828ef31f843bc4db98c36098413d4db78876179a6dac26104f136ce0a083329b63099c17f82c48fd71fb43f58d7e9b3b026c6ce4d8f810e02346c74299828a0a6407747058396020c6cc87048e071f64381404d813601326d7c03500a536b605380548de71f243794dab8066014a071c04501c51a9602286a48e631fb43984d918c3609e46be86468e2b1c1438a82488d6b1f6c35a4d159b220922358c5fd0cbe34543e046778d6219da6d4c7db0e09369e35f87d90d6536760308d9c8d871b0c04147578f921d5a354c6a90491369601a80508e2b1f6c38a4da3806601326d0c0670e33104c04c46d38f921b4a352c0830d861a9436980e48d531aa438c4d9f80c2363a367c7d90d9d3676018807a9b371ee437146df8fb61b7a3a9c7d90ea536663ed86c09b2f1b9c0a84d95810e096a6c9c0830d861a9436980e28d9b1f6c36646f78d521bda0cfc6f701061aa43634199833200540cf411f80c6047a6c8c0830e261f6435f4d8f807201ea6c6c08701120cca6c5c6250cea362668486449b0f005c01081969a3f00dc68f46b18fd61ac43eec7dd0cbd342e21383f68247018c091432d8c4a342a195c32d01260caa6c2c095065d1cbe34685bf0d051abe357872e9ad335a43984d8382f205ec309464988d21dfc32486ad8d5a1f526c0c6270c8935fe3128d6c9ac335843984d7d8f9a1c763f0871c8d571f3c3558747067135ee12083389af31e6c3568749067535de69780229aeb18b433b4d73829e0cea6b8c7430e4f1fb43934d6f8a3e1de43f087969adb194433b4d6b8fd635a63f6871a9a6309ec38fc65f1a621c7a3e2c7c50bf9359e21f85e68ef71f443bd4d658c621a0a36dc6ad0db5358e3c4879d0e6d1e0e3f687829ac31fb43e54d5f8152096a6aec6ab0e560a2a6adc7d10e3d356612c8d5784a202626aac23703bd354e271838d07ed3546223844d070a003c3a787d90d3d353e26e83c307ed353628f8d4b8f9e1f443cc4d498c5a0be41444d478026007c1cb417382e605c41704d4582e207fc0ef4d43861e0b726a0c0a5009934fe17482e5148534861b58d209a7b0b9c1704d3b8d2234e6174866c82bb022c04a815c8dab1ee436a4d37883615f61d585750afa184a69ac6170ac634ce32f87a51a631f443f14d2f82e605d43094d2d8c9e041c24f4d2b88460262694c4e107f5349e20084308f17028c082804e82c31f643c5415f82c2021c0af4d25814a0142691c7d90ed93486033841b079514d629a852f0cd9346e03383651a35347e05380509a3b029c0274d1b87ca104c1e54d198cbe0ce43ef87e10e89345e254865f0f0634563f687dc9a2705dc0ef4d118c2a191c2ae87cd0f471f843d141f183e2197c38787bf0fc9343e270866c9a1b13342554d0b8c8e19d4684c7cb1a0f1fb43f54d0581860472325c6150c95340e30a86290c9134062298455004533fe32a826705de0b0a0ddc177046a06ea322c6150c89) (q (ReplayFast.packedGroup 6 0x1cbe31b872e9ec307ac6244f5f8316158a7aec7c10a413d0e2708f429eb717f47acc77f08cd3d5e2d686749eab1f3438e8db89ea7018400880650036066c1084f518aba3d3e3d387209ba30ba46e84f4d84be09ea7a5c7930d8d3d26042801100a10cb630a82ff06593d1e38f8db49e8b1f3438e8db49e87019c030843b07f53d0622384689e73019c03184db1e713cfe2348f3d84f63cee39287809e7311442634f378f6a1e9c2ad4f358a82184a799c2110022006c0cd4dd180c201946e84f318caa1e72797c06700ca3932145c62905153cb639987289abb35743f84f2b8c52099c145c28b1e531914793c6af0fad3c9603380631c113c8e13d8f178e4a3c5a790c7b10fe13c7e174825506b13a7e74f87b29da73b4c2334f1d8b72179a78dc6150c8a1f3478cc7a30f3a17c42ae4f178fae191278ac23502ee06d2789c22f1e193c463ee873105853c3e0be817f0c253c360b781b49e1718ac33a4f0982760262783c0a91e0b04f404c4f03845a07e4780c17103bd1fae3f587ca851f0f441e78c1e850f0a1c2f7828e8b0311f41b686810b020eaa77fcd9b0d7201b23e0c79b0f813bf603282370131364e0228d929df71a3c3404ef98a9618fc3094ef784a60ba477ac077041d3bce10b816703c6072a6fdc097011637ec0da4edb88363b6a778c14105ae08dc1944eef9ab61d1a776c30904d60b6a775c2ff1a0634246b64ee98a761572773c79b0fe53b9634b866c9dc7137c33640df8172046a06dc0df0026036a770c37508cd3b7e11b83309dbb08e46a24edb86d60eaa1cec27d0bf215821cac395002e0e7276cc6930cd93b5e01e83ed06ca0e5a76ac25f0e4a09e2769c77f0f813b4627584cd0a413b3e6838ec49d9b1de43d1855b1d9717dc23343e389ae0e041f14ec988a211d2763c2f5058d3aee26e86250a860f0c2608ebb0b353b162d686729d870e3423a4ec181d23afe320848a9d7b19041544ebb8b5a139c3394eb984be0be41454eb7871a15aa75ac3c31cc13ace39a8d5b1b713ac60eb8d3c9d5f139c2614ead8a86166a755c2ed05b93aa626e83c309813a9e3cb851e9d4b13ac2564ea38efe1f543224ea180b6017c73e84470f0e3a7e3bd84689d3b1f343224e9b8d3619b274bce9704f53a661ba855a8a8b151c2a280229d2f17bc3224e9588ae130a749c24f1bdd3a46173866c9cfb133c73e4e8f8b860262746cdc506753a2e176833a9d13075c2ce4e8783ae0b6a742c5b90d053a0e13082c89d031e1c3e786449cff105c22080989cfb111c2574db3846e0b5c6d94e7b80c2027404c4e798026065a73bc4dd098d39d601e807c9ce7009c022806b0f8a39c636786b29cdf086c19b830498bb15242cd4c5b98ba15bc62d4031806201f2736c5091cd7115c2604e69827e02ec08d4e678c721a0a71dc06b1c760542732c0a51cc700dc0284e6188ae136427c84c09cbf04dc08d46bb843e05ac35d46d780560f6403740c38236047c06184c08d531aa436b4e5d83c6343270ac5511c29396e31d8680869b13841fb4349869a0d243364e598f621e1c2544e57888e12a272ac4730735394e34d83529ca310143b04e4f8b961a02726c5b90b3d17962f2866c9c97025c2214e49828e0ca2723c4e30cd93916198826b05c10c3618680989bf308c40a38df89c87051c695400f82a21bb40074e4186b60e8271fc5bb013138f60a8806d1c771ad43744e3986ce0e6a695c23f1a5538de2a185a09c6b09841614e339b6a35a41614e3187b201b2717c0350212014a716c021033538ae0718e298daa003a20ac4150885389e2ef866c9c4b08243364e2386c60e5a710c19d1c3f00841cc4dc99b92038a6cbc7611b2d1b8607186e10225377e6ef83289c0b00c40284df59a5e06726f2c42106c60eaa6efc23f0d01375e1ad83a29b6318e43404d99825a02dc0714d8b804e01aa6bac67f047e0cc238ac2170e29354669985609a6f00740ce46bb80d61aec0e54d0d842e059c38ac71503951fb632f874b06750d9e1b483670c2519ee11f867b06611fa634786390a021a023f3c7270e351f9605584428deb1bd436a80e48fc7028403d47e18c820aba156c03101360142152c2a50c160ab23efc0591be9067e023819e8cef194433b47db889635423ecc36b1a6d1f462028d988f93086c6eb47c788223792196c65106591f160938e048f7f19546d847bd8ca2362a3ddc6511ae912c632984b0895b194c25644a98ca612a22afc6170abd158630b85608223016c08841a9808e06a2037c05900dd072e02e81ca8227016c08943a380920e8a035c05900d50ee602f83b8874301241d043a780920e9a1d2c049074906b602381ac8357011c0d540e5808a0392070c04501c10ede02f83b680db0164036407180b201c213ec61b04f909ee30d827a84ff186c13f446b8c3211aa237c61908dd11b630c846c88d3186423442798c3609e20e6c05d039919ce32886728587195416144af8ca612ba255c65309551ede3298d0c8593195416442c78caa0b1a162c6550589119e30c84668ceb194433a46798ca219e22b1c6170ac5156e30b855a8abb185c2ae47b18fa21f123d7c7d10f5d1cae3e8872a8f4b1f443d2479d8fc21eda3b3c7e10ecd1c2e3f0870a8d471f2435147618fb2377a34fc7d90d3d1d363ec876084571d34115474b8e9a1d2a39cc74d0e71) (ReplayFast.packedGroup 6 0x1ecc3d29014a1e3052483b4ed59daa197a877c2e504d60c2416e500184b643721b8c37106ca4002876c3970ad543ae874897909aa2622874c4d709a625f2873c03b00f9437e12f90dea1c71ea43d587250efe438c13e50e58482082a82ec38120293cfe79f905ca1c717ec23650e18c32370286fc18304f14376209841f0bcd436e0c68ee88ed710ac3b54d438c16350a86cc31f0c761a1286bc61b0c8d391608e8e44a1ab09ac18e82daa1a734f4868c2db02820472699cd330ab93f0612f8fc0a19f01e410750cda0a2203a616c05b00b220cc78a856f1859432e2a090c98c7a184a863c5e1042543160fd85e6a187422c32250c184ba425285fc6510f8142f604a8330a17717b46b650b98c72184a85bc49101b13b961748ee4a16b02e406c50b38c2a185c57250638d16418a858c2f91d193a9e3c28ea6a15f007c00b80dca15b033413d46958c3a1a5433650ab8bf609e2854c62d05f219d2850c31f2141429e74985e6a14b1a4434050a38c7a161a850c63b0d11427e6b48e349ac30bd46dd8d611c6935f66dc8d7d1b75427631b8586a0af415c3f8509b9ad619d284cc13f0176047282ec6450f9a1c743bc905ca12f17ec23450959f82192a849c7cd0c9542463ce87b30f9a356c74b508f8e3609e2674cce719461474674508d819a22ca845cfcf0f9942262238f66a10f111c7b386251d01421601182732107116c309508185da1faa83fc0cd114141f630680eb018941ee27587ea9db3187476c5079802e066a83bc6990a6d41d6751846e9dcb18747724d4b9a96192a839ce831ad236d27edcfdb1a053a367468d02a0e30e44837c1950ad541b630a861915a141ae09b8098a0d309548185067819a22aa63ecc7b18ca147463e4f3b88de3cec13f50658126046a831c6310d0941862a08f72a0bf415c39a505d88d217ec13d505b8ca218943234dc19b82192a82cc6250c522a2282bc7cf1b75160624185809dd718b4775476b86fa1daa695c0611a553fa60148fe89ed713747b54f7d8c423df2752c4cd1d491f1e09a87c6852705e4149502f880240ba82ac105205540a60a19028a00f050c803501d813e407278fc69b1e3d412617c87ba9aeb051c6ba4ea1899e3a823e2c0450f89350e1728d42a03f1a4482445778aee407a802c2372009414e3468f809acb1a2c6b24d13846a344a828c05b00ba3a0a827c6510f6941360c781f4a09709ac1535049862a3e5a823c18b0b4e3ba2822c01d0026066a149c293036d410e0b781b68cff108c0a3867f0a2d41062858e94a07f1a3c342503d899e135c4bd4d2b813634aa81dc0fb009940e604d8030a06f114426150358286037a819c54d004536263128d88a0631a6c2f3502f86ba0f3c1db502d8af21082815c0a300a9396e1978e5b065140a620e84bd0a2d409e2a783c10b354096812902711f6063448650278312062c492502591c223d40c788e2a047005c06c502183ae082a80fc6070c0218346c1822f036940760fe901b807a01ea80cc35b08061b5c35b87570741405e0528054a02b16942ad50138c4e14ec7c28644a023097c35841ab8ade06aa807c6b30e9a0ee2806c4e308e9402e267844708cd36266c486729c7b009c71e419f82ca067a7fccff90edd4026355864a8f831f042915007897a0472802c2cb1a89400e0938d92a003065c2b54fff8d1a1a026e4c151024e02c46e44ffd8d1a19b27fdc6090c220aba7fcc76307713fde0938ff58162038a035c1eb00d53fce26e83fa8a630fcc713452b8a5614c27f8c02700d93fbe30684749fdb127c7f5c4e3089e11d2298c5310cd93fa60f5806e9fcf13cc3ca86d89fcb1b243ba8430835305940d446ad8d5a192a7f1c60b09153f867a785629fbf071467f47eb8fd636ea0cfc1bd033d3f7613582dc9e83133c7a04f179e2e36e27edc7cd0e3a3d327ecc6450e221f2a7ebc7590eae1b54361800501c53f561748e9a9fa714ec2ad4fd18d363e0a7e7c71d04fd3f3630f866c9f973e143254ec3889e138c7614fc98c4a19ca7e3c3c30b353f1617a8d7e9f870d7c1db4fc18f9a3efe38e82789f7b124415f4fbb831a36d27aacf550c953ee60c785a70ac53ede26985209ebf169c7af4fb58aba17c43d94fb3819a11ba7d8cf4f04f13ebe17682ae8deb1bd40d64fad86723eae3a587f49f530b941aa4fa79e7636e27d2c4b9079539be0948e6e833f08640cf4fa384d60b9c16e41ab844e06aa7d0c03700a5108621083aa9f3f15242d14f9d8d1a393a7cdc3ed1f330d941e54f978c761a0a6f1c1350452378a7cac04502661b1a7c9c09d00f53e4622c83710c253e3e26e83bb1cd91b8609680b701e61b827a5cf4b0b653e361c9803f0ad53e2e0a78f899d1a192a6b1c5490bde17b462e859d076a07142548d6305853bb61728eec9f0f249445680cd13153e163e687a30ab53e0e172866c9f0316fc7bfc6370d013df62278f7b8c82184a7b8c5a51ee13de634e8d38873b0dfc1ce846b0bee17ec2b08f4f04f50e763be87810f4e1c941ce4f778bf209f27bac0e90c823dca79fc5ed0bde3cfa7b9c45709823b6c2454f7186fa156a7b7c13b1df93db61bf8ecc9dbb150c71b8edd0b353dae1e183fc8ed714ec2d2855b07ba1dac3d44f698a8607442ce4f67899a13ac25441f78b4e062c12381f69ecb0be419d4f63807a02027a3c61b1e8d))) (q (q (ReplayFast.packedGroup 6 0x6d4152521f8a8e487a925c5430ad546ae32091aaa1370bd484d8db4853b0a7430952498b7a08b42f3524789f23a52891d1231596134455f524584c248d2921c495057d2d163298655168949061c5845308e948fe2db859ca47b17bc6b6523b83c638d2909c1c51c693d86031806505c1337617a9212996733747b08cb2a447019c91152398a2e40a491bc14705b928c617c82f5146148d617a82c4811f0214047825aa4670a9c8c882bea46347ec7bdc4571ef548be70584c4a44f025c913422d845a08cc2ce522d845a077a8d7c087235d48ae12381c29b2b024c6ca52298bae3ab2913c08b04b538c60158e30a44b04fc05d80ee9cf3007473c522386ca008a910c36521ba0f2a90fc015004243b22dac5b50f721cfa90ec2550425486e2758d8886df0dbc1e5506d8c3641b290cc23b0369485e3168eb8a42b0bd419d5213a3123bbc6da52118a863ab42d0817123fd0efe1df83f6a36f0f247564ce999d20cdc8db520fa1ea1f9c75c51eb8c7e47ec3094afda3d62bf23e0c4d50f8148368ff8eaca4170624904c24703dd481e0c481bea40b06246da52039406402c504432f8112021c197520188ee11fc69750838c82420a8ffc5a10b7a077a323c615163a191a8fdc26d23f547f623d8612a3f709bc01151f9882e110a592c23d03692bf659282ff15f947de320845b04de184a8fac4e71b1147ce1309094a3e3190430882a6a3df3b0424f51ed85ea0b0a468c2ef11a147ae17c82f515e947a60768ebea3cf1cac3f851e584de0a9a8f1c45906e5427e6da82f5213d4786130825f15e13d167a28dba9ad735ac8544ea784ce069c6a4450389d63a9a186c50301da122a185c30b0619452e0c7914aa3bf09dc2364fe19fc209e28b6c18f22d9477604480870661476e58e8644a3b308c419851d7863e1cba8eac2f906712dd61c08b74a3a7140482951d19b8e10c27d5cfab0ce943c627390f096eb0dfc5ba51cf86fa3d7a21ec3810879473619085c30d05472e2828686887b0dfc5b74435887a10d404c51c98d360d52845c69b1ab20d62819d08b0ab9152e2a59032a38f0e1c23a4e21808638828dcc5a7237147163ba86eea387111c755c7cd0f961e146838eab095546e630b818f0f661e946ad827f04f2031c2fc91b908e947061da84a89b83134c30b8dc0a37f1a3434151bd8a261a028ddc68d1f2d3f663148fd8a15b097c856510f831e443a4dfc18d137d443e8878a2ea12f03343d98d310ef6425a8dcc3750ac135ae6b590f4a36f147467848b7831622da8dac37f2015469e1bf91a6a36735cc777827aa363069c2b951a7a34e1eda745c14f1d1544460669110a35f025422151ad88b242e2685c3b51a15416e30a905a9d4f133475384a8a357116430951a986f610ac6b7cd6f2015469e3c3877b201546962fd91749e7b033479e8f408f8310ac3e051a386ea402a8d0c29705b53b7e1708edf05b9467e3ce87ef0ce546763ce87ef0cf1466e21384e70a3d46660668f40a32f139c342433f829e0cfa8cac63922f51da63b4877c9d4718a4751519386f63a8e751900a9a9b353432247b7888e1eda8c8c0e90fc1463e00a8021072d46362f68ed29e6b187c79a4b7996da13545bc4b0b8c52189c585518b84be18a41445189848e0ce28c3d17f05b52c7631286290c4e2c728c2c2dd05be01948bf518380c6019416f5181889e42e28bfc27104e6008a698c61b1a61350e6a1917aa2fb1654309517b8d220c3c34251798c3e3ff28bbc6251e45412e320904a9f5b3eb433a5175831209e28b9cd2f032d45c6135831f05b545be0c490f4a1af18a486b51198ca6446287fc68b21fd424684885e90bea3c8a8b6cdbb22d734443e685f91f7d422e2f78fb09dab422c3254bbd8b4e3b525d1c18f031a27025cfcb9f09a213345d14b9f977a13545cf4f779ab63dda8b4c4eb20913b560c78ed4a2cf063c0c689c6a2cb26842668998a2c718546e051619246133449050918c2a4242589cb15099a2c4a8afc62109c63f428aec42b0a3d26fe0c789bea2b71334478515992ba13344af51578c2a191a8aac60f05b5430e31290c2a2a709ac7be515180820e628a7c6450c4a189c4d64ba98c4a189c5d4514d829e22c2505c1891415452e7a8827ea29309ac18d82daa28f3f0449d5145930613544d0514385f2340c85887cb0a36341c3dd5141933a13544bf513f89aa256289ec9a309aa261289dc92309aa247289cc4db08a244de021803f08e93aae6bf810b1d553b5630d8ed4a26b091c68c5133812a0472898c61b0f3944a68948986a25f0904355c6ab0c8944b62d682410bcd44ae6a68dbaa25313344c451278b4e1e727accf590f514496335811d05c126de0c7818d136d2e7626784d71739448e26784d7158144860d98586a23f0334234511d86fe119a88dc4cf133544662238ed29fb3097c7ec511787023b3288ac4cf09a6264a889c0cd1e7d391608e8e4505bd444679e846ea21f06344e44dc3802a370a886c63505660a9a885c4d312711d063a087caa21314ec3138d10a20f097c31787109af70bb46bd47c1829e1f0279ac6411e693b4e30c8ed2a20b03344514fc19f82340a881c4d312451b7621d853681ef1e0436e80f6a20318747e850ff8c621a0287ec24121f7109c2d685e6a1f3189c32350f7831e43d612f827886e3008400b8370a1e7) (ReplayFast.packedGroup 6 0x23464688a33147e0bfc52a48d1946228f41778a4a9197231446888d4918b23144654e059a062c6a590caf905fe2c826c5c2e72659237699588dc97bb226448380cd11f52f5e346926a97a3095499b8bd120aa2f8a5e8cebd0c42037412a861d1ce60a0415b8bd703c238145e88d8b26722f726c5cd8b26771adc3698ff69c0b095c70246c58c3e1b12739ce7304aa4ce60a486670cc203ec24093371b5a01347d08ff9180a14dc5e88c0307fe0f6428e897ca66f187499a4e7384aa18741568e73266b042415f5333802e0eaa739cebd0c4207845e88bdd1ce62f5c06ec10101b93fe630e8ff8a66348fc2c84ff9857e2ffa799c35d079e3fe479952918e06072a799c3cf252137c612b8e931be20184799532f831a225a75ec01304ae0142506c18d1419371e6e3842e9b270afc75e400d9b263f5c00683a0a65b34f40a082da8a5f14bc3f248c7915e26340668926918b2314463532ba11a24aa994c0a107e647e2992d325112d2bc617a82f915e14c9e26988eea64b23cc0a788e8a647145c0468098a64304246d64b618182046a5a0cb0f16820bbc5b049f1939e26dc4f8531f8b5207d252bc5a514ad4c76052931b8212015298cc3eb09663802864c44f21914c5e033806500c60b7c171866b0c22131a40ec82309ae134c40e8f4310594c56271838d07f948be1308f3c811b0244046806700c648ba7b0c2e51ec13e7e03380651f3d4c4e3ab9284a62309ac7b0530f80ca018c1358d3ca61b123c1cd530b80ca018c9854e0d80ca018c706530b85ca0b7a861c18d2185431633285b9218a49ea984c021003e09d27f7c4e3071a3fbc75b5307929a134c4a441fd85ce07f411882e102820262982c98f09a62682981c65d21054c06269898aa5ff252c2678948a5fb252c266894ca30b008c08c9184a5f713544a652f98a86007c0eb82731d1238dc69e841f02320f2a97bc06500ce38da837c39320dd4bd60eb82e72042084404f807c8a8f151c0c98eb6a5e7142c6d84fab85ea3eac90a526f85ea49bc90a4fbf89ce3aa2716c7a31f7e17e42af4bf18b4a40ca5f4cbf10bc62fa256ec9a9031a23e24ecc9d915ba062c5134ba3808638b41cd4a0b9746282c53852f1831a23ca977c18d11ed4bb62fc8278a5d7187c8124e9d8b4e3a72974c1d71dd94b9e0a38efca5cb01dc109474f8ea61d3a1f8c3f11ce94b8e0988ff4a5c314ec79b52df8a263e7296ec06500ce168296dc98f019a24a296cc63f055d4b5e210848aa5ab15242ce52d3831a3d128d8c62f23614b462a485c50b394b3e1778cff067243960e290e49c67098471952cd818e3d52766ce77206a130274ec18f2065387e7668e9c8367184c2c38d8303650a7e00a8e1e836708ec14f81b2a10706348194423a106008a119c423046549ae31c85150d093c9e17f862924d63c9c6dd52cb8846107462e5237828648da964c45706dd49ae0d3926a82a714740a952c7842e37f28b6c6250b4e45b2962c62109b619b26fcd0ff1bf235927e4c4eb1f914b0e30d8928a583136408e52bf8cd6083a50dca47143606344da52bd85fe099c161523f8a9248fa1a6c43b06994aee2db8c5ca57304a436452658c5e069c93249c7942627740c789c6a56f06240c58ae4a56b4ad4542818914754ad60c6818b143145ce01a917283b317240ec859ca5673c3c0ef52b182820b5c0614e01883a3e620bbc1771c014abe250811ca55b0da41cc52ab9e1e3552954c11b2543004c95052a784ce0b12952c14302354a8e02e805b185d06762b3819ca543007c1cc47518ea21af294fc99f115e053c4b1529d92ee25bc275896ca53724e447981a7133d08d60bb82350365037601980dca533259c4d1814f11654a5e20884070a3d38a602280470519038e14680e3008a38a294ac3c31ced4a4e26c84fd098508f611e81b8a2d7136c8205033a2d617ac819516ba2d619127ecc61b1fb1290e6da8a42a5231004217419d8086067278dc6171e3617ac2f48d3281c70a24146813101c53c867908d6ca51f18e4340850b251b10741e5528ba1ba16ec2cd51c985d209548e452898086488a907c62d241d35763168d5d0f751c6609b806301561c62943c1331fe937de05381471bed4a16204835f07414a0e0598125022505fe0ef817f0b35401e05d90068f8b3fc473887c4a503029c29491f8a4ff028420983e900fa005c1e5527d8a861672937d26f0e8949ee2dc859ca06f136c81b5197a32e148293cc2ed232d49de2a48e88a4eb0bbc936527389aa1e72938c3b50b3549be399926d84c20b123c8c73d0f2149ae1338288a4d3042c3df4dbd9b7a3602933c65504c21c42932c26705de0a22931c5b91d593a1e1738e86a4c33fbc2b551cd9d12075c8aa406b804e01aa125c21d04953fde0798ff6a2531a348e65115a22a44a2695c1471a5540861739020a48f13649234b458ca22d12859c61b2165404630d90109faf01147eb4d77806a35da893c617224d3b9e28f8ee71ad93c6630b8f18849b094c1268098a4bf13443d945d18c6e17443414e8f8a0e14da2e0c5c11d1d3c1e2828f9c846708cc783525d86320c5c04c525b89d61eea92cc59d1a26161a1fec06100ce0ff292bc06300ce131a841d1fb2105495614d8612a4a7184475e5119899e4462928c44708d9231617a88c496f32de426984d716e1493e2098442a49b)) (q (ReplayFast.packedGroup 6 0x169c4528899115609e439087a70abe0dfc24788a69157097412f8261113a227c0eb8e9105ce34f427084dd09c645c408588ab1152229c45984eb234d306e44b818d0b1a22bc349861d0c363ba43d587a70e961c043928db504f243d444f85f5113a1ed42658e911132091c903918903420bb4327904a9833187c8389230885310a4276912a851f150c149924b1ed600ec100828e8b9f49745eb85c08af715ec11e43538b9e1a02119c69106a60d441198682982f046c09081430981079602090af073501a603481e51965305655783811561304e04e807e98231a747c14c0f8b72407a606cddf0d092f3e0a2823b06512f3620983ca97871ecc2f8855a97830b9c0eb92f921a52efe17492c497771a643364bb98b722ed631c91be9737161c2d68d8897131684108841f1f352dae01081df0472409a588c3c31c992b6e2a88292941300ac77f8112940b051c39748cd83ae0b9c10848cba5823862462c18d04c23642448c6991a1d210634c8ee28f93186c68c475b8b6e49da39dc5bd1c7d1c7e1c7900c8e2f17c4688470f8cc60ffa371c7170e1e189c5dd872f0e2e281438b862717761cec371871e8eb3071416146e38c521c5c588870f064e0c9444886e30c46169c2d28a6b17361a3496f8e931ace2c8a39dc71715aa1c5c3138bbb21061c7e2c48bb88e2f1c3c37187e88e1f18942f785eb177e1c5c5e08adb1412063413c87210f4e157c3878b888e2f1894313858917851b8e37186250c4e16dc5e1470f86fe12345d746f7841a084c335859707f51b962f491628dc7189c2df89968db3007c81146b9819a248a2c2c9870aff033449045778afe3b6a27ac067083a3c12244c2e506a50ede592859c874b09541a843a38c3a18d434b910d05520d442bb91fc87433ab4956859a86db07bc387827886bb1cc490942a78e3e45ba14cc6e302250a5e0eb85a0852b008c2a881dd05270f0c2d0428f80f602846a7424b8c1e181c15341b7880a04d43b041ab847e3c220bdc8c511960be417f88cc800710141e884a702261b946cd87650d720edc001806c82f300f4911417787d201fa0b2c3bd18b903e628e84f48017377478940079b0606d2002c0051852001c610902d002e4cb2003c00518524c7460c817706ba309482a8c1101f2303409380450806001c0788fa11b5e307c60983ad02ca1b0c3ab8297074630540de800a82cb01744208c17037a1bda003d055182203e4606835d184a4c7460c81770806049c00393370019001e98e8c1902ee03e4606835d184a100c82a8c11024e002499b8fd6800b4c7460c800518420d74612824b182a3af40b2400586ba309420385ad263a30640bb9055182203e46068127183605e460a817b00ba017c02d8c171846303c76d856d000a001c60e847d050237b20bdc17b06ba309420380f9181a011498e8c1902ee415460881270d921e5460d851d1fca0f340db81ab184506de1ae8c25051e04247d04179979e15fc6fd829302f20db48d581b681f303e461280a716d503e682a8c1101f204ac613848918424c4c5e68c2281f303e45da8c1881f3161436c8bcf0532308460d80f9074a03bc029808b090e0a5400b857c85330a6460f80371c22306a14cc35b075a100c0bb8c1b0092415460885850db203e40778299050230741d087590eae1cec3618e6f00b64ce2125cca104950e8e20183ad1bad092e201901700aa014c14b8c19011200543ad821d036a1e4c2b685b282cb30841258dff02ca304a125c24b0e2e1d5c6508297880601547d080530112307c00a83ad06b606d42b683a284974154608824b0f920cd460e8c1b052e3e72739c363205937b67788db30d223dfa2c2c0132659160e2c185850c25348e33e917c8ebb1a04303859a8df304ac69146f7982a15ec78a429d880e08a436140bf84de02fc14e41ab9a421284279400b808e41546088fa1183e002c1d68c271082348a0b2cc1502ca30840d586f90de61bdc3ae840f044e15bc023905518220e9c0048ded184e3bbc3634deda0aa304409586c28017415460893131846107403386d9001630640528ded0bae30542b78c28801715b47398dff182606f460d8c15021201540298089001539ce82a8c111dde39cc0bb856d20aa30449898c23080601249908c170b2e30a42b78f1518294c8602e81e31a293f5e7eb83a08097012c15d531b844a001a720c3ad1c811bd604380548db3021c98d8c1a874b03e402a435da642306a141c6d90eba0e920d6c40106ba0ee2005c0150369001e09880450506001436186a50de6002c0d64005800a001c37a417b88fa309a0bcc17902f62f3c46a4d23880a348a6fdc57f1bf60eaa99fc0a501314cf6094821b0ec14ce660782c102354c4e99b93129ddf049c77753138092100402f931d183205dc98986c30256049c7778c26a63b4c7460d4177842a085c10c821d182e30540bb8c28a66f0eb460f8037265b328402952d780261e2a803c40f0749370e6e180509f3b042415a4eef8902303275ec1bd1ce7304c6ffce2f183532860848c1a979b049c0928c0f200e30325dac0a516d7015407c8c1a96974624777917496471a3404c85c11bfe3e7257dc51d1941292e2d38a4a94c72b9c5da8f3f1799292e2d28a62947f113c96b4a3396362dac1778b4a946328c457d82ff164528c617c82f515e5235624184790c25) (ReplayFast.packedGroup 6 0x259c3998d0705fe1efc75787ba82f719ac519817b12850a163278c6482f71974142891708ae05ec24b8955128e24b44a982f91f7e1faa0bdc0db19be376c0bd4a7b829e25320bdc15f06563194639929902f6053c57842858656124c24a82b9050a29ec5778af51537337c79f4285922e036c12f8cdf18be31cc14282f915362d3266fc949019a227a613c2ef04ce309c8244c798b060aaa576c6390d0a05046064acf98e632940798c8695334a8423a422589222a62110c2250442332a54ccfa10cd6115c54c847487af19ac1eb8457159e11d42488fa0959f0f5c54cc4911b5528c64ab814f12dd0f5e518858f07ae28c41738669159e2bb492581830aca2a625a3c59309812bb61738953159e0f5c17489651462162433290cf2496060c0ff927d15d316b44d789ab0c56426a567c3cd08ae0b9c3358ace957730844d14aab84c20bd491a8dcd1f8a04bc6ef4a999f82425412e82611ef624b21ebca310cba0b9c17483d71556277433286690cd6150c5728aed15320bd455d858915d218ac5a384e709f22b7c2158ee6968f2ba454c82f508ae3a54260810b1cd23b6c75f8a87254e3cb475343d787ae247a59fc2f50fd52b9622b850b208218e434290b914ff05045b043d794620b9c174866b0cca0f5c32587cd0fa61f2c3ea87330ebe341c3cd8a7e95c328cc7b94a7f8b12433c5728e951eea042c24a8a7f167e2a5457087bf15052cfe1bd8a8d88560eca53fca8d157a1efc53f4ae58cba139c27c8a6322ba246a531ca95154a3f1457043d781b60b9c1e68a310a86115c335864b0f9a1de453183d70ad62b3e6a3918f182e1aee01b922287b7491c27c8e5f0a6d0f5e518854308ae19ac92b82e705d219a433281e10ad238940ca8edd03fe0afc1e4927d246215ec35d83d707b6175462a46bb98a2337c66880270d75298e32e846f0cd619a4332837507b615ac71280049463169432e8665219228c424984951f0e298c56790d315ca2adc1bd862520e9298e2d290c9146212547c3865d09260b9c33289a71e7e2cfc8678d7d14c528c686485a509420b9c17486651462253c8678c79222e25844d385a5131609842d280cb135226746dd82f51e8a2d1c3e687d709de1ccc3a582991b99445e2d2892498f3169432e8a63124a1694173894f1afa269a518c5a5219228c424b80db1f0e0f341ca86330cd60b9c519864f0b1a31d47b983d30a1640a463c4a3185d2125c06d8f870cd60b9c5198669208216343279117065628c4639511781b63e1c3198457055209744b0911d222e253a88ec15f2532319288bcf87124a267417a91b3115928ce2408e691d2928c65188a32a21b18f43198590a1930b9c174866b0cca4322757c10b1d5d43262d290c91352142c979916b0c7239a42e28f72a1a72b9c867c5b925e543262478491091a16944d3899d168e139c74a810b21922a5c5539097118543262d28dbb0f9a1ccc8649245129d43262d28960968f169432e87eb1b761f543cd8b4722ba0bd45a84b478b4a1974596915d168d2a6e7918a9a982f305c26340d78182048206ac0d501ae008a857c12502a13c162d28f04a12f053c6e2507189a644727e1c621219110be203842e9c8310247e141ad879e06b25dfc69b177d2f3e2018e4085470a8c5e74e858d1a3a126e1c0a51b85368e0808da28a4f149c994504d89c6471a0ecc54d03b106760ba819c9c270954709504b8c724b7a811c05925450fc605083f099d305246744f5b8c323d6a80cc3ad20313f9e20e92389b83194c6e04fe58b4e41327f0c4d323513ede26c9124877f13741df4faf85d24872186c64106191dae26a876a9f3b3f9c7fa41718332066c0b892be868f027473a434187da40e211dc341068e19b20dcc23b0371387e26a83811c3d3dc630a87b322ae1e942f58f709b8b48546e28dba9f37134c7c2d18d22ad3dfe3e68733254d08ce348823285b30b64867917e9eaf16fc80f4f13a2ae19142f88f849e133c5416d41af829e3eda0c0c1af0301074e0e982e09e0b135c88b4df58c9e3c7a420c62110811b7634c84e10db9168e89c8df4874b0ba434d83a48a230e541cd803d1a51119623290128a1f14442d184c50982050430486888187026428785cb0186168e331875c8187131426080c30c1218348bd90a10d123bc42d14e558c2e18645bd41e588e60792382c05d0e0901060208e549dff07740c04eef88e6036a154c2a9055608ec0034ee382820cc2119c2330d0935c66b882889d9b18a48ab4ebd861e08cc8bd4eb983423eba737c18d1bad38fe17687589c23195413387c29bff142c6fdc4571d5137b63bc861b23be1f0a6efc277246a02cc14c451b8fd6146c7c442999c6a48d414c8ef28ea300ac1c2875100d9375e30d87b50cbe1e9c3928dd69bbb169c0c787a30e3a375e976855c9b2314e42f58f570b39360e149860d2529357602280f49a1f0bd482d8dbb0fd61f5c28d8d0e9a7b0bd465087ea9a1f1d2c90a4c279aba1fbc3fa871d0e661d2c6138db89943139c28d8e95021649ba614c62d05f2097c30d86510f3a197c33b8d310e521d1439c84eb1d72309e90a86e124693096269861b212d308e70a85a0984313548ae45db8bb619b260fc0cd12b530766da827f019a252260dc2611fc122be22883c31d9a11d2455c61d0d26163444b88a3115e063429d8c1b0b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a0a1ebca0f07ae0dac174817b0cd6382482d83c3227d283e1eb82e912bd0f5e335845706d6130c27382e905ce089c1eb8a0f20ae298a507c3d705ce05ec2becd0f122d0f5e335836b1c120b9c1eb857d09aa34f41e189468afb19ac22b836b0986139c59f82e712990f5e0bd905a86d70b9c0bd810b06d6139c81a84bd07ae15f482d82e905ce05ec3358a0f124625344af8fc51b964912507c45709aa283c4ac822508ea3b0c1ba89611b12404c2d68c5d12c5283e2698a0f122e247c84b84911135283e26a84571a7a4c1c4a384751d860dd44a78d89202616b462e89508afb0f5c334845705ce0dac2868b610c2614e481a822702f619ac2be913d1346134c4c884751d860dd47e589a88afb0b9c113895507ae05ec2bbc65522c50f5e1738299044e26bc173836b09ce042c14c82e902f60f5a2bac2f50ca21f7433b87310bde48d21ebc3d70922254c4b2892924de45344d043d78ca241b4982879d0fba1fbc398895312ca0bd491e923486d70f5c22b866b09820b9c734848b06d6106c08582e9044e05ec92b86691ee615f42ba902d0aee09748fd8a7f0c961f3438e8733154a09ec0638a0f20b630647418c5f838a167260cd30725f61c7c4a34a0f85ce089c4aa80c705ce089c0bd84570cd6495c32a9163227a306438f89a921064c9c5074aa58e6624ac3ec8a95246a2a9253fc2e905ce089c085829902f6317c4948a7f135d317e14c82e91f7a4c1253fc6510c361f743988965248a254a46ac66918f115de1b5841b1cd215dc2be8a7f05490f5e22b866b05ce39a4245866907ae04547b9854911aa09d4787923e985332846144ba9975218a432287cd0e66317c4aa927512cd317e3df914312852ea6496894115da24ba555c2ef254d1f6648b8d0f12310f5e22b866b09820b9c734848b0cd21f6214cc2e70926089c17383d702f60ba414c891705d20b9c0bd83d70532123c4aa894d129219446128497113d0a6632a848f0532247c5d48745092e2aaa14cc48f0942125c30d8655053225e44ad898912d61f04453429984c2186c32a90e91e8e1f7432f8d3118be1cc43a580cb118e0334846862b11420bd433b8dcd242a04ac14c4c5f84c218647a3865f1a621d2c066908d0b1622847c39215031a4c92555c89b1256248c555891897531864881879c95570bd46b948dd844a0bd498345098c1e0aa21ebc48f0c66115c335925705ce19a47549295078614345b0811b0c26004c2a18e391ed6080c03b873b0b3d08964ad84d312bd05ee1eb8aab11ba1434173817b0cd2089424b85090b21089633582e707ae2374519850d09f205ec320822508ae127c17386690c9e16341548b6125292d1e0268fa115cb36b41ff450988ae152494a8b611ef50f5e57288dd0cd60b9c519850d0a1213e40bd82270c820f5c22b89830b1a0ba4173866b0cd2199432782a90c1e09b45a3932323f249225a3c089065e4932572cae515562bbe321859095cb237433582e709ce05ec11383d708ae0ba4334854923ee305c1e18959130a2cfc4a34aab91ba19ac173817b044e0f5c17486690b1e2aac22b83c30a8647dc60b4aab930625644a384e7155615045d486450f96341c7e289849557139c2508f7b04ba2bbc3258ae50f9a1f2c3eb871d0e66341c3a5827b15562612577ca9f151e2b2459f8ac695cb43044c148dd95ca05ec22b82e70cd63a5473484c11d7e23742bb82a495db417c9224ae591ba05ec173866b1d2a39a43208ae50b1a3dca572c4570cd613041e182e71d2a39a475f864105d219947b985b7247e160c0fd8b610bce0afc24a91ae8b0719a42c182ae91bb05ec22b82e70cd63a547348ebf098219a40a087d996c21f62113c4570cd619a4332850b25e62d1c572417b85ce0ba4335866502f6142c576904082f708941eb82e705d205ec57782270d530bbc6ec422783c20ba417383d7044a05ec62f826115de0cac3358a330cca376c0a486a90a32491c73084f90926125429b810b0572036c9368acf190e31cc39a88dd024e38f43e78c4f1b76089c1f48b068d5308943548989044a2bbc6ed86a913220ba417383d702f6053c4538935092e2bd44c746a99bb6317c17482e707ae08940bd865d09421aa494c849704c226bc4a08f3f0516340c3708f7e8d53376c62f8aef05d20b9c1eb822502f6115c250866b1bbe053c0a686a924da042c26184e7184e227424b87eb127d1aa60f082e905ce0f5c112817b18be098457787350f9e089c44e84971b7624fa113c7330e8a1ce43fa87350e56356c87a92171a9242a413d83391fea089c0de86a89bbf09842508939184e139c0958e95021649d439a87391ab61cac3fa827b242e42a407984111f39376e17482e707ae08940bd8c5f15de197422b84a10cd60cec3a287490e661e6c936810b248e130c27385211346309c49c4c5f922a0ba417383d7044a05ec62f8af51255317e62f84971251317e62f84931251317e174815f044a036c57782e905ce0f5c0bd832b0cd628cc177889b056a2b3a57ac62d05fe19ac3f5864509ce1f3474a873324d12bbe17482e707ae08940bd84570cd62bbc174892f15ea124c62f4af58cd6089457a82e905ce0f5c0bd832b1466057c4b382e905fe036c15a8acf11412bd624b8af518bf0ba44b24af585d20b9c1eb822502f619ac22b8aef925e18a432287cd0f96) (ReplayFast.packedGroup 6 0x3d429046a59336155e2528f8a81eb101435280f4857305ac130804f018e052c3358669115222742ab88ad0572229c3a388c70a82192c3e690950ef2060c80583750ad51d1e6c08705a12a1f340c186f58ef21b868d1924a857319043fd844f057211d22abd32f212912961768bb88517003c833804f018e19ac3348939131220b4320844f08ea0a2c4ce82b9872649048fd85430c250a2e007816b04c24bc484a416b801e0b9c4a682e70296003c97e82e9128605ac248804f0cca227c0a7894b125a190414585211b7a1e643cf89510f9e1d2c6dd8d7312aa0bb42df8f968517139c27589550d0a0bb47c4416b85ce2514173828b0296252c223800f129a4bf432587cd0ef2119c8388375129e0b9c2a1816b249607fc2ce428b85ce25220b5c5ad0b72486c4aa404f82d6013c0a582e7001e4bf44a589171d46194c2238fc121ae0dd42ac8fd90306253c29c856a82d70ba4173804f1286052c00792fd050219944a689490922227c681814f0faa3a34858879b05da2554290863924d6139c606404f801e052c174816b22b21954314804f12ba24642238fc121ae3f6432281830aae14e43e689610ef23b842b5404f85d205ac4ad866b05d2031c1408629001e05ac32287cd0c2a1994173814b009e384429c87cb1a0e113c23a821f12be25740bd925b12cd087e2dc90c51a36166a027c281009e087c17682ff051612445dc929885170bb45dc8b40809f18a432287d50f3645640278b5f16ba1484768896704cf16e42738db0809f18a432287d50f360a04321849102be0ae41338c8b0242047c0098087009d099e8ac895f12ba1294290421f84ce256c248828b01e622820b5c2670c5207841778d031d1a0a2c3e687cb1fee1ccc39386d119fe0a246d4821f02d6072a354c2ef04ce340c746828b0f9a1f5c079812b01623fdc399874b0da633fc95383390dd6017410b86e1200613a40a84677883e0f2a324c7250fae340a2c2c58f115a22ac44d451ba6562642280c1d10b3d13c6307907c8833089c3f5400f892a003a113cdeb02f71aa44b382ff125d043e1e884010fbd003e28c814b05ce0784249848d02f6089c33784190a02189432284f10f9a22a4453889f0ff21fdc451851b0e661de4235900b019e098417a8f451b8a043c1bb800e8a0326642ba898f08d6254a278c6250c8a1f3438e8c1d09e24bfc54d894889e3189432287d70e961f34399871d04c20bd46dc8aed167e373416187bd019a161408684f1043a059c40f870488332484494891f122e246c3128dc5167e19140a484e70f9a1de4805837b0dba24721b5c7791e810a6619d87450e8e1c743e78e96844f05ec246849302960b9c3358665044e24844958929123e245c48d86390a021a04342823f053219243139053124d0a6644d891f05320bb440587cd0fae1de43a5900b06760dec0a480f3123a14dc21a83271e562452113c49302f612340a582e70cd619941b589911292263c45388230c721404340868504c208fc1768677044e19143e687d70e3a1ccc3a5827905860cec19c8183038a052407982410a6e0a2c1068419126a02841938098844f189c11346779e2e189c829898c86d714641b589991152252c371857f1e2d0dae267836b1536254a1b5c46b06d615d2235cfa71e810dae13084cf0a323cfc84680cf019a032c31c85010d0a1fe43fb88a305da0a643e687d70e3a1de43a5827920160cec1bb8733001f0b14161810d02ce003a14ccd81044f414c463417b891a124c0a582e912ba256c4b289191142133c889414b85ce0ba414c822702f612340a5836b12ce25944a189191142098460f917686d712540bd414b82f61254173848d248e042c28c822709420dac235851b0296337c0668aed132111ae1b5817b092a0b9c923810b0a32089c250851b08d6052e49589171012201c6dd82f5167e37143eb87bd0822052c3a58083043a3732235c2e7044e05ec923810b06d639a4335848d09f219a42358f5512a911ae6dd917715da1f342fd825d04be25244a2877908d624b41bf86411ef641844a7451b9166226c576889e86d70a6433582e702f6123424a92471cd213e4174822708ae26bc1b586411d7e3dcc15f851a8aeb4b6c458451b9cd2235437a8b6086d7036c19582b915fa22c47348acf25ae397a0bdc2e905ce0a640bd836b0c8215d433b8651141e298c3ec8d0f125a0be428d90d694c719dc17482e702f60a641b586410aea250c57a892e941f19dc17482e702f60a641b586410aea253457a89388cef0b9c11389a305d20b9c113896705d20b9c250817b0532089c1b586230c8215d433b86a912a919de495896712aa250432a826121ae3c5c5d48e8d0dc20a2a2bac227135e2684335892912ca128433b8953185224fa1ebc65512a90dae14c82e7044e05ec1eb836b135e089c4d189551322195426990e086d70f5c335836b1c120a6417482e7044e05ec2ba84910c2a268c4aa8967116625dc32a87c1078626122bac227135d0f5e1b5829905d20f5c2ba89648cef254c4948c27127d15d62ba866b053205ec22b84c309ce4b0c70484910cee0f0c8a246778ca226848a68f5c8aeb19ac22b84c305d20b9c0bd829909ce12848368651260a1f74398895312ca15d417a919d0cee17b42f782c30446268402d879d0f2e3d7494b814d106a263c6fe8e9f1b36)) (q (ReplayFast.packedGroup 6 0xb40b582e712a608ac027821f134e08140c181ff0a8649f493d8ae8840b03dc016821f134e08143bf82b889e300b407b82b982961b844cc421f840a1dfc0a580f7005a2664223800f134241c44ba4205829603dc0168999088e05ac173895304c2195402789ab1072186c3328737043e269c29d85a50bfa260c317862b127e26bc278904b177208142c1421f8e5a1d243f987230e6e05ac07b82e7005a254c130822b001e268402789ab0296266447b926504f224fc0c182b91306150c925821f12ea26bc2758fe08573492c07b802d001e2684320816b0456052c4cc844710720b9c4a991650cca0dd423387790f2e0ae44d7904b0b02160e1768325064e38d404c8e93038a01dc1064581a09649ac3418e930b82175435244f1907214ec2d285fd130618ac4d7904b0b722ee42f38325064e37a21aec77f1e810bc6315829989d635b2145cd7106750a1617888a281ef125c14282990296003c33282e7091e4454319822b02d60d7407b8949114e0a2c38e8db9183a06341b5c58f1f0d0a2e0a7874501920a2a07bc16b04560a641428585029e466406680f686bb239c44b922f11dd0bc679e826112890a1611582990296003c247816b05d2125c14242c78b1e2652142c98702be036c454814f019a0a1214cc14b001e0b9c0b58993091e25344c4846b092e419a115c14b05d22574174802d04562594247895a845700b4174896505d20b9c0b58943092e41fc23541c98ca61954549416b82d6003c0a582e705d2246424789171246248448d891f088e163c49290710eee1e043bc8d070e961e5c15c892b092e2ee4745889a8347163c492416b805a24a2027c14b009e00b42c68998809f00b400781c90b1a0b9c01682e902d6068c11584cd12a620e445889750922263c22382990e8a1e5c3f782b9135e013c8cd90528573133433284eb05ea373433c90fd0a3d0a663bc90710b12269a115c14f04560cec176872f0b1a254c90a89ae8517252490a8990845713343a4879b1da2148427390530b1a26ba0e4c58d1341068e01681a30b1a24a20d1c02d0b1a24fc17482e7005a05ac4a982ef11ee16244d3818d1b6a1c6c1ae923e82d716344b240d786d61f32016c0d7005a3d5400782e7129a052c173800f25fa035c016816b05ce3cfc4a4416b85ce0ba44a1814b05ce003c06b802d0cca252c97e816b14f6124444f416b85320bb40b58f2304f6188c3128723057225520b5c5ef04be191449687d50c821e6c2908ed109ce1a144aa40d782962484007892305ce245c174891922c2059c495863901ae0a2c44d40d7a12600b40a589210ef23d04248891e81a3171462e404f8cca16fc829872f2096179c28a83251bdd00be0518da4805b035c0078643093e00b406b814b1242247c078800f005a013c320814b22c20ba40b5866b0cca111c48c88091236248c40388e302ce192c49587cd0faa1f5c16387790f0a1e6c059810d20160dd4017837706f6034448e86cb0d3e068c2548d0b0a3d068e27384e90d0a1a043b082ed0b5a09140e481a304550b1e027864102d6199432587cd0e661e1473e87b7076a139c342868105da0b1c0e285cb0b4218342c08ec0809f00b4027891481af00b402789150cd60ba4173814b001e031c0b5802d089e11d4178838709e2190406b811f213202540a191e90282160c1d544f18cd6113c38f8475070e1bbc8fd86ad09e23df2377c06500ce2194726886710be059c43646ada3f6008c2a88f7c85e30ba40b58655005a003c0a591610cd6031c173804f05e21ab454e8a9f05e62a9a356c66b05ce052c00780c7009e05ac01682f10922195430a889b1236248c492891d0b4a1f02179c5a51ee10bc6227847524820e4c48a880b0d5900b602780c702960b9c174866b005a0bc4179844f08ea49041c98813125e1ab622791fb1efa3cd42a284f1023e02540a183ab23d10bce174802d12b60ba40a5802d12ba0bc417981830c961bd43e642f3a3e605aa178c02d02d60ba44b088e9031a47ca145c14f05e503263cb8745029e0bc46b9402d82d609840a5828b005a032c06486ad05ea371459f8dbb09da2bb40b3814d0f9a1f5c02d8113104a1ccc3a58d9b05864b1c6e646ad92ee266c223816913521c1432541698d5a41c2064c14b02d609840649095030605a4353c995031a23c20b4c14b0a86087c92540c9805a033c065814b001e0324248911502d6098432a804f088e192c84a91630f9a060c399877920a2402c1ba85590dde0ddc1bd81690dee1a9c2a0856a8d4f24ec33285c51f2e38fc96a41698c96060c3e6861503c2189c3e1853902d215ac41786a30d4d1bde92589a48ddf492c4b8402d85160324248816b0296261c0b3802d1321059e2758b3e805b0a2c32587d70e961f543cd87cd0e6605ac1309095005a060c0648491009e24d44b580f103c21bbc176926d05860ce40598167042e034c94886ca8ddf1904411814b001e4454332868524d63e5c273851322ba147c74985c112f2109c352c0770ded0bce32587d50f3619947c482f1a4f2148215cc79b232d0a2e0648491001e262400780c90922052c88a816b04c219544c9864b22c61f343bc900b212a0dd40c185592496267207ac7950dde0542064c16b009e052c14582b9212e053c06486a5099a3e2432582f305e2053c3e687d50e661b6c3cd90510a46) (ReplayFast.packedGroup 6 0x13f482990d9113d1fee465891b12de3094451450f8a9e46b2061c68d0b723cbc1e18b110ff6219c28781d11d26359c06148678b720f0c5888fc702fe181c11b8e848ff7025c045809511a91fa62d38a568f6318e457040b794fe02da3d2c5b909fa25445318e070c1218ec93d8ef125251e86269896e8bdb135c1c087fb0bd617b47ac9014850b063429d825f220e423a05bc96b016e25b448d849705091d761768e848aab374412a85b90a4640c469d843f086e0f9c92e8b010b3502de4b583d3016e25b44b885550d8b169c481455592ea37044b7443d8ab2425205bc0b70d1a16e479785230aaa10f42f3843f07ce39342cd875d03a2181c59181471d091556007866c8a473cbc2dc868d0bfe18045e88e850d0249ec94585e7028e08dc6f444bba576164221ec2570b22414c39792bb247e107497343d38b721fa2151c4cf12d9048e7088555201502de05b81230c62187434685b91e5e3a1487f8319062e06cc0968ee5035e1392091c0b702462db45a78b6f099e2224318861d0d1a16e474290ff05da051c0d98237025a06bc5b8904b092e3a4c46b85e7029e109c29141af8d1a3c1c73f90a6825b08dc0bf84bb2555048e05b8e5502462ddc5bd84d10b4a2ca42dc90ff036607143188e8505da04b41308ab0825b232c7884123816e395409183810b4a18c42dc812d1d0a43fc17681b3035e0a8c1c085a51fa6158c4fa818d15710a8e0e287a10e6238d448d41af96562cbc7e987a90efe402a091c4d7165a2d445c286310b723a1487f82ed09ce06cc0e281230bde0b0c39b84970fd21e6c46c81af1715048e2dc90ff09ce18c474282ed165a111c46582a302460b0c29c87370b361e248e042a384c22ada0d9ce4d115649ea05bc0b712d104b6829872f028e16fc31b868d0a924aec91f92cb1a4212ec1e58efd213a49640d9801704ae1b143348de70bcd048e3d88e590e6a0ed416181c51c9902de05b85910c6e16fc829872f203e0c5c070c54925764b2c69083cb0042448205bc0b7170a2ddc5c385a5087a232c2dc87e91f362e0a05bc3d30b4a13445ba8e55119602dc5bf865f0e7203845be905325761cbc91f84e7076a0bb40e288670bf60b0a070c8cb21f102de2dc83d30d1a0e541c087a50ada18dc2a4905325761cbc91f928d1a4212ec0a38237003e42740d9812306520a8c6058ff917be30245f08281081e03c405b812d01c11e961e98e550f492c063038e848f4b16e41c085a509a2232c3d987a520ba3f4c2f58b930ff61fa45c643d396ea2dec5a88b91088e13442dc83d3171e414c95d872f09ce0ed417684a91ac63a021e9c4d10c4e2ea42dc844709a21a346c087cd0e661de43c2900b07a612a427386810c0e18ec93d8fdf16012ea6465915696eb2cb45958b290702169488c4b4d9e0a424a25dc60906de12ec72746cb8a86187c7e38b4d0c12174c3654b4d8786150c2d081dd252a2bf41a682d107220e248c24b41871e282a3cfc60f04d635d42ce434da52a045c75483c309ba0d346a7843f0f3e1cec0ed859e95fb4a5408c8ea907860b5c611859f1c8610fc03a8ff295eb075c8aa82969197232c328897695db0e4c7c6847495d302047b1803b24952a962888d4e8d974bdc2a189430d960a3a54dc4dd07860a4c95884c49197232c53fc68d219d1b2e149839103ba0b343654a7b96fe2dd45c84a6389b213f430686070982164c4a84a0f89b213f42dc870724f6254416585ff1c31282e1cc929502320a524ecce150c2526962e2927692a313f477d494389ba19b246ac3c70185232e329896c9157153c94648a1a2f617fc1728d430232045c465489f8c723a549128f7290db142c83145239af2148a433c6531a2d217e16b811e870b0d6c1c2483985760d3a417c4d9177520b626d8ec8904712841e5481389f23dca29ac61f0a69202e329925e8ff7169470f47f78b4a14ec87947f3997a32c42b78cc08fcf3f1c3068ea88fbf077417047d985ca0c3c8c18ebc8f83166c2d0823925651ede2db85908f3f10dc21f93228f33193c65b47958cba3cea146c7e705191dde1938bd68b9f173c92e8bb48e930c7c7424747a6022672396ca0b13b11c16031906a83c7078c61e46f7801e084a006c03500a20224786816f1bc1002600680091fad1bd602c805f186912ee25d841d06dd1bbe17382da8dc3340423a4423a356108a365c6130507117c22e802281c30a0c07046a5852e107c744469f8076066a33cc4d511e518ce22085e68c47194432a8b4c8207040c77745fd8aa207542ce42d585ce075c107422782820b545b0417b844e05ec4aa45858cd60d5c1ac81570355160e29d818d0abd16063108e4689e3340c68490a88573443c133c9df03160634517422b931e135c4c14145a3f6495209cc1450272394c6ca421f9c8237cc942420583ae49f20b5c3fb20360fda0a5c14b174a16a453b414b8b4e169453040f78bae49f2027c41f1f3100b61e18c5c801f0b9c332814b001e00b411580f722ca2684027898f1332254c24888b1029e05ac3a4879b1da2148413389ae82d7053c6b9921505da2ee44d7404f81ee0b9c01689530caa003c0a5916502d6013c10289a71cde23da102c04f01ee0b9c01689530caa003c0a5916502d608140c18f46840b05ac30d80f7005a003c17389530caa052c8b2804f0f661dec278404f81ee))) (q (q (ReplayFast.packedGroup 6 0x25c0bf4687a3fe166a1d0d22323fe0e822e5c5cb0d0d3a5e31c85cb2379108e96e84229d2b0f042d04e8b883a167a741c3c71cd92ec65d8837b17412e561be837f17293a062b485909ae318a46b84e7f828e0cca735c47f0c25000e05980029cd33b6c2108eac9cb315247e1457b846a15ec93e4e5589be3de2729d23f24fa1642728c59d0b3e019c70a4e4f87ce493a723d05b140538fe26789989c7b486415547b58dfa070a30cc6190f6a1e9c1bf855b0bee3b4a2a2c54517191d063a086449c4b135426889929c3f251c268894a9c332484267891e92a318ec4a84b2d965a262a2a5cef90a9647aa708c0b7157937ce74e88fc97871f343e787a31785048e3bc81229bdf1954766446d8bee11b26edc0c71bb5151e7f7838d0a8e06543704deb801e37ac108c06500c208426f5c00f0c72412c5eb91291d264b9404c4de98cd649826f3ca6922de280a6f0c2ad1cca084a6efc91d09a224826edc3751059376631b8b6196c2184a1dfc389077d307e0c690f491a741fc60f88d29553069c55449b7936e27c40c58a1c9b971a347484dc18b52135c1bd8c3c9b7b441448d44ff89b213fa6d8c61b24cd283e5318a0e8c671a6431947178bd21c5a07cc40501f1002e12a800a96c3182c5b0485f8282217a57ac2e715e9141e34785068deb016c37a4d7988a641325c4cb890b390e8e15983a29787185c5e14d758c2a4b0a674c6511e410b662738ce8859f0b3c16c4d7189a6455a0fec06103f91c5e32b871680d3090403448af89ba22ba6b3c12b1ca103e609580f8800704bc0014d63a62e46126a6c61b220d054e09581529a8719547a34c2d985a408a69ed183230d34c64b088ad029e267268bc6991d212d863088b61252534561bf837d1665342e6828ede9a13031c416498d931a134c4cf4b87970e26325d6c91f09ae247233dc1410cf5145628a8db0973b045c5ce84c50c2248da5cec117098d2e461748b911c252e5e5ce8b9709a22eb25ebc32317ad33ee4c884d71309337e4ad84d712b1330688589348cf319e44764ca19316135c4bf44ff82aa13fa580c2e51601321e49984d51271309e49a84d712652d4e5a988ee93ff309c99389fe98f30dd461e4c73813a083a5b0c4fd16c13146794918a96c3089c81f450d889e136c26084c716da14345b04c3d98523e1261ac71b0e4e35224f3c9e71f82277a614c5f308cd309e26988f2984b134c4d14c1d86660d5260cc2e7181b2e4410544f19a061f5c3a584f1082242c48ea812b1a292c6e7ed8b1a981749f471b85cb0795302603b83fa97c309340ad82e906a92f7e881891e977b142c26d8f72864b0c942e191ba976b142c7354b5389ae23b227fc4ff0a6d2c9630f854323ed293e5a985a9149d0ede78a83b6836b06d45928f689753240c2d489689727243c2d489809723439c1074b8f87262e368fd8f7c8d0b10fc21b80988a0f18ec19385070d092e2e6dd87d70e961f3439982f51e8a48ec6e64b8789ae26025c2c5a524e52dfe1358b7e970713643364b7f9e1246425bed02518cd2dee929800696f300840ef417f82fe167a5bbc82d255240da5bac60d09812dce22b850d23d12dc64df89d696df021c045851696db1884228861286370c6c18e809896a313747f984c100ea0a0a34fc20b0d3e083a21cc43901312d3e5e88d94965f189426684eb1a99168e22885a289130c242444b2d899e26522d1c6210b4506de10d81b696570c4c04c4b2985ce4732591d0a9225a4752580c30b230d2b864ba8ab991b225c44a2891b25a623aa52cd25b1da20bb40a491c88247111c0914a578822345246cc0b712ed22ae1e4859a91430bfc68387310f76139c953810b206d227e0e28d9085470a8c4b546c58b8e172404c423b9d0a0c5c18c85b90d1a188427187e904762c8a096c68d0b7204b474240b7816e123c36289748fd309646b346c5836625c436285a70b4a240c2aa89688d8b06cc3628971016e1fa448d8e9d12051fa65df896c8d8b1b140d9831511411b1636288ab12e2232c498890312de246c2668bbc8d8b06cc05b86211a76132c4658ecd126106ce4ba889f15721fa417386c5016e06cc24888d88fd31a3405b8581258a295c2ab87e894af1a3405b92c50b022dcc2d48a590aaf18e42ab489f8d1a02dc4b88ab9113e295c3f4489f8d1a169444f8968957325c448d908311d5295e1758580913f003c2c045578d1a227a0d9c8ab12ea255c2ab896e825b04b40d940c5818a1c7c01149f592de13544b447b18a161ec2344c6370b8a1a224e8c9d1079f27d41e883cf18a127d667983d918a5274662a8cfb07aa33d24dcc2171995144e7a4925c86a718e4289835291af27440c789b891ab0f0c06848ab891a02da450c72f0b21222612c86911111173e82585ce911335642e091ca8ff713f445047a1813e01fa05bc96b11561e84444904b016e18c44b887fb0b4e44a434688d68ff7125c3fd48ab91121e8405b86310c3a1a342dc90cf1d0a22ac87f82cb036522ae34690cf09ca19b23d0c975016e18e4894904b11121a3472a88d512e21e8445585a711af16e47978e850646026421f85e704ae240a46ac0b71caa2de44b888ab0b4a25a244fc5b903ae227a455c8cb0f661f3c6818d811262475c4b9488989261254444489f83661a02444c8a3016e22244ba91131235222634684cb0546) (ReplayFast.packedGroup 6 0x492c2a180e30b12487c6a383b7119e0b941d049bd96a63e744f648cf8c3e1a742a18b83119e03dc9108686919f09ac224c30921de42643f043dd8b52416a165cb3b019a233a0c2cb4320162cf2071cde901c624d42c48de901c62c2c32287cd0e3a0b2c9258a0f123e061422483dd1f0a2d4a1eec3750a861d9c38e869b20b6379c2dc8fdf0b360ed41ee842724923f64694444993ee2c0c52e41858b1237a40718b0b0c8a1f3438e82cb2496283c7c289bc81c706146f480e3184e1624165924b06ea283c22487cd0c8a274e313893c88931c743bc846711ca469447e4185922a038e6f482cb0c52038c0c286450f9a1f4c3bc87ad175a162490f924b0a860dd46a38a0f08ce274c22485f7236216b435d859a944f16a46108a268b9716a448e4449945616a456241859bd2038c5d686290c8a1f343bc8c792495038e31485890596097c2e5865d22263c8c32280cf01961f343e5871d0ef21c9c87a924b06ea119c2248a0f17263e740d3916f030a20140714a0f8d360ba412a8f111f5e384c0e88e7507e20d1c04385d1183926b624a82ba8b9737a4165869b0b9643ac9258543135a16e42cd8365251d26b682d89a312ee2a344c245cb9bd2487c2c482cb0c3e492c2e589ad19f6132c26b8b53170e3c9c7e88946935b0b2c6f4921f2496172c2c4905b1359172e2a1869b0b723f7c703859b04aa48b41b88a0f061e172a4d6c6290c8a1f343e587270ef225dc47c89ad130a0dec0d38b031f7a462c489815905da4722546c37b15190f5e314915720b60f5a7f0c0a504252a3632587d30ebe2a327efc5b924f937a66f48e652495321e32287cd0e3a45bc8ba8c870bea455a6f4c2cb0d3612441658643057637a27ecc30f17713f5e82d892a9fa7056c39d4e078d3a150c94592f70b7217443198d1b24ba13f47034de99f4201546d580a31bd20d624f6d05b22c619544f64fcb85da38d27dfd05922ad3ef6459892b1f662642165c2cb1f37492c6f0c00f1bc13d7617381d717113c4697a803d11990ece2dc83b306ca3ab2383c8cb13ea458a1d9c5b90e0e3ab2165c5890a864bdc30f83b305963f1c26e85b90ba619b436582ea85973e9c92583b305960e3488a837523b61f3438e87791e223d747c2c91f120e45bc49a4f5d88ce402c2fd892122ea2422165c5430c3e49ec2dc8ead07d63ff417582cb17713c46478900b11dd2c0e0c48fc08c8f16e43468f5c8767492c1ba8f85243e351c7cd8b1d0c8a1f343bc864707662c0c61ed0eb187a416c4c84b039f7a492a1d9c64724963e1490f8d47076600dc03243b3a4960dd47c28f9b163a19143e687791f3a3efc32e87d70e961f2c68387d30f5a1d7c2d685d50ba62c0c23385f717262ea48d883b31e2224ca581c991149e2c8c51c85a916053e767ce88ec93a7274c2d489b0874300dc1d04fbf8c8e492c7c2921f1a8e3ef697b861f105e136417580371f7926f64de85a913ed3ef6455922305060b442634647a4963e147cd8b1d0c8a1f5c3a587cb1a0e1f4c3af8d1b1f4e43ac32380372496351c90f837524463ab42e98ba91eb20ecc7888959164624ca7d3d24b092a3e827cec5a911c13e6e2dc868d25e63d72323c6471f13416c329899a9f0b492c1c98f7f8922014a614cc290f393dd627384b31ee93b5e2e985e11d5a3b5c1094f759b123dce2d68eac9ee33c548d043a1a31e0e827b1c3e50baa3ab27aecead1a36179c9138f989a37175468d8eac9eb326142d4891297071a745c14a378b4a169c51b4f478b4a169c4dd4b37966e16a452349f98c4a19446dd91570f9a270c89385a5137503de91680f69387270c2d489f89e834bec4a34f3da4fa3ab40ef80971f313cee31980989e6b01346d683f895cb3e84335804d15c93c36040807f00263c32796c54f0b721c1c72644219db610842cf4f2b877a0262794cd8b023917462dc9030862f1a4418b85d09e430b2473e81c5076a38da1f9c089049e08dc606820f07e6179a6ecc45114c6376278bc18b1a651fde1c087f69e1f1a342dc854324fa3ab469483c71e1d3c465d485a90856242a787c08908864922694cf01243e077a522c6530caa291221ac4351a512e961c8856a94f72e9453d411f812a047a6a8c6171aa13a6634685b91d323a125d9cbb3004517362d0859b0b9a3c0254cc44f15313c36043811a9e1316742cf854f07953b7697a803911993a6672486808b970f2c70085ca9cb714e474c4e518e7616725d9c2831765292e5258edc9157008c1e48c2280cb39440328e151156008a383c68d251a0f2c38380951cb53c160a7890a9df714e43434ef98a7615ca75ecebd0d0d3bc661289909ddf446c4c84aab95563b8467f4227844e1a22773c4db0f6104b634685b9025a1a02590c907099e2422578c375115d0bbe1778af11641297e2d285a714bd3b860e2810b1b053b7e4b2814f13413b765d385a914f12f16328865317892ebe3d98c3d175d3b4e30b92e09d930b6c19882e185b605041704de59db637942cd4ebd803a305a757c5a912fd3a7e76d8e9f1d4f00847534b6ba44a120481b4b678bd23c4a5a4c09721792c5e2a78b6b1d290bbe5a48b6705de2c5a753c54f0d0d3a8e328919e975f19443298bae97670f241b94ba59d462e945d94e3f9c7e263a5d2c37b06fe2e92751c37d06fe2e62699c6171a653a7e1d584211db6)) (q (ReplayFast.packedGroup 6 0xdf40d942458b4a245c5468fd70996377c4048807125611446dd82f51b8a1f343eb87eb0f7a1ccc3a584e7082204ac6e684c3048a042c36092351d8e36a413481ca81bf44ec6ef850709fa037a4efc5a511ca137c17589df21062a8431d8a1d0b4a2cec78d85e903160e045114aa18b4a420c5468621154224aa4efc9df1d3a23824efc4df05d623944ef863b143a16945d685e90702275250ec68d1439277e546862113be2a862d2905b09962eec89d4a8d8b4a2eb482d8a8d0bd117ae26f85eb0b4a420c48c41af864a06bc3404a1d8c424b1409648e5943a239449986290c8a1f3438e8c1f1239287647284df0b4a420c5508a1d22761e946ef4a1d954216944728a1d21062cec6ef8915125636ec17c87cb0fae22843a5891723122c0c47d4aa18b4a23942f4837d20b6420c0718e10943b239426f8a1d2606246250ec5a511ca420c5a8862911ca169426f8f1b0bd2455c0c583810caa28745508b0315152d462d288e509be420c53e4b37838a47b2472c8ed11ca2d4c246867891cb238c2d285e921220dd41c080c711de23944168ecd0ca623c2474cf2d24f517ae26f88e88bd3185478985eb0bd23cda133d05b04ce3c6a561cba10b5229c2179c5a505e52a1648f85ed12390bce179837d16cd293e74e8904948f169c2d28a209477241c26b8904946f3a7459046cba5ee1b2a515c68f1d1d15362a88efe830315340c044ff8d3a13fa3f4c69b0fd128a62a78e949437133c8e140c59af20312070c5b701c128660428be09413021c60c49eb810a2d422c2c6630b090f6e26c83da939b09545c8479f8c722ef211dcf2f04750b3e169879e850b186c142406380c60b3a0fec1251411027e04f81fc81bf40dc06f8b7693872f742d38f86936b1a4474b46498c42460226fc4df0b72137c3248faf1ba241a405085ce8c93137c6078a2b13d6137c07187d9139a19244e18679136919263249082939b137c0718a2b0fb244ec50c89c3139a37bc4e54a199456137c89d80e313d61f643248a1903163c6a50cca190c52286a4dace9d136a37bc4d94a1ba2ae3c6c32a818b143519265278649146d27ae26f8c0f01c628ac8a084df0fb228a44e189eb1bde2792514c0e3228228a45238629160a28ec95a8af30b52350a523c0e3228228a4542914122ae321c5234a85a2822cdc514ca2915862a1454b85a91bdd1f66321830f26160b9434886392096173c5eb87d91ab22cf615d815706a928ae26f91d31455291e32a8a46966f2cdc32282610f9a1c748ba890c961716944c24abb89ae2aea581c1d725ea3c4476e8013002e20b40ae860f1e523ac20aec2970d4a0f2a04ecf1f074a057404e8f6e89bf137c81c8fae957716948984a8d87022b4a244c2b1091127e63108e5493933f2487d8b2e93770bb42d68b28936316b419644df81c62aec26f89b114963a7484189c8936324ac26fcabb01c627e44d884df22da2c2c48285a51605137e26f916d0c422a344dd92d31a7e3a6a546d16d11c216948b68a8c93632aec4d8891d1b761f343d188e3239e246a4d8ca210b4a2a344d849f99576038c4fc8b3d22da2a342d28904967b2cec6dd87cd0ca2449c47d4abb81c626a4071890d167a36ec3e686510c2a3abc2468aba967b038c59e4b899d3a24aa5c3cf4f1f7127e65a989f896873a745694b3f8702158a59ecca11d5e416a59dd30317592c2e33c89f89607416c841913a957745043ce4a8da10623ea537d1c50fa1293e2d38a370b4a307c5104a33972a2ec24e1cf47138528ae32180e30b21289e03180670989283e87a89409027416c4d445938b4a16a4486454589ae0dec2a240e38b12038a154c0eb05510e862d692708717136c773850b176a454c2c990a0868f4bdc9258b250715038e0718543068e4bdc1d0924a809f150c2d0804f24f915fe3298a6e8a8b18542a287cd0c8a17a48c645458ef230a21d9c64109b228cc4094347941e15140078545068e187c321924b0a863c4424f83751dae2eec41784cb1a362e2492481c50766192c3e687790afe256c7de89491ac2247a2bfc46f201615fc4544a0f81c6492c2a28543001e3b5c6f28fcd092a139453f84571d82139c7ba864b0faa1e6c4c28abb12ed191e7b882ae8a8b190c7d3849f1f4e492c1a380e30a8a283c18f8f0f0c8d283e2a28fa724960dd42a1834701c63794176854325ee187c32080e9141e18441358ebf25560cbc721927c941f19047bd8613088a43ac30a864b0f9a1f5c3e787790e962ebc2338f9d149e462448345458a8a038c4dec63b1d0915167d3924b0a86487c6f283b70a8a492c1a3837501c603a48c8861104ba3afc27389bd0c961f343ea871d0ef21e6c61e8f591752283c8ba8901167e23fa507ca27123927b604b8d848a8b150c071826b2496463c1db91908a131834284438b87260e2c2a248cf88ee14da0c0c26d0301121e24392d890271364409434781c64bdc9258543068e0e861c58b8e86af187c7bd434781c60d1c2c4924b1a8e150c30f83571fa20e821abd24b231e233c2a180e309ca0d5c2eb80f70b3612e487743578c86038c2a1924b231e37944f688cf06ae0c243439319096e47ba4f6c0e30562190c24f88cfa496233c071854307264bdc1c58b8c919f038c46783478a86492c30f8faf068e00f478f91c921da0a4414d8366862b0c5431d8232919f) (ReplayFast.packedGroup 6 0xcb47ec85059d3a244a133cbdf1fb2192c3e68267145e195c89343bb877611947a1832d0a0a244c2328f430a0a0cb46ee87cd1a0625021ddc4651e860cb4282892a81870cb41dd80c28ba33a7451e44ff8b721fa42e740c38ba237cc06191150c52185c74e8645148a23fc48389090f9a048c76640c388ca13fc0618991128230941eb45d191f6245c48a891f1246169c32a8d708a0b10ec28285d102aa0d1444445058dba10ec27085b90ba228ac28287e91aad0eee2a9864308ca0cb41dd87b70b4e0f4c48947b78aee154c8128f1a8393185c3ce8f190392063c52243bb8f6e0eea27fc5a70186244a1ddc43b09fe3d0c27087e9206205ac1dd8d58903f3f241d08f6690270f0c14b8af50c1a2bf23a4c94b236a25222a6c1d71d0e1a9477b830a89f7456c479432d8d3613ec23288130a9216dc91f92bb0fd23f1c11a854d05d209543ad90690b02109c7278e2724fe17fc7d7858703060e7c1968fc1103d0cb62a98ab91b761f2c68387d30ebe1d2419683af06fe2a42409c4650d361534174870704aa13ec6dd87cd0e661c74409881f1f82307c0c18e132042071495e88e6903f095434d89371b761f2c68389c91271204e232869b05d21c1c2c082551b761f2c68387d30f5a1d2440989c9159a36ec3e68779236a095434d87cb1a0e272455a48138aa62b644eb853b1e4e46c454985ad03ae1d662fe869e8e932a0c4e48a808e0f250c30186010bd5153627d8dbb0f9a194423286170aa615343ce8707204a40ca383cdbb0f9a1e8c8b08bdf0cb311442f5915f1cb622ba27dc46509f6151421d85b720d115162a98aee89f7119434e84e11b761f343d186510c2e154c2a6879d087613ec2a485b7247e196492487e903be005403d83ff06ea40942b144fb8a9a154c2a2902522da13ea32cc69d09c20b9460885810c0615dc2f5cfc71d5216b48fa432d9b761f34399832d257a164e2d68c5e8aef28dc70c454d8aa6169c2a2c8fd11f640947e0450782aa3f4a0adcdd120d20e9478f85bb02b606aa232c50708ca037c0c18fc11265141e232891c89f7442449344c388ea00fc69b80d888cb119406f818317e11196232892b122a18a42d284c301be060c38b84fb2276455a27dc62101be060c8848f1b124e37646ef44c3950a0f4c491446581be060c2d28dbb0f9a1e8c2b1837d2066246a06fc0e301be06cc4bf438b8d1a3c72122c2710a99089e3fa90a88367091406f80e308ca45041c581b320b626a41138995094b194c8b141b38366037c07191411026037c07184df127612942488d30894b12947464465891a09161c5824501be038c4c585450e0d091624a82448717038c0d9838b0b26003c07184df01be249432587cd0fae1ccc3a58465129e098423189a917720c9453f82ed0eb223a2232c26b0afd118e6b090e51b990e2e0d980df01c6164c007893b0c961f343eb87330e964b3c4a7902103ae15fc120860f23aa49ec4d44269a04209a45e8882e848b037c0718ca1048909a627d92f50c1e005c0ae4245924a22b4889898a8367137c07180df12c106be00782ea81af035c6dd40df835e06cc06f82448367037c13481af03660e2c84184630caa19e48b144639e82118c2f48ddb21210e2e547913b0aed06ce0d980df04d206bc23288e4844f0e2c285916b044e3962232c4df12b225f44c2863b1d0a0bb47c584911149118e70f91630ca62cd2134c48d035d09165818506835f037c4728245130a18ec3a481af21d6037c261824501be239426f85a712b226144a3891d0c760984742864b212a0bb43e6818d030e402439987151c6909160d790eb048906be06f88e509be06bc5d68cdf1d3a28ec231826919f619744a38979207a25442e2898108ca3d52231c26b09f509a66dd87cb1a0e189432c8615128e25e41308d7d04d2118c38841af81be23940718245035e09ac27d8507949e247227dc8cd25ea3ac47439021013e004c0a0811d25821a9427d83c716e906be0d784c38aee251a0d7c4c316161a6431d85070b723cbc0d744c387a6292a122c0df11ca189482d85a7048a09ac261457f9d0e35ec81044c389be25644828e8720420bb48974245a0b606ce2d380df09be36ec3eb874b0f9a1c744ac8947123a37346b092d31a1a36d206fc0df11ca06cc0e5c31f137906ce47280df04d616940d984d10396091474e84c3202609ac5818909121e18fc2a48b6c89873a741be8b03120509162d2892b1bbe36ec3e687a3048a404c2ad89270a7218fc5b6424586fa246a0e5cb3b16a506ce06f81b30396169458185e906ea4244063882d1d3a416c2bf9162839716947eb41b3951a169482d90830bd20e0450140df8b4a239406f90830366072c2688b530cf218ec478862108a2298c5b041cb8b4a037c84185e9070223bc2bb85e906ea4244063882d2106458c32989e88367037c2d285eb2066061c84189df03c206cc26b81cb11ce091426148078a9247aa261c5a52106239c071864b0f9a1f2c3d18d070ab62b74134cd6105ea227a122c375091a44f47128d091af9072e67d8949103e20843128d6105ea3714355821703961fac3de8da9082204ac36041b38b4a420c2f4909106ea031c0d9882d168a458a0d9c5a50bd20e0472340df93be07842f588e501c6238c12281b301be2cea0d9c5eb13be078447182450b4a137c07186430bd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ae87185628bd3185c5c24439831a062c50f431585d20c520d2c439121505b60d2816c8bcb2dc44df818b14490a9631a861d16f60a922a2c545116a063445d43a384d60c2417283a28ba31b646bc457f86fe2afa1ddc5a70afd099e00782670775156e1358e8689e313c42ad457f831e34ca278c5f309e21ea22bbc26b063e3a1a2a5ce510e76076c795859a8a8b063c45b45238786353c7b58687002a1f8a151c18f054510e62698906815b02b421c42a38c2e0a8a28fc26b0a9514462a989b68a0b1b142ce45018bca0fea1c2c74f070913c63bf907088cb0c9c3424463a5aa16842e3836e887b1a342dc8f1d1d0a1a040a38684883302a4382432d8d8a0592177c3c315490b3e1e0802285471ecc7bb8d32849334044ec423ba096144a11ad0270b3a07740114227804241e2103c19909bd07c62d38f16830b1a6c17483ba8187185c2d3818f03e1027e5558fc70e7216b4113406185ce075c81088cd1452018403c917f1a7a2d2404f40638c86154c11a80630eb61642031c4650186018c11a852302471a342dc800f177214547fe83f30651018e11a80c308ca154c103823b02461884271818504921d6c58e86450f96341c03182ed05460b3c35582412042060c7e0893712820bc449e42cf846a081c11d81230aa61194061818504920a8c31084e300c60bb43ad8b1d0c8a1f3438e82cf15fe307c4f942cf8fd613ac4ae42a388ca030c31084e300c60bb43ad8b1d0c8a1f3438e82a30d56090481081831f8224e2031c1d714520b9c5948e8705be176c03142a395f2307c4f742498aa6030c11a82070476061409182491346259c061817b1f16124445942498186078412482a302f61fac7c584eb092222a2151cdbb0f96341c061817b12ba496c49742499b761f5c3a587cd0e3a030c17791e10fd61ef413c8411031a257c19c833b043a04ac72e82491ac21c4c440887f0ec1061682c86450f961f5c683818520b219143e58d0712460b3c49541238476030c103823508ca154c09182e703ae1d6c7a98a29163a19143e587d71a0e1d2c151832d12823f044b3818307af23342bf807922fd0cb60618b1d0c8a1f2c68382e703c20cb41eb87cb1a0e10644c39169126910663e58d070f9a1e1438e841909d6111c50d860f103d106649b8825104e265c8548c1f209216c427843d7a22a416c32886450f9a445449c8993133e26247e0853b088e15646f6432d92ba257c2758fc913761faa151c0c30aa60616495874b03ae0b9c48c8185122a45a44904185950642a48ea85ad04821d62091c2070476445411a8123030a250431487b707ad061600780c3222a416c196818502f60a8c6dd87d70e961fac28e833a865b030c4ae895f09d61062091c92b0476081c82c80c30c8a1f343e58d07168a0cb4167861715aa2b34541812315290b3e0bd891524b62482151c553157236ec3e68779054636ec3ea879b0f9a1de488a905b001e061428f8b2f126e1d243548fda830b36ec3eb874b0f9a1de438e91e104f210f40c1846303090a8e061895d236a2cbc5af423b840e119411a823b04cf0f0c26e808d08ae3e3c7048ea90286099c1fd807726461cec28042678bb21404342423b840e119411a84dd011a003c1dd420788ca08d42a281fb88761a642db923f0bce2f440fd8890840714ec6a641159e8610ec34c84e107860eec6a783fb007a01dc10382030bce360c61181150e7508d623280c30c86154c11a868d0476160417585910d1a3e0439782cf1cb108ee1338465046a37fc2a980b70476192c3e68779054623f47e0855320490a8e51191b5144908ee88a85a70dca08ea133c3d3046908ee2d386450aee3a743e691270bd2194c1bf8aca846b099c232850501860a8c11a86450f9a154c11d85d1018614422e8c4e3011a114475485eb09ce153c3f588d116820d3211dc65109c61e8c2d3916d224e4584046845104760d3494a85eb071e046470a451191fa2404485890905f241ea282c2a3046a19143e685051226169c5a18977184a3db2282c2a3046a19143e687790a0a14444838903236a2422288c4650aa613741e185111a9e0fec01e839b0a9e11742f5451181861444232455589ce1f9a288c3c30bbe17543838fc70b3e0bac30682d12529141632885a722da0cb2151c6250c52174482c4235846a154c23280c30d32160417586990b022bbc91f82cd1cb108d6232843b0d32138406182a30a8a16dc2a4923f0bce49247e382351abe141429b84e708fa11fc5cd42a388ca10ec34c80c30aa6232c32287cd0f961f5c683874b0a220a8c8938a3514b62c8c52645118786353c288854f08ba17ac4bb45059dde19143e689130b4e3a747b68ad2865b2f7c7df42678a0a24aa061c2670c42030c23284e31fa9099e06184650aaa11946e8825504ce075c16a8a291dee01e458085bb086e41a2133c46504ce0ba434d8dd107762d141969115128218a4766832d0f6f19143e6861712aa26444a0812313350eee26e83c31286180c30084c11cee3f1c0a185bd0e761a1460442678aaa374417484e108762eec83486050c02141c2de854d239239fc36e41c9a2c2072211dc4e308a20f0c4578c1706ea007477d855a8187030c13384650c86154c1dd823b0c6e16421ddc32d0ba2443c7e0426788ca030c13386390475099e196892a81870cb406183bb04ce) (ReplayFast.packedGroup 6 0xfdc0ee803d1ac5148e2c587470996070c76c93050a462f7a2c5d11521d6132c0e18ed9260a20748bc8ef11b761f2c683828f0a860a4c0ea8ebb07220a0a2a6d16d0e8d148e98189fe83872f7c2da858b0a4626344ff81890a9a1d1c82381c30f551536291898d13fe162c0c481c30fae36042a641c3848e1c040e1458b8a46089417482e517be4c1c4ff8261034a26348ba87210e4a1e9c3eb90471b021d1c2a6c58f2609148e2a6822505d20b945ef85231eae3bc2291d307034a148c3a3858b260a1a967a2818913fd148e98381a521d6445432e818f1b6a1c843d389ff1ebe15741ba85390a4515362a685b5801e06922a6c9ff0a9a1d1c5ef85958312091c6ee87b48a9b078419a82eb04d619a488a85411ef5152e00f92a1105a0f2a297cdbd12d5146e33f8fe70b3d12d60e7820e89130464455446d8a8613741e184570d963af213ec27d21c61c8c2b0877f08d911262d4861b0f650e86275908907423a8a1f3c61b1e610e76066879507390f1e2c780b6874718bc3158b1e86af15a41ca434b97562ce4563909f16b10c2625e928c85b7009c059805b0092103c10e8dfd0d82366c35a811300da12841e683ca855f055c3824137a1de3bb40ed81dd04d63d84974830905ca0cd434d8c0f0016066409b859706ae0f1c22482591ab21c1408b813f09120abc26f85810dba445481280db03320a041a582db18d2146c4e1905a86970f345fa8c9d190631b433687c507de310a157c69b06ae3bb40ed90ef05ca0c2409b859708920964382848904d6303c1e3859925d2002c0cc81dd038a0e8c19a8525055e0b6c7be80db0aea31b2157c2410d362fb465c8bef0cda132c25c9099069612d444883e7055d12d61b78d211d7d112634d90310e320d5216dc2c105020c1416d43c79ec20b9491b90291ab23cea182c2290822378c33885b485b708a4160828117e619b425c9099190204c4182873f0f720b6c2078407198e33241f38d2085b708a413585b30ada0b6c3f04357826e43bc04a841b083a0f1c4d142af99363314661851d15be29cc0618bc6826f0b9477681dd04d64aec16d92e90016066434d90ef06120e8c1608281026e18043038595049619b415782b1213212849628943096a036c26f85250aea31a46368c6b1bc61e443e3413785ca3bb413592e90016066434d81db1ec243bc18483a30b3616ec09b8117258a356404c83550a5e02ac73d80db1fe6137c292857517aa3dea09bc2e51dda077413592bb05b61122005c69b04d643bc18482e50c3e150c005859b0bae0d5409b835723ee0472005ceed0b2e4ba41b8869b05ca3f3487784b90a9a09ac7b083090a96050c005454d81161fa41e5400b8d360b947e690ef09724ba41b88eed0b2e09ac7b083090a9602541e583eb07ce16249258e690bce43bc25c90990612002c7fd91e88a97150c2a5817a8a4b271c29292b722ce28b2297c1570911149650992b714ed10d67f9843516dd134e2a181d724963d741498f10851318b414491e70f750a3612f81a7051a45ba111c4d3019a032438e877904f617ec88f417385ea23146e28d611d3a1ef43f586ab0256088c52b403b85ca075c12a8e1305aa1a7c8228227007605d4138817318461a942a68fa4878b185c30d8ab683bf2af46da8b30823f04840bd8bb90b1e047c7d181830c3e077c1e285d524fa07140ff8e270a5e472412e85250c961f3438e873304f2246449591ed122d149649489af12a6427c4b243c582f626fc0908bb90b12187c1e285250bce1a645b78da48a4b165c0078c0d11ae14945b743c58c223b6c7608dae83bf019c090817b032a0f148fd417b8242019c1b883cb0a86025c04580951ca2077c4a8817b1e01077e0908371251a0f2c04a85891db6077c0bd89a3a132341475f41df86e20f2c04581210a86019c04a8e51012e077c1368f7d243d05ee4d18fdc824304840bd8d870796022c6d245359752416c4bb417b8b1e05ec15b89bb0a6905ee090817b1b4926fe2eb81f924f905ee1d281e1024215a45dc85891db638740bd8ceb19e233b480c9039189d05ee044808701160f2c00f817b137b0b9c0eb8e4493770aec15b8157239126de49f89ab034e23da29ac69b139a095417491c90b2e437481885350fc9268e04580970cca0b948004121a4963e640458e62823f15944a8811f003e0474090808721ce265e173820503ae175c107411f8796057408f49519b0e39e489983ca929306540c980229283194428d8bd88833136425e841920ed03063098d2f01824a2249ec93d0ad6347c73285e6927b387469285e69267162476d41bd8092017c20486c2835308640de81a88a2314444f88aa70312294a47ed33300a523a602a8053010e004c07748d78ba619b228fd3110a3d10e621c88d68dcb1b9479e48e594be2b0a468ceb10c1e0a5a45dc5f9166e364245bc5e307fd22d60448087065122ce3e687cb0f0a341c40f48ad974e2c1417c8b56914b0f9c336413d827604f4831489f9f220f2a444c04d11033f8402a487f8112392a3f1c1b9047a35922eec5dd1bf11ede669840d19b10b6e78a921905b51d6617483450e9d0aa632091fb0552008a3a7cc7318191d2626e8ee48e1339e4384471389ba0f0c60b47079e023942372c5950b2e483236ccec51d591b162a191528d53150c7bd45f38a863f1a0b7c16f076d)) (q (ReplayFast.packedGroup 6 0x3e405886d10d6a1b34718806d01a633441e68461006e388a042c3d9075a021207cc0a918de01c424280f882030d940548c6f006e0d0470d8fa109220e5c6228c9f01f60f347f8933b190902ce0548c6f07d2044c62286b70d6a01643698101191e02cc24280ee820301c46cc8c8501f636b2059c0a918de02cc24080ef9fee3212059ccd3009202a46378071000233643db812b0d823fd410a8c85027e3682018ccd30826000401892810886336408080ee8063334c647841300024a042218cd9016600c46224113815231bc1e683e91fe23112080c519020214cc64f410180b2103402480a918de01c4000812b1b2e054410a86eb1b421b4c09f8ff5190902ce0548c6f004e016420680490a3201c4059812f0a66327c8578e3b1b2e1ba40f082150dbe044c70b84a10582071c5e68b79199503e69438c8481eb336c10e8ccc81df40e462240dd84be30d47a6402b979e00ac1ec8384815300046d140859b8e01b2038c0f100020152014c04d188900062a680a919b2028c64f812b014e335c28e8405035a0164042842d0ede1db43b986b50dda054c0a8806d01e200040148d6719623504666824300e102160538cd707b2334404280a719ae022c1e683d11f323352042c4a10b6a029c66b80a919b2101404280870a3a04ac07a8ccf01de3214279878d0da63fdc06e8c6e81eb02a466c80a719ae03d40a983370d7903d60548cd9014e335c0d68a6e81df02f409582a101de13cc07880f481bb04046d540a9815202be23e8cd2815302bc668809b188a00ac0538cd707b22f3c3aa86b5015102be0538cd7015e101c20185f319b502be23e8481190a02bc66981ad014a028c6668c9f024e002410e86a519b502be0788fa08153026c0368c44810b02a407c8cd3013631140428cd1014e335c1ec80a5199a06b40578cdb085e1dbc35a8602815f01240538cd708060f6406e8ccf035a02bc33f851902c3058421640dd8146327c0528ccd00b206b40538cd7043604a435f40af814e335c1ec835b035a12840578c8f097a087c66a40af814e335c1ec80a3193e06b40fe8751015e02cc23080dd18dd02160518c9f014a333404d8c4500b2029c66b80f919a6100c02480a9011600dc04283cd07a233541b28e0106120e5c2508c8f08e60494637928305b6366c66d8dfd0b2e26e2042c0a5199a026c62280a719ae03e46698403035a02146588dc71fd1021605481ad0116021c0428bf7006e11fc240847724020d9c6bb86130ace02dc71c839900821234062848f0a2e046457041618ee21d5c5e740f988fa02a605480a719ae336428e85b4815333641e78cd3013631142da80590092029c66b81ad0df202a40538cd7080a06b40528ccd042e332c21987710eae165c9428cd48153336c3808ccd0152327c02481ad014e335c38187d10ee21db438c81610b6203e238cc1ad0eae401a381cc9f00b2029c66b81ad0df11c0602c8049014e335c0d6821d0df216d60518c9e88bb165c66d43cf99b20f3c22e8cd5014a333410e82170b6a336a22ec0a719ae1014219876f0ec6117435ec0a5199911760538cd70436087410b8ccf19b6332c22e902f0942129c42f8c8e879f0f3c2a6c09b188910ce0d680a70866335a1e7c0a719ae336420281ad00b21214642804502660f3a22ece7319a10f3e3b080830eda128421683cd07a2348466a41ad8a9a029c66b845d1ce615e46688edb014a026c66a83cf199a311430186b30e9a06b222ec54d19b61af466c870119a2121464280450266029c66b8407014a026c6668c45043a01646d3845c8e031af466c80a719ae101c052809b014633346228c9f07b2180c28e91d08d7b11f42a6c0a719ae334c052809b0146012420183ad199a311464f8cd100b2117435986b50d4a336c10e86c11ace1532352c0a5199a01240538cd70806028c64f809b188a016422e86b3267a333c35e87750e9a1c0c35a80370d4a1c6466c870119aa39042508d270cfd1c060528ccd0146327c04d8c4500b2165c66582170e021b0465881271b5e03ec6424719814a333404d8c45006e029c66b80a3193e117435987030d4a1af43ba84030a3a10c2380c7031de51a960538cd7079a0f4466a83650b2e0e6466585691de632c222ec0370c060f341e88cd506ca11741cb847318dd180e7f48ff1196231bc0808dae88bb11740358569196117ce7398cd28b6b165c665458b88fa33622a6c12719b2148e2408c8488bb0e6402083cd1fe231ba17fc68b0c6243fc7248682844b22d477e41c3831233720d2c3250131027e26581c3013e1d1c03193051db216d45ef89ff0386027c3a38063260a330460f87210f4e411c2c6898c813f070c660845d1de218b488a90eb0996187c04f81a5260a1a5c7c1930705fe089433a87ef0e664af477087be844b43ac88a85ad0be5069604f84cb0d363f3417481a517be187c7e8930708ba1a94778409f88ba3bc40e18cc121d644541128543013e1b2c983445da1d637fc88a41c38996070c76c93050a46069422e8ef122f2180a22ec523034a132c0e18ed9260a36ec31287cb1a0e11742738d6d0b16237434d8bdf1f9a15322c5c4cb03863b649828523034a162c301c7471d3a2f7a2c5d11521d619bc365445da22a43ac26581c31db24c141e18ea90fce180c306845d0b5a19b474d85a115361ef42ec88dd07f6) (ReplayFast.packedGroup 6 0x6ae08984d282d7193c63d415b89c6151a0aac2bf1c79050e3d284fd0d1e3e0426c87fb0f6104fe75b80e282430f340d940f99ed6114441680f92529047e2708e90815b04dc031404f881e15bc7a5403180621a6430f84e10cda1254572404b8b521eca018c0312452150c018822d009e4bdc02584d9248e045c74180ad0831012e01885430d32012c2dd893c8097150c1e58f9906e226fc2b54031809e150c34c928b0062012c08f83cb002e0dc403e8996823f150c97b861f105e491c08b82d11ca1012e02586990062150c945811f0b1e0f4c220813f02420f2c8ee8371135a056a09fc4d909f214da025c6990062150c94592c9009e028c34c85891db6150c94592f7009614cc2f3404b8b7a165c0d5870509ea380c7f182e2806300c424a80548063187c02785430b421104018866b059a012c01785431c3615aa025c69920ee233c73540318d32021c30f804f0a860a5c75685ad0b42077473085892516047c2c783d325ee21045dd852d009604fc8ee814325820b74305917301c626ac4888965127e26bc47b83a30061050e009801f1cf243b209fc61f25ee150c2c7811f0d324a2c5dd852d010e422c092c1090575012e04386090c22116468590850096422a08fc61f009e150c34c813704d6190430991ab1ef6057408c92c90b4207742118037006a15aa08cd2272515013e2a1861f0d321624027856b023219041d9812524fa3ab47818edb251618cc964830d0c263bf408f412587a6163c2c481190766013c2a1856b03064bdc30f85d50bae04947348e9f1a4246ac00785a1038a375409f924313a20d2c4c2891d128e35844ac413f8d32141c1aa829102b504962a1804f0bae16f42dd83d30d32162408c83b3164a19042b592f70c3e0494964859707960c3430983710132047c007832f0eb20a441ac41258a8615ac97b921123c6252208cc543009e15ac1e9861f023206bc195882f024248440ca849500a504662a1804f0ad6187c08c85d524fa3ab40928121200a14aa092c61f09b220bc92381251a8a39e483241198a86013c2b58699023213641ed81251cf104662a186992492013c2b5858f023202540aa849505763c7c9088d87079504662a1804f0ad61a641e992f70666048475692110b76286439d404f891a04640278569243e378437241198ad2163c2c4861f076612344179247243e351c0d7800f1cbe046c07b8495028220e2046c641246501d603a81430d321374346808d08ae0d3203ac1430d26174c03a8391005a164203ac0750286177c09f869909ba1a34046866507862e740b5808b1c16046414a81430d1a1a6426e8665027e19841e18b9d0bbe05ac0458e0b0232115c04485d30d2600841df836306d21644886851f224101d626e81430d321a340468665078601d43f38b9d03ba17644f5873a82c3187c8654143828637fc3654143828601d20a9d2b5139626cc0c789e482a30ae450a8a7903122b9a004c545001101d626e83c31e4a360c56d8b110b42167c24481170c1a16f439d8685098201d421a4143878613740a1866d05a238220a1c61d097504fe26e82e7027e3f347a98812827f137417383c3173a19843468699011a04fc03c81510232054c7c78e930416050c4a48e27077d050e26e82e70d321a340a986610786023409f8b9d02863e3c749820b00f248040cd4153878613743468699011a198409f82e7173a01dc0e78e6d013105461738e770c22074c141414389ba289c409413f89ba0b9c5ce8ff30a0212d4342412f8f0e1cd479041258c3e3de2089c543052e064c0ca92f90792008a080c447116503e601c90b481eb0c9434685e708ca3e5a077c1a7000102ce8258e92815f189c3a085728153138434a408585ea1ef2038c61b054d01b629d81f08063091c17c8fac805316343f14009917e230c0c488b8800300040148c9e800300c468f8cd10002002466a80a918de01b462283d51fe21adc35a86d3010a03e4669406d80da0004095800919aa02a463780af19a606f43698070815f01b40048cd50002102c095805f090a03e464286d5008a37f2042c06d00123354000840b0256017c02486c080e340ec077406d8bc6175407a4001800200c60368070800333640048cd508fa334c204804900be02a46378001082e14a422183cd0062178c2ea8ccd19b6087436086b51fe201c61568c448063049c2914009801201c42c54009801231140148c9f00da02cc01840718052327c0958009188a02a4637806d082601c4000848501f232143688dc90d6a14640898442801340e41f48cd70052327c0048cd90a3a10141e680851c1d00260578029193e40e41f48cd7079a04046688009191e016c0928143027e04bc0338001042a02640a38ccf045211741104143875a100c02486be801304fc097903907d2335c0808cd1075a100c0148c9f00ce01c40008143013208542408c85024e002209fd03907d2335c0808cd1075a100c0148c9f079a336428e8160825f40e41f48cd70052327c038841d19b204bc095851d02a104be04286e6805304140144085820233443a986cf179e02146694029805201b40828dac81a7004c1398eb100f5021623e80f919b101b666b80a918de009c0698cd3010a334470d8fa10202327c07d8cd5190a0f447fb8e7100d90216201808481a702a4637802700e211f42428cd9190a))) (q (q (ReplayFast.packedGroup 6 0x1740408c491e1a3242040cd130102024c18991f125650206689805b00b202048f2824b23e2046c3e092b3186205dc924408180b601649558d5508be005408d8081186102762c782e90e92193c78f83a502f204ec0998faf092e0272099c05b00b24114100811b1861043e26a881a81cb20dc404810f026603944074133a0a2098439a8d5b22ea1ffa087c69100ae201417482a1258a2034410810f0247125c3fc410f81ca203c8568d6920a10396187886c8183053c76840bd8c86000a058c1d715ea234433d859e8147248c84189c081431a342dc904b14fe2ee428a8f090aae0892037c0a100de2e22050c0a30142137c0f08553033102860518dbb0f9a1e8c05085a70cb2028c8b68dbb0f9a02842d381e122be0722051c0a30b4e45b448c857d1245028e31286510b4e45b40fe40a1813e01bc2d38e9d1fad01be74e806f0b4e078405080a31e36060c19780de81470784265809f2276188403a82eb1ff902868b084a5124101be60780628087029c051838b005736341a740278c42127a00dc3111655000e001848d0085000e01f82b7000600fc24684910035000e81c8c390006004401f81e1004e32b40158ca92032329c24881e4805732b402c802b194e1b5c35984911b46121423e901723ba31fc6578ca3194a01140db402b86c64542013c003001e18842388e26800700fc008848d09220af40af801b18ca40e461c800319520284655835f0812009c0f084610056329c68e8cad07a2403c037402b98720f540158cad235e21fc1988ca5115a018c4c140a1807e1234248801b02be0af481c8003195230e423080b10142007c9508bcd194e00ac65640a1807e1234248801b02be0af481c8003195230e42278461014211d4653802b195a029c72740b189b620b454c80a1853e1aea001c48d0922057c008803f089e07843108485090611f4001841b1a423b6c2a58e590a9220b481b829f01823c4413a40038006029c20a4003995631fc657813318ca02c40228c39004e000c656810f07a2085403786b70da63fd407280a11dc62b3a050c30105ee2d6a001cc65195a32bc61c8c8b000632aa008c621007e07540088122803701040318d308023188401f81d5035a123c0078691136a160496283cb01a200440e785908023188401f81d5035a26d40078691258a16041e58e4d0036003c00885cf0d22160496280d9136a075401f83cb00460344050848d089e188433f8d23017a06ca050c2531d5a066c10980a10715006e00780110b9e1a444da848f0c7200fc935824d167a08ca008c01100350756007862103aa138c7fe41d5934a00fc2ab849116d61e7a0bcc2550e9e3c7a06cc02102f1006e00d92f701b105e62a8817882eb066c0ba817983aa103a081d137033503660cd8210808712440af403f8922040c1378043007e03620b0c067059d00fe021803f0072003c10986210bc211c43364043820609bc136826b0c1e19040078f7f0086143441692c5227205e486340438086040c307844f1efe1c7c690859b002e40b2021c1031efe183c837844f0e3e005c2478161081e0aa40fc804308ea198c25d928b07950aa67bf844f0e3e40e4154440f8b3a19dc2d042a98922003c4404161820609ac7bf801104de09b43078641001e136c2868b73105a3a0c89c81791d26084a0aac2791249040e2478e591efa150c2c840eb81d609bc00e864102aa364a020cedf11610066081826f003a006400f845b0026010430f816105510e661cc8922842f338c67683371951074e10b81a5209629fc7cc9262834b085c97b81a5249629fc2a181cb24f60e2c0fc81d28817124427241a5a5ee029c0d242178396085a202c4772171085e60781af042d0fce11c85e687d300247c38bdd03160d321edc5c11ac90ebe5c390f6873f0e7c1d743d9913a24d40668914851b18bc146427d8b4a0e0413e43cf813e34ca0b8c213006a05c21dfc61d1ef214b478f43bb8b82026434182310bcd0ece44c8f0512010bfe2eb8d6504620bfa1cec37f07390e8e32f8d510e4a4bb21cccdb512990e5e29d83ba8723123c04f41a5a0961ddc0d243858a76307c0c68f5086d3412c318868b0b722ee434085151d26179c29392bf05aa08dc74c43678c361f246a1865f0482060c39c921304150d66174858086ab169426a8e6e869b23bc06688e286973e1c1be837f12f106ae97b81aa80570eb4015432d9e5e13fa07dc0fb11d10246048832c830b37440c2430d8c0e0c321a0cfa11e690cbe03a886682ef02840bb432b899e395a193c4cf24a1056e98a815a82cb171c0b243158c2e1fda11fc23f07e50c36300850886130bd445d42e384d6044c5e042dd8c520be435542db84e21a7a08ed04502390ae62c789a10b12267c313892305720bb449c929b18a10ae615c83a5020f041c8e442b98c860aec2c4929b05710b366d7888885730e940dc8000854f1ae44c442a185660c5214bc31b0ab50a56825800f0d1a16e4742851507e63a4c21e424f84ba184a121c3271d2508b67428d7b0879087e2ea83fe842f187c34685b91fbe45e475688a507d60e2c781924a83fb455c89d807522c107c66a780a11ed5074e2a1921106e20f2c04b808b012a1c1a0e7c543002e0e4c8378c0b24963c042e680970795071e7ef81c51f962ee20dec2e7049e12d20d9c6390c4228fc0d6d3090a1d) (ReplayFast.packedGroup 6 0x225205fc07f0e3a046c009827b018e3fbc02b810f09c602f419a864308ea044c0ee80bf07da039405d80c501fa0afa05dc05703ba008c1f680e509c6188416882d70176056c40381770c0e191a0bbc8d70b35039608d805b00be325c7c982d7203a039205fc0570e3a004c087862100b6017c02c80bf18a630c42cb859905ae31643098c4f08fe315c338915300c6192444a40bf80ae0774011871d0236004c13d80c7021e188419a864302ee031437a80fd0b3202fc15e417780ae0774011871d021e188416882d70176056c40386410c8d056e00980631061044e05e8d9d00ba0164624811b066a004c3219334821f184412e827b018e35e438f917e817b046c03f87d70e961c7402b81d7017a28a41eb82e700ae204c08781d7030609e412e8eb105c2047205ec71d00fe046c009810f066a02f2087c4d3030609fc13c80c704ba056c0d58bc080ff01fc41040c38cba12ba03fc11300fe1e1402d805f1cfa206c4138057102605da03fc0c300fe060c087880500be016c3c28e7d03061ccc385811b00b201740f78247107a210c424905100ea048a087c70b0236016402e885503de091c42340c382f61c2c08d805900ba20147f281f7107901fe402870b0236016402e807f10c2482c423407f8f0a016c02f8e7d0186004c07187850e3a0cbc03f8849021e45bc0e5880c81871ccc0db886b20a2030a0dbc05b0e66046c02e8ec70187017c02d87851cfa004c07180c300ea209a061c0c310b905ee3c287330236016c02f805d111e223473e8893065e01d444a8ec71105044e3b3870b0026185402f805900ba0f340bd81b709ae044c0e780e310b216a40f983e10f3a09042138651071622520e7c70b030606cc4024113879a07240c181128393037c0094113879a1c740e4811321ea2032089c7850e66046c02b805d10d2216c03f8cff022621720e4c3cd03921e14399811b00ae016c02e886900fe187c2a1819503260b8c141885d1d8e21ac164863b049d07261e6873320a220c402b82e3101d06de1e687330e3a1c2c0098057111e038c0c181b310aa218487a905110e60b8c43d41b380b2017498f417b8ece05ec41041ad89a212ba0cdc7cd028505f608d805b00be017444a91ed110601d44498e7d22a6223a0a1c64b0025046e0a188110236004c02d805d02fa018c0568dbb181e066a0bec17d0236004c0d68dbb112906b60be81431022016c02e886920e63f64441414382fa004c0d6811b1022004c6dd81b70366050c43541b78026046c6dd817d102222540a1cf57028506ce0c68013023636ec4088c0f109505f608d817d002506b6031811b10ee18a43228012833721ac839888482fb16240a1cd811065046e40887cd023620c40a1817682f7017c02c85a507c505de0618808828702b4009413390d24144441410f8f0a1ccc02d805f00fe04cc828810e82671e14399887b20a201fa08dc11b0f9a002c099814300ea06aa0a1c7cd0f0a187c34d8f83099600c409982b902f6004c17281430b02038c0c1817682f7016c02f8863095a13ac273919510d505de3c2871d00b6017c87a8875215612ba0a1c7cd02661e1438e807f101a437c26941338c3e1a6c7c182e50f0a1c7400986430266150c0bb80750b0201fc40690f5030615ac7b183f507d649242cd8e3702861bd20bbc5430c3e1a6c7c1805b00b20174574817706e205ec20784b9185d05ee0bb8ae90266187c34d8f830b2e1624499817d1b6612e40bd417d80b601646198c2d186d05de009864315d2150c099859b1c6e1bd42de81438b7636cc34d82e50bae0d447d482af057504ce3ec80128237046c4074123909e1e1438e870b00b6017c02c805d030607d413c865d0b5217ec43c84af24220f0c43e411b8f9a1ccc08d410f9cfa21f203fc05b00be01fa061c7332199020643c815b10f501fe4308e7d10c5004e03f883700b2017440280811042202400987ff031207bc1b6870d0bea356c13f80cd0ff2127404f80c3021d004e009881100fe201412387fe8103123c41b407f906e123c40488370102209c410807f0245046e8288808821f163c41840819012020409988371076203c34582e7258a004c40881331076050c41588370d1618c4410822302f9020641b88090102043c41080cd0245043e099811b1076202404080c720a21cd46ad8733028620ac41b868b0c62126c3fc80c9021e056c4188fbb0ffd04ce00988110266015c409881b035620c40bb805f0eb620cc3b58816826705dc40781330e661d1417a8d7302fb1fe424b883682ef20dc249882a8267004c02d805d101e3b1c408411b80262042072ccef19560cdc672409d82fa48b204dcafb19c100ae02b80990136408a009c013092620da009c013106e125c413802b1012017c02d8e7d0f0e1dec8cc87f881033acc828407f819a3a82009c0e5106e004c091403d892e226a009c0130056118404f910109ba20ac02f80591012205c40d80cd08560dec237876907bd00ae2478820802702742c786970c3a193c2c6864d10663a7c01583c3162e01fc00985d51a9e00f498640138fd23f1c03d860d00261c4a03fc05f00b201746258ff31a26175462d8c468057016c02c8081005601fc08d8c3108be18346d984bf1cbe166c2eb834e82374acc128887f07e501fe02c805d189100ae60987a1005601fa040c05b00b2)) (q (ReplayFast.packedGroup 6 0x41e08382ba828b00c4055869b05d2187c2c7814502f219b420582ba828b0ba412a820f0d36187c33683ef1c6d02ae34d861f05d219b40e4823f128606cc6e880ab1c2605e44e68195032615940438283035638dc19983c9028902ae05581ad0d36187c174866d177e163c12a8dd1006216ec2c2849e835b187c0e481ad05221aa20d6c0ab08ae06cc0e48db30d36187c174866d047e250c0d68597099106b60a381ab066502ae34d861f05d200c44a19069235e02ac78f90690d36187c174866d039208fc4a181b31ba2150c0d591b71d5a0ccc0d684b7032a0512055c69b05d2187c01890690cda02ac7278eac839300c45df81b7874a34b48e441b394fe37442e780110062187c69d84e50b721fa20d6cfaf07e2492a0cfc69b05d2187c06f8faf0cda0fd4925411ba152412420882f904be1d2c39286af06720cec87a8d490256046a0cec5a900e101a60c780688337097c5a54181955229f20bed26306e216e47ef85430d1a187c31c8bb903a64a3c3408237065a3a64169840482f72e94071417780ea017a0b9c64b0f9a18547c4879c81ab0c1c39e80d482e3232c1358e9105ce132c73785a512d2075c4a18d8b229226f2002c0051c55013e002804e82b700140b94143800a4cf2041c005010504f6002829c8267001495c4123800a1a8208dc005033d04560029002822700147ca410f800a1b2207ec0051bf9039600286c081af001436140d5800a1b1a064c0050d45031600287da8187246c061818d11d5030e24680f10aa602dc0618abd15622d34557843b0a5e035c5598115078601d475382ee818703c40618dbb0f9a14bc7e740c38aa602dc5c080cd1da902fe50f81df1e8a290205ec0310b2102ee1d9806f1a6102ce4918e33129902be60a808186fa15fa034c5a71bad00a604080690052023c2ee8d95244e1a2c31880a50775020603480290aa602bc5518a250332179404089d6815f125c05d80290bca02bc05985a71dd21eac3928553033201a415a90f7196e2bdc12389e2817700a42f280af0166169c77487ab0e4a09fc6da8497091e072c16540b3805202cc24b88bc8167193c014806914a217942a9819912da0e745329055093232640a78a6a815f163456c80690052154c5b18a6d031e06645038081848e1e6203fca0520a501a6034813d063235942eb807e80d30204825806881030964053838a80ff193c1a740698a263d241ed40298c6220a401485b91d0a051c87f40298052412c3188e93087a3a4c34586310c3a02242e183bb1aca08dc0078531041d00a601480690c9e0efa03dc2ad02e101a6008800f09ca3b62014c0290baa4a0487f40298cde01a43bb848f092e124c01440699e5e02cc1c54029933618c404f868b00522b2c4c488db16122d74064871d183e27f2014c96d013e266c0148865124601a430c85a7144a003c1b48ed8805325b4014837f013e3ecc1ce8781031a1c9485689e28053266c464858d0c9e00a446f80ef112d01a61bf85f10cae13c202fc19901bd017632287cd0e3a36d44a5405b8b2e0fe202cccb300d2079c65b4057809a0ba480b8daf042500ae1ba83268043186c32a82611b623d6c358871b0ab236d200fc4ed0b5e3622002c0050335004e6f58060800b050c404807f0e661c2c009805900ba4144002801f109e3f940998543024604fa00fc01f000a01fc399802b03060084099838d2495008603f8005003e00ac3999051004100ae1e6873320a2004c23087850e3a1e8c02d805f04fe09e406385f90bf617bc04081330abe34441ba865d115e12bc43e401f800a1ccc828807f0e3a21e400f884f005643d401f886e80571ccc82880050026060c07181330043063441f401f8e661c2c009805900ba3f940d981330306150c09f400580fe1e1438e870b00b6017c02c805d017a001400f8021030609fc13c80c70bf620b401581b303ea030c445402b80b6017c42881ad10ad008600281c8803f001405e801300fe037c38e870b0306067487a915310e206cc4264005817a01fc002801f071a066200fc07f0e3a046c002818304fe031c13c85fb017a1c2c02c805d105a007c42b92091091007e3c2870b00b6017c02c805d095e19740fa8804800b01fc05e8005071e492c385805900ba20c47f28804800b015c38e807f021e18840028021003e114c1e0854f070e0dcc2418248800b015c38e807f021e138c05e873320a21e143d1805b00be016405f85f90bf6097c01581dd1a0201ec7f786e106ea282c057800504ee157c6208c2b1126165c16b84b118860c1461f40af89c6015c01581dd0dc23fbc680805b00be02ec1f68c6104ee323203dc02b1b3a015c0ee80230172035408d83350026190c02d80590dea30c42cc9153057900ae12f85f90026015c062807b0056408c05c8e15004604fc05780e480f7015c02d805f00ba324c2d080b91c2900ae02b83bd07da492c07280af004602e403d8d8f011200aa072c0fd0025031612f85f909c6004c02b8fef018a03941f686e1015e03f6031887681cb017c02e8cb504ee31c2062c05900ba30ec13b8004815f004c02b801d048a15440c08235034220cc2d680ae817f004c03f87cb1a0e1f4c3d687850e661c7402b827b018e3fbc05f860d08aa340411a81dd048a16b40d080c5030220cc3138ef924f605f2062c11b0026018c43b90a924f6) (ReplayFast.packedGroup 6 0x60c29d86170c56232c0108b27110e03640ba82611b6a1a7c01287210e3607143d387110b0605b40624021816e163c03680b51ba23b9401d897109c625ac29d862b0186111c0108944816b02a405a8956815301b40548957016e163c77282e904aa01ea054c0b70b1e25c403680c31196246c47580dd1cde003c2d280a912d1037648d8335016e163c4b8818d091e125c451815f01b614bc5188c62816b23ac05b80dd016a0cd4140856d2086069c000849705690376007806c816b24c405b858f12e214ec315806d02ae030c05b858f12e2060c4658d330b4a41141e28693066a23ac30e891b12d205c40548581128625144b5896d253a0bd4130844719d100160c6862b032a069c12f82f9000a483c06e81150515001617c825f0c5614ec30b8f0b1ad61fbc3f887f50322061c38e87c30e561ebc3a585711e9a02d490b833b06c203cc093800483a7185c32f87250f3a1fbc394862b0a7640448548f4d05f2485c3f68115816a16c42d780f3022901b647581d312e2076c50f80c3119601b20edc0b70b1e030c4658971072e240a0e9c58f016d07464bb8157878e02da061c91b0186251405b858f12e20984475865d21b606347d840c38186132c05b861d0d263a4448140c3923602dc2c7897111d6411c3d58725240a251405b858f12e2132c880859512ad02fe2478493013d02de0e8897112ea018c0e8897112ea1854465864b0f9e074c05f80c302ae1ecc2d280b7120625a40fd80bc816f25c42d280b7120625d440a891b12d2255c0ac894500ea156c94e908082b318940ad415792ea25c448d930311d5030e0e888d8817f25d40e881d312e202dc34d80c3017e05640ab897682b3132c04f86211a71055e4ba81d1016e25c40e980c312de07444b889750c2a192c3e788cb0f66169405f825503a21a6c01f8159056216441d28f1f257648fc0ab90dd1edd056605f825512ea07444b8869b0c961f2c683852f139223ac2c890c30b6e15245578fc7156502fe4ba81d1016e25c40e980ad0c961f3438e80be818702b432587cd0e3a030c45182b102b23c7c05fc439017d074e32587cd12e2377448d41d192ea07440f081a50062246c0e989f50a69074e0d289750c961f3438e88eb240a00c40e980751289074e4ba864b0f9a1c7447591750bf6150c4bb896d116625ba0e8c04f1205073e75a82668393036c65d834b18cd034632181a501a216420b4c2ed011903460d283d3016e027c0e4864b0f9a1e8c3bc80d102d2073c1bf91b508ce17dc2af8183031a037c46a88f0839f0f4c32587d70e9617147cf809f010a18e44ad82f3064a08b44bc416987a618e4491891f0c961f5c3a587cd0e661e8c2e28f9f010a0dfc0b485f70bf64b442af83251d0a072c0e2818305da037c161822d151503464c589250392192c3e687850e661c742e28f9f0a9202dc0e7890d0aee1674068894f038a0ed46da8e3503060bb406f868911aa139c1958994839f02144b0864b0fae1d2c3e687790c7237044bf832504590726031893b0366072404285c51f3e18e43148fc10c8a060c3eb80df0e964b440ed822d00c625820e4c063124a018c32587cd0e6618e44a792d1038a1d7471a41c784e21f7a0dbc183073106d65908e191d3a2cb20d9c063124906ae303860b1d0e19f474441a5809e05f20cac2850cae0e1202cccb300b2078c6264193869a225a042c193003602120c9c17d0109060631489d282f3352c29040e18e5a0e62042caef02f2060482983170c6e0214070418195de3d242df86370d220d4c0b341799eae2bba0b3c6910d061fa492e40858a1618e42dc90a480cb037c0c1914680b70bd40078366809f016c7cd801b009e06ac102899725f2155c2de90e7010e26f2027c05b1f3615a400d8031009e3f7c5dc81f903a20e2c8d781a50651013e2c7801b1f36060c2c4804f135601944a98965135e18ac84d909f0b5a071472940658b1e24a4027c01b0b1e05e42c48f9b032606d402d85690aca06540c1914f0fa61f2c3eb875f1a0e1d2c0c0891700ca0adc58e8001028a246c495804705ea373490a8fc509de19d410c851d009e0ec2032d14f0fa61d7c97b861f00ca2a7c54e8aad08562cbc551803f23ee256c5d9837b073d0196495808502ce16b449091f700c906068a787cd0e3a187c7e08db504f20974211892c82f3163c00d8f9b0aca060c2c48031124625341cc871b0e4a1cc43eb81c7229e09844d58b65179647b431585932135016e02d82e702f216f47b4405b9f3615a430f818103f2080402d8ead035a177c38741ad914a179a02dc5d500b506067cd85650c3e167471b85d711ae0fbc10741799f3615a42b2866b1a8a082410f859c81eb178c2ea80f4828b06044e74125950e069c4ee410784ae4b92055c68d1f2e090c2f340779b6a255200dc01b020e02ac17480310c3e3a6c01f84e480370954092903100363bdc03b85971f5e15a41fc401b8d36041c6e88359028a00c400d81b6828b095409285bb2061049612a869b0baa051409290dd1d59049601887e5024a3c7a0a2c5d50d360ba430f88a51d5904962ea8107015600c430f87e523920a6c148889f1d59041e2c78125020e0e92092c69b0c3e0ba4336812520d205140d9803103ae3ab46c68e4e8277279c50b41258b1e04940d981450b2e08e405583a51e3e217c09d88d10665)))) (q (q (q (ReplayFast.packedGroup 6 0x24ea032c1b3015201940318085021e1f3438e8f871e9a24ea032c48d00c624ec01080630366019408280290212021408787d50f361f2c3938d070f9a1e14314825f1c52046c08e89a9022b13ac7758114823b1c7487a8733179229c44a692bd0f7e3bac0f484a307cd046e0108063036604140148109133a0b0412f8629010a018c08787cb0e4e38a43ea879b1a0e1f343c289a9022b1334275925b1f923b44610830306024a5c09980fd0eca366c70b8ea50956112c1dc4109810a018c08787cd0e3a2c6c6dc8fdb0052018c5898b1515e645dc27582e50bf6097475541058152019408280750211043e6dd8e048213018c04289a902121f2c6dd4109929e24ec45089a8820b114426d80df1c42130a054c10900c6041404280a9021e01d44a78eeb1351043e27380a90212018c082808500ea1f9c4a789b1135104260428063092212544d48109005213ac3218d890b5a030c1da8c5d0b21041610380658366041403180648213018c4ce4105820a018c4ce808500c626a46dd87d50f361f2c68382e91276042452c80288213009c26e8e9a820b009c34e82e900c6021401089f90cda2e0c2708029135218944c5919312fd03b64ce80c39352421c4c5403b8ca2186c01d40298052030c4cc405d86fe0082014c027021203b432587cd00ba0414068899b0ca200a428c86e3104a26544c3916d157624244bd84e11a2e056c4a5405d8052043c0828e1900ba2a8c068899b0052192c0b987cb0fae169c2d28d070e96289456086990876138406e8a93242a43c47e241138fae1d2c3e687331b9a39748f6410f80622b5a084c0310051041624680288187124c014c92101860e444c98105018623c42c789950052266c328806906aa24244bd8ae5059900a601480c2820b125c061403b83a600ea076c05d12b9030e02e895d13262664082805d021203b44a580b504d61904087890905ce075c3ad855b01863ac486a851b1452426468284210915043e0378994821304144a585431242042409f81831f82454c49b41099242027c4c38109009e2422084c1a51336416c084893705ba07b47e04109804e150c01081a5133636ec3eb874b1e7e033c06588250f9a1de438e826b0c8210a4309844511e2119c8ba8dcf23120ddc131814d05f6048a082c921020a060c8f98998820b09840829095133104164cc812101be1a9c2a980e70b12027c0688021229e266c21487d705ea37146878b8b0f7a1d2c4128339029a08742d5810e81cf4b347f740dd804e047a06cd2f702090176084892101b204dc0738999010a266c31280dd00b9042649080d9026e039c4cc80851336189402e8183033e1a9a082cb250a86113c2718aed0d59039e24b848f01b6248406c82b30b1e22a407380ff855a36bc7d78b7c81cf03344c340d981b2266407380ed80c62652073c0d91332248400d89371f820376484818911e103662498497091e027c4548921004224dc4c3825f22220dfc163402980520b1a062c18b2455030e06f826b0ab63ac405bc31d023902d60e580110153018c49d40a78aa200740ee8271038e0a4c868408f8aa2007400a85fd046a0baa008c28100c62584314808f01a2004427186450fae1d2c01386391e5e3ff45dc822d064206ba008c08f01a2004402f408f8502018c4d4808f05f218a432287bd0fd61f2c3eb87270e960ce410e841105f23d9409585b30f721e4c0878113008e0a1a047c6430ada1642024c4011e6500de1c08d50804f009c0538e1d00aa0ab4084808f0cd2084c30f80c2804f009c04786610bcd009e01381090092009c047861f0cd218743108daf009a084c2ba80370169012601381090cce36bc5a380de806f188407f80da804f0124333861f0c3a188401080270baa300c01b8c011ce615e45ff8edb08fa0fdc0828c05146614745f140379806008401b83ad17fd00de333861f0c4200dc1ca839b06ca0ab41fd40498baa199c3308049180240b423e80170f1614da024c08f00422fec60185190cce187c310804908060eb45ff83951c3600dc1cd83cd20ee2f8c1b2843107f61db4695814317f9023e05b8601018a023c24285d72145023e06280a9011e02dc2ff860505560d0c96c40c5818a03c480b40c5811e0314333861f0c3a399412a82ad0a4a22dc10340c58152068404782410c3a03141588d2517d5031645888970dfe192a054c08f016e15b4120861f0c022f44128825903323d242eb80c50686370c85183a9013202a49758be917b62fb45fa8be5080e4c6a062c0b70bc6175c04782591e92173c30f8bd1033218042ff861d17d6301c601852502a236ec3e6871d018a370c2c340c5811e187c5e881990c3a2fac29284df04b2173c0a880b7075211f4602867117fa0d141858be30dba1474070408f811e2f445a7861d056e187c310819917d61494288815301a247640a882f917f9023e5a785ff0c0a18740478231045e48ca047cbd1244e023c99f40c3a04a2faa05bc61f0c3a164205ac52517a902a6334861d01ce03b415d813880db33b4010835719d60eb470e8cf0804302dc2c6802080771e7432f87ef0235009630b85a7226900864b981d1018602dc465858f12e214ec05481831a6602dc05a858f12e21694010896d016e01b43a489688043128448d80b70b1e25c42d280a9016a089c0368dd11dca00ec12a82e911d6) (ReplayFast.packedGroup 6 0x41456440818c961f3404080d503061e8c05681cd01f21f2c6838733014604140248a8f061202bc2af40498092154c173826b016d041632587cd0f46060c0e680490e3a028c2a98db504f2251c12e82e7016f156c7588171016d03e60518958815b192c3e687a301aa060c04080a301f207344ac80a301aa060c32587cd0f4603e40e680d1130a189405180d50306192c3e687a301f2073402487d70e961c74056891d04f238b440c897d04ca098c1c183790ab61d6c17689810d561ef419d801f043a053409140ad923a192c3e6871d015903e632587cd01aa060c38b80a3131217a44bc40d58146037a040c081004102b66da894681030124174864b0f9a1de438e87a30146137c0c18175015a132c040855f1d960352040c0811b6a345206ac7a31c5a158c2d28abe8183138c1fe86e0817700fc02440a38092018c01f80a280874c3c3ad81d7052e010c5148421077a16ec21b8424814701242a986430182027c01080d10146192c3e687850ef21c7402485530c86164495d8549076a0f0c01491b51312264405d818d020903060fd85908177262413c85fb04ba12bc7b3810b1d6201da05ad067131102a6270815102b6047c0d740a38152018c02480a3016a37fc0e740b580c6192c0248029007e1f343bc8021236a247a054c049023e248c174864b0f96341c12a869b030a160401489c9010a192c3e6877903a22b4a051c0490aa64c3c0d78f5280df192c3e58d070f7a35fc83d85ad0359012602480850aa6028c2d3806f040e123475a81728147154c81288fb009202b432587cd0e3a36d447f406d898200a2024c06d0a3201bc47d806d0152192c3e680b50caa17a4051804905d6138c0b6851900de24044018159122502d6024806d0a3201bc47f40a980da1464037804911fe01b428c806f01a2244c036851900de23ec32587cd0e3a01b428c806f04c236d49698113120101b603680a900920bac0ab40a98c961f343d180df0306028c2d281db0ac5028e03180df03061c5c32587cd0e3a1e8c02485530146157477485f904f2288456291270c7e377c2d18bac8147169c5218a4680db154c024806d0c9501262a9817703a601bc02480a90cba028a054c09f09aa13340148f3901f22412024c55303a605dc031806f036a035405a80290b4a192c3e6807501be012405486410b4502d605d864b0fae1d2c3ea879b0db60a0416080b51da2295406088c081ab05dc0d940c19f160cfc0a780c1043605e46ae813509d203520dac1770c961f342a9806f03a618545e1879d1e360dd40c18653005202ec0af80df1ed607c46cf882d17ba2f4a0bbc553016a12340bb81d30aa605cc0da85a7120e226488988fa81f317442288b4101f1076e1be802082e706d40b941d3892a074c248806f120d05de2a9817683a7118430a864b0f9a074c06f81830e2e076c52381dd975a1e720edc0df03063a745f8890483a7192c3e6877900ea00a40e8d1b50041012603781b30bda241432587cd0ef21184068891300ea00a48da90872016012459741cd8b4a2cfa0e3c0d10052192c3e78615101605cc5cb9123099e4c0c4fb41c19352207c4ce41b380de242a0d6c5550051067e9778928832b0dec01040b381662834491419180ea00a208fc4e1023d062e007809a830333dc67984a71929009e01381ac800f009c0034175804e3a6a0b8c027105d05b60138ffc825b009c0964163804e372a0adc0271a2d055e013889082a7009c6084151804e2eea0a2c0270bb5050e01392aa8277009c9594139804e35da099c027235504ae0138f7a824f009c9184121804e3f4208fc0271ef1046e0138f82822b009c1a4410f804e389a084c0271a5d026e013866c8107009c309406d8f9a1c7407040518636355201cc61123f600e48064043a61e156c0eb82971c863a2a01ac4dd005100be008804f0022162401a924b0c86042406881830062060432287d31b7e1f3438e8051005e04ec5078aeb1512069c0e0402f802200bc01a828f005216240c086450a8604040214051924643d449c40438022162401a924b0c860424017828f005200c40c086450f96341c4c48fc90b5a046c72940358042004401881090b1203440c086450faa1e6c3e58d070f9a1e143bc871d06ea00d4014900b13120144021806d01062b4c87a8b0e8107004408480210062150c2c481810c8a1f543cd8375006a1f343bc8029201626243c287cb1a0e0144021806d116617ec84a891e8087034451c8a2310a6010c534406d8312247a028c02920160344901884513aa2784021c1151fb500d6008802f02120344236402f8022042407183570022038c2a1804f1b0e0474013801101c6013c22b91730022038c027811b002204240188643093e128400880e308fe38bc01a80110af60004023858901c60424068804f1b0e39a493e85d50042175c01785ad1c6e107c0c086450f9a1c740c192f7032e058c028804323ba01b4110810f042e020c67e83ad19ed020e09a840d01fa0394041878f1b52026c16c84f71f560732087c14521ea24ba021c0270b0a3f440214109802204242a1813f1cf2043c08f8f8d216d047e2b48d870a8620b408ec40f023700d46e9410f802204242a1813f0ad2190c01884910e123fb2084c04f0021041608088ee8023018c00840a9957e377452e40658b723ffa008c0650022)) (q (ReplayFast.packedGroup 6 0x41b404a809f05da026c092809f062a007a06ec09500360374095c31f0141044e215802081bb02540eb807b009e041c092812901b9041e328805e81bb049491f811d0a76060c1e7409b9a32034204ac095009e049204ac02100ea00a40eb801b247e047429d8095003e01840c1855f0f521dfc8da406185ce041c6f5804300c102561bf801e80f7075c03d809505ce056c018820b013641147db409b85ce0b6a04ac07b0d3203740eb8a0880f70b9c0b8802910821a6406e8031003601ec04a831d0282051c15b809b02260e540c0409b85ce05c434c80dd00620f2c113826880f7026c173869902b608fc03d409b80620b9c1918df10c723c1a03dc01b05ce05c434c80dd006226f4822826880370ba412a801b0d36026c174807a8253169405d412780620492005c00b033d02ce00580b2824b002c4d34123801626da08fc00b024901060058040823b002c4d541198016149208ac00b22cd044e0058a7a8223002c5e24105801638fa080c00b0c4503f6005822a81f3002c0a540f5801615d2076c00b173d03a6005916481cb002c8a240e3801620d2070c00b1731037e0058b0681b3002c53040d580162b1a068c00b16b1030e00588f68177002c4c140b580162682056c00b122102ae0058ad08147002c58640938016299a042c00b1755020e0058bb68103002c524407780162592037c00b12a5017e00589ae80a3002c4fd404b801624a2024c00b127d00be0058a00803f002c4c7401184d6020a005c01f009e012400589250016012c071924b0a8600441ba813f034a453c3e68779005e2b4c805805e805f002c025802f25ee038c92583890a8605ec8fd8031002206948a78923034a150c23686410052020c22288b28097002c47d800b0062248c0178543002205bc0d286430096014409b826b125605a40374051801606940088031229e1f2c6838923125648441e180290022150c3218fc9165e16b4213927d1baa3c04740870f2491012e00581a5006244ec49585cb20b5002e005801f8c8600442c8400b8016020400f81890a86069401880510c961f3438e8279073217ec2368029116601da005c081003e06242a180110c861854005802f0c9609ac3e687d70f9e1c743a582790bea17ec0d280310126037c0b78085013e012c095808d00520bb48c4898511662d52049c031034a007c017826b0016150c03a802922a602040c4864b0fa636fc049922b12cd024e04081890c961f3438e82790bf609fc3eb874b0fa636fc459895f016a091c8c4864101d23ae490340858d8a00ba005c00b005d007e028801f005e04dc58b80d9003e021432580310a86244c48589070202017e2368028803f00c40288543034a00bc00f813f1b0e036200fc09f00220f340248913121e2404401890b20b6007c03786f105f60bf4072405181be060c2a180111b0e06948a787cd0e3a09e412e811d0a8604ac017402d89c2054a008c02d0b120042016c58900a2017c028802d0b1248fc2db92bb0d32024c0684051805a0144136826b007307ec91f85b70d3248b46db402d817605942a492dd0b6e00e401680f5015500b62c4864b0f9a1c74028826b017616dc01680290072028c137826d257605841da825d0c221f2c6838049015a0954061827b15ce2a9c54b84eb1f89030e02480c70e3e030a056c0bb00a209bc13692bb02c200e403c85b704ba192c3e6871d0b1202b40078026815b19940568212807302ec2db802d00520144137826d257605841da9027247e152496e826b04ba184432587cb1a0e1f3438e863f0b1202040708143245a46ec06a89c90cc6199401c40d5809229e48ba8ae6807301240878039071e03b201cc04907fe00e407640d181be089c0fc8bcd0bcd02ee028825d0c961f3438e858901be02b6024818302a9024e0b881ff01bd01460288549025600a47e1863f01061114325858901a21f2c68387cd0f0a01240e04051817607ec05d85490b123f0c095863f0106111406a80a301ce05942a492dd0c7e020c044809303b206c4056850500a2121a073c4e10b6e1a6421d8db7119e04546af40d58a9200a4068864b0b12012445989a8817715240958fc30c7e020c22280bb01aa162406880290c9615240e388e51166292a06ac0bb0a9204ac0148fc301a204cc31f8083088a192c3e58d070f9a1e1438e8589009205744d480df103e06da05dc549025604cc31f80830176057423180df1e064aec34c90dd06dd02ee2a4812b0c7e020c2c48549040e4aec34c811906dd02b62a485c90362428a051c0491339020604080ad0a86028c017915301750206056804f014603540c880e7010213ac26680d5015a028c1608dbb165e1fac6c487cd0faa109c20382290f0a1e6c768812901f20ed425484ad089a04446cd87fd01f903e66a988ee81cf020427580ad210e36241da8f7281ab020428c867911c20f7447640a3809223d447180d50c961f3438e88e71b6a060c05140d591c6020447380bb1e8a36ec0c180e3005e23bc4008543249605ec0808389024e00a205dc0d111f102de27380af9bf600a2040c081015b012447a40a381ce038a040c03111e5018e272809a8093018c05d8063010202b432587cd01aa060c38e80a3015e2afc6da8049166502be38b864b0f9a028c30a85a517e20772040c0ad0c961f343d180d50306034405181cd0102) (ReplayFast.packedGroup 6 0x641728175006a012c00780491e9a0d743914019801e0124011804b04be02b403b805f05f22d2c061400f826e012c00780190006009413f87230efe007c0198589249600ac06040338006012c0078019003e0144012827f0e461dfc2b28011088a11a2012c04b015a062406140198c360144092811904fe1c846ad87a71f6a00560318124801f012c02880ad0046017c328800f00d20492007c04b000600c405a826b015a01dc061802300be003c176808d0342091c0c480f50c3601442a192f7002201fc275801f017216a405d8589037e04741db8b7f0df618ac767808e801f194430d8051169644d48c480250bde16a406e8743024a02ec05a8d07053202bc05284e70db1002e2c48125023201742b14003892236bc248800b001e109c001848f007e164400d93311cb216dc04e90308007457c001400b891e005415e848d02be010464c848f007e002c092400f891e006406884e3006600fc0928015087612440af82bd00823264087800f00c9006606880191fd6031c247803f00a20494011801b22be02b408085a70546012a00cc03f091e01440688033024a0dd41f280230036457c08092bb023a018c7694003891e00fc0018023014e0494028801903b601b200cc0510d36008c09280190ca6040404a811a806712442478015057600cc65f801b00f100ce2478015091a00ca068c48f007e03940928015017602b40ed80d10095039601f848f0005029e01f848f000603e203cc48f007e0462032c115009500fe2488fa1092236bc9254033857a057c0208cac8033046469a401580ca163c00a80650c8200fc22783470212065a00ac0650726492c032803f002a006434d8137002e113c89b809509c6150c343882300f2437200cc0190066029c032401980ca0064053cec3091a124401f80510082008c05380ad017602d402f85a91aea42fa053c0bb022602d200cc065007e42dc00c80a70a8239e42b540a7a16e12440754065891e0194271803f01f2049402580ad0176063c04a86530996076c0534065891e039401f844f00ca02b2072c04b007e113c008853901ca031c05681250b4e452a072c44f091e11d409290b306ea008c07285a700a2019400885390096063c2b087a7209e017a032c0510096008c080806481cb123c01f80ac812302440a940dd8b4e049a06ac495091a035206cc2271045035624980f4815702ac0498189005d034e62a8ce703d632fa068c3af0091031664480f31959000e00d8002814f185c1d14085824a0634025406d81aa0364042865100d1007605280350d0e029c036801d2549030603f858f023a150c0118011009e03040908095006a030c2bd80c52496060c025805101a202ec0ca80830146024c328819c81a3014402481a721ea2fe46ad80ad089202ea062c569018a02b40c4804a818b014402481a717ce02b4025916f0176356c22440c18af6163c08e80c1056e03bc02440c18b1e030a008c641002102e632887dd0f060e84844862b076a4aec08e4029806a02940144021875a0082058c4a109c900a62628028814f131c01440a5878600a2050c1170051026e1e48028813312e4014409589b600a2048c4d9005101fe22b802880f7036c4a04079809e03da03acf4d01a901968dc812480a30194246805080cb03f40288eb50209014602880e901ca027c1c6828e80a303940748075024a039404f80e90cba01bc061804b031a2bc460d40478046017a021c0c5224e1bf2011ca7f0086008c1e980470b1e01e403d80790046249c011804300a201e44b1890f07a6008c021806500a22ee417680470b1e01e403f8ddd0e8a091c19e8497253d01fe58c8a7516d2066c571407b8052194c27d89c5142201a44ed40798b72011c2c78043204a1a3402386310d0211f402380430b1e066401180650fc6193c3f940479772008c03280510372011a028c06500a1019e6da806e80cb010c192863b0b723cbc0e58c0f1d0a01940bf82eb028e10740b68099096604b4052843c80c7169c05640438d1a062c0338f2f052a010c1e9868d14fe018a021c0671e5e010c0b18fd9052a0282033c63b0356010a031c03f001e018a023c2b7008d018600782cc8087010c0308dad0715010e24b804280c3014417f804280a3010c247904b008618c47a480510b72059a028c0430036163c0cc83950042193c24b80db03920fa407f404380461a34021823d0372399a021c04300360adc011804782460002021c17d0b22008e797804300461cbc82983d3071621fc6fb40438b7e1a34979904b1e5e16242c690b3024a008c1e980ed0e5e00a4329802104820bb403f8e931ab203e408c8d3506fa026a011c72f004608c403f804304ae003c2c48f5301220262021c72f0b7e010c3f4823a80871cbc0118231014a096a011c72f00fe16fc34685e7086e10fc77e923e800b02540eb807b003607540028023009e000a011c01b03aa48fc08e8075022201840c1804f024a14ec0748d32800b02540eb82e7003600142c084e31452018402380430162013c0538023037a3b24308810280470b9c053806700f20fb401180c10172034a023c2571de9001604a803f03ae48fc32b811d00360adc0dc8001008e047c02781250b4a03440428051000a037a04ac01b012a03742698125025604a4083807b0036075c91f811d01ba134c173820b0482))) (q (q (ReplayFast.packedGroup 5 0x1de43d387971ebe3b4447d81491be90056002849715c9004e0d18004801f001400784810926248c3278005092e000c0268dab202e36bc8158dad00ae31f40698bdc801f001401e864f000a125c00180db20aa36b400280c502d5002e32780058006012c06180050036002c0c480ac8017004c002801b0016027c0078d4300dd004e0618031010a007c025800f0062049406a805100ba17aa002c077000a012c056802300be002c00c400580460014080804b00a2003c037805b00bd003e009800f0b5202b2007c00f0175004e007804f02520492007c02300be00540258261003a0b0400781250cba004c012811d247e4aec0e283b5014a02cc16184eb0e6e1ce43c487f5217612a2009c0150026006c17a8076804b18ac02580130036007400a82c1001e04942d38025004e35b43f787f50e3a1ccc3a580671c6a01dc19c8187031a1c52013c10b09ce00a427580b4804b18ac00a804b04c2007416287390fea02d417880b71ad9007600a82c1015202f431e923f00720764073813a802b003c09285a7002a002c0404015803600140374013802a003e027800b001e002c03780470016012c0188589023a007c13080b501c6030c009846b019e032c00e92050159007627584470c56195c32d871b1ab6341c388812f05e219cc29f853d021a032409e401980de070c061400f8a86003a009c5430cba13ac22385031ade0ed41ba92110ad5003e03f801c800b0014706804f05ce075c2ad8af516523a1c16f85bb0c22182c1398013001e028406c8a290271003e59485bb1c1a1cec749800f05a9004e2dd81d705ce082c00988cd04ae051404c807d002e208a007c1d70dde09cc17382df15ea021c03992af013645fa005c04b001e00640188125001600b402480630062049401180248017006401881250046003c02580f900160124012c05100ee00ec02f400b803200c407c8125001e012c00180d50122194c01280df01c201d422387210e361e9c101800b0239009601880ad0ca603e409280510006063c01285f904be00dc0514025824a063c06a8051000609f400f4019804a0064001802701f2048405885890181009e0258023001e01240838026804b012c0078019009200941728175006a194c013c051015a01c4061402580320b940ba80350096000c007804904be008c01280ad01ea017c05a85a701e218b427581250b12030c08e916f034e0a3438d8289008a04c4683830125c619cc36985af01ad009600c82e502ea00d4001804b001e012434d8023004a024c04189890b4e18b427581250b1202ac017811d04fe069c390871b1b7e341c0df8673048216b40138eac804b) (ReplayFast.packedGroup 4 0x1c0018dab002e0a9c08980290006027c009807b002a24747c38bdd00860092007c01b0026000c6d6804d202e36ac1a086f70bce005c2cb805917b900360098fa0800b000404b800f000900060018013003a006400a801f118e0f640d3800d0001007e06d8016802b036c00a8193003e3192006c04d037600346e18059041a2f72007c00f13d900161528004804b003c469401f801e4c9200dc6930009001e0028497001e0014003849302bd001e0028493000a32b40018dab18f6001c453801b004a33d200dc0050006163c0078007112e226c5d18d31031a32fa003c00501e2013462a801b1b563e846d78055202e31ec67a8cbf0112339c062806b01f6121424086b7050218d467c8cfd08f61d5c379835b081a0e9c0d4856d000e000200dc0f1205500560af800f800a193c00f80030026009c01180d5013e0074463807b001e00a400a83970036241a014c58f0009009e00280bf000a004c001802300f60074007801f019a231c2c78015072e015c44c402580ba0daa00fc0130006036c00e80179f4236b402a805318ea31ec045801700420eac63b401d8b1a001200cc493000900560028003092e3e1a009c4970009003e00284931246003c089891d0026005400c803502e9006601188e31256000c48f80050926248c02e900b0efa)) (q (ReplayFast.packedGroup 1 0x4c0008003090a11e41868011000a23f2001c0131b5e003401480130006003c0048cbd197636b40108006801f004c0304003801e004c03080131b5a) (ReplayFast.packedGroup 0 0x2c0118019003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27353 : (runProg 6 (evenMask 217) (s27353,get4 s27353 0) p27353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h68 h78 h84 h90 h107 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6542 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z298 u78 78),Z4395,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,(R Z5319 u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7212,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z4924 u14 14) u78 78),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1571,(R Z5448 u100 100),Z1571,Z1571⟩,(R u107 Z2433 107),Z3515⟩,⟨⟨Z859,(R (R Z5007 u14 14) u78 78),Z859,Z859⟩,⟨Z1729,(R Z5671 u100 100),Z1729,Z1729⟩,Z2651,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4083 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R Z5197 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6894,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4738 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R Z5342 u90 90),Z1379,Z1379⟩,⟨Z2295,(R Z7424 u28 28),Z2295,Z2295⟩,Z3319⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1594,Z5514,Z1594,Z1594⟩,(R (R Z2477 u44 44) u64 64),Z3568⟩,⟨⟨Z917,(R (R Z5040 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1787 u43 43),Z5732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4143 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5223 u100 100),Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z6953,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z430 65),Z4783,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5365 u90 90),Z1447,Z1447⟩,⟨(R Z2342 u125 125),(R Z7530 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨(R u71 Z745 71),(R (R Z4965 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z5550,Z1634,Z1634⟩,(R u121 Z2535 121),Z3613⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5066 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u117 Z1903 117),Z5827,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2859 120),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z7062,Z2136,Z2136⟩,(R u126 Z3200 126)⟩,⟨⟨Z514,(R (R (R Z4904 u14 14) u78 78) u84 84),Z514,Z514⟩,⟨(R Z1498 u125 125),(R Z5402 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2388 126),(R Z7647 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩,⟨⟨(R Z810 u78 78),(R (R Z4985 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1674 1),Z5616,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2585,Z3661⟩,⟨⟨Z1076,(R Z5092 u84 84),Z1076,Z1076⟩,⟨Z1948,Z6262,Z1948,Z1948⟩,(R u120 (R u116 Z2922 116) 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,(R Z5171 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R Z4472 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5326 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7252 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z4929 u14 14) u78 78),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1580,Z5465,Z1580,Z1580⟩,(R u107 Z2438 107),Z3524⟩,⟨⟨Z875,(R (R Z5014 u14 14) u78 78),Z875,Z875⟩,⟨Z1744,(R Z5686 u100 100),Z1744,Z1744⟩,(R u120 (R u116 Z2693 116) 120),Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4092 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),(R Z5202 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z6900,Z2035,Z2035⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4743 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,(R Z5347 u90 90),Z1390,Z1390⟩,⟨Z2316,(R Z7446 u28 28),Z2316,Z2316⟩,Z3326⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R Z5522 u100 100),Z1600,Z1600⟩,(R u108 Z2485 108),Z3574⟩,⟨⟨Z938,(R (R Z5046 u14 14) u78 78),Z938,Z938⟩,⟨(R u107 Z1808 107),Z5746,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 Z2792 62),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5233,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u57 Z2091 57),(R Z6972 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z443,Z4805,Z443,Z443⟩,⟨(R Z1472 u30 30),(R Z5372 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),Z7558,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩,⟨⟨Z758,(R (R Z4969 u14 14) u78 78),Z758,Z758⟩,⟨Z1646,Z5571,Z1646,Z1646⟩,(R u121 (R u117 Z2544 117) 121),Z3618⟩,⟨⟨Z1034,(R Z5072 u84 84),Z1034,Z1034⟩,⟨(R u117 Z1914 117),Z5842,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2864 117),Z3854⟩⟩,⟨⟨⟨Z247,(R Z4291 u90 90),Z247,Z247⟩,⟨(R u57 Z1253 57),Z5276,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u44 44),Z7086,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u126 Z1541 126),(R Z5410 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,(R Z7694 u28 28),Z2403,Z2403⟩,Z3470⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2602 116),Z3675⟩,⟨⟨Z1083,(R Z5107 u84 84),Z1083,Z1083⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,(R u57 Z2938 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4071 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u118 118),(R Z5178 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5330 u90 90),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7333 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z620 u14 14),(R (R Z4935 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1584,Z5481,Z1584,Z1584⟩,Z2443,Z3543⟩,⟨⟨Z884,(R (R Z5020 u14 14) u78 78),Z884,Z884⟩,⟨Z1757,(R Z5696 u100 100),Z1757,Z1757⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3755⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4099 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1163 71),Z5208,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6922 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1426,(R (R Z5353 u90 90) u100 100),Z1426,Z1426⟩,⟨Z2321,(R Z7491 u28 28),Z2321,Z2321⟩,Z3341⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,(R Z5531 u100 100),Z1604,Z1604⟩,(R u108 Z2497 108),Z3589⟩,⟨⟨Z961,(R (R Z5057 u84 84) u90 90),Z961,Z961⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5768,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,Z2843,Z3789⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z4211,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R u120 Z1217 120),Z5239,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),(R Z6993 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z461 u14 14),Z4825,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1481,(R Z5380 u90 90),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R Z7589 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3424⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R (R Z4974 u14 14) u78 78),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1654,(R Z5592 u100 100),Z1654,Z1654⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,Z2869,Z3861⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z4327,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2175 108),Z7112,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3231⟩,⟨⟨Z546,(R (R (R Z4913 u14 14) u78 78) u84 84),Z546,Z546⟩,⟨Z1555,Z5424,Z1555,Z1555⟩,⟨Z2415,(R Z7736 u28 28),Z2415,Z2415⟩,Z3477⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5656 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2634 u52 52),Z3691⟩,⟨⟨(R Z1098 u30 30),(R Z5121 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,(R u57 Z2942 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4077 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),(R Z5193 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6890,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4734 u14 14) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1373,(R Z5338 u90 90),Z1373,Z1373⟩,⟨(R u108 Z2280 108),(R Z7401 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z644,(R (R (R Z4939 u14 14) u78 78) u90 90),Z644,Z644⟩,⟨Z1589,Z5494,Z1589,Z1589⟩,Z2454,Z3550⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5034 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),Z5715,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u117 Z2764 117),Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),(R Z6936 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4762 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1443 u90 90),(R (R Z5358 u90 90) u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2330,(R Z7522 u28 28),Z2330,Z2330⟩,Z3376⟩,⟨⟨(R u71 Z736 71),(R (R Z4959 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2507,Z3596⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5061 u84 84) u100 100),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1894 u53 53),Z5817,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u120 (R u117 Z2853 117) 120),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5252 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7000 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4843 u100 100),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1490,(R Z5392 u90 90),Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R Z7594 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨Z803,(R (R Z4980 u14 14) u78 78),Z803,Z803⟩,⟨Z1658,Z5606,Z1658,Z1658⟩,Z2579,Z3647⟩,⟨⟨(R u117 Z1062 117),(R (R Z5081 u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z6131 u28 28),Z1937,Z1937⟩,(R u120 Z2912 120),Z3866⟩⟩,⟨⟨⟨Z292,Z4379,Z292,Z292⟩,⟨(R (R Z1310 u28 28) u30 30),Z5302,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7131 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1560,Z5436,Z1560,Z1560⟩,⟨(R u107 Z2428 107),(R Z7749 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩,⟨⟨(R u65 Z851 65),(R (R Z5002 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R Z5665 u100 100),Z1720,Z1720⟩,(R u116 Z2645 116),Z3708⟩,⟨⟨Z1103,(R Z5142 u84 84),Z1103,Z1103⟩,⟨(R Z1973 u118 118),Z6419,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2946 57),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4053 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,(R Z5156 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z6550 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4399,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1358,(R Z5320 u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7214,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1572,Z5454,Z1572,Z1572⟩,(R u107 Z2434 107),Z3517⟩,⟨⟨Z864,(R (R Z5010 u14 14) u78 78),Z864,Z864⟩,⟨Z1732,(R Z5680 u100 100),Z1732,Z1732⟩,Z2655,Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4084 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1145 7),(R Z5198 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1384,(R Z5344 u90 90),Z1384,Z1384⟩,⟨Z2299,(R Z7434 u28 28),Z2299,Z2299⟩,Z3321⟩,⟨⟨Z651,(R (R (R Z4945 u14 14) u78 78) u90 90),Z651,Z651⟩,⟨Z1595,Z5515,Z1595,Z1595⟩,(R (R Z2480 u44 44) u64 64),Z3569⟩,⟨⟨Z918,(R (R Z5041 u14 14) u78 78),Z918,Z918⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,(R (R u117 Z2771 117) u125 125),Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4147 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z5224,Z1184,Z1184⟩,⟨(R Z2078 u100 100),Z6958,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R Z4793 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5367 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u125 125),Z7534,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z746 71),(R (R Z4966 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z5559,Z1637,Z1637⟩,(R u121 (R u117 Z2538 117) 121),Z3614⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5067 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u117 Z1905 117),Z5831,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 Z2860 120),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1244 57),Z5267,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2143,Z7068,Z2143,Z2143⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z515 u43 43),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),(R Z5403 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),(R Z7690 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩,⟨⟨Z811,(R (R Z4986 u14 14) u78 78),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2586 u52 52),Z3663⟩,⟨⟨Z1077,(R Z5094 u84 84),Z1077,Z1077⟩,⟨Z1949,(R Z6310 u28 28),Z1949,Z1949⟩,(R u120 (R u116 Z2923 116) 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u118 118),(R Z5172 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z6626,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),Z4523,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5327 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),(R Z7297 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3291 126)⟩,⟨⟨Z599,(R (R Z4930 u14 14) u78 78),Z599,Z599⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,(R u107 Z2439 107),Z3528⟩,⟨⟨Z877,(R (R Z5015 u14 14) u78 78),Z877,Z877⟩,⟨Z1746,(R Z5687 u100 100),Z1746,Z1746⟩,(R u116 Z2694 116),Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4095 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1151,(R Z5203 u90 90),Z1151,Z1151⟩,⟨Z2041,Z6918,Z2041,Z2041⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4744 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1391,(R Z5350 u90 90),Z1391,Z1391⟩,⟨Z2318,(R Z7447 u28 28),Z2318,Z2318⟩,Z3333⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1601,(R Z5524 u100 100),Z1601,Z1601⟩,(R u108 Z2491 108),Z3575⟩,⟨⟨Z940,(R (R Z5049 u14 14) u78 78),Z940,Z940⟩,⟨(R (R Z1814 u67 67) u100 100),Z5752,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R Z2795 u53 53) u56 56),Z3783⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4187 u84 84),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R Z1207 u8 8) u56 56),Z5234,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u57 Z2100 57),Z6976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨Z450,Z4812,Z450,Z450⟩,⟨Z1475,(R Z5374 u90 90),Z1475,Z1475⟩,⟨Z2348,(R Z7568 u28 28),Z2348,Z2348⟩,Z3412⟩,⟨⟨Z764,(R (R Z4971 u14 14) u78 78),Z764,Z764⟩,⟨Z1649,Z5576,Z1649,Z1649⟩,(R u121 Z2547 121),Z3619⟩,⟨⟨(R Z1046 u53 53),(R (R Z5073 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,Z5852,Z1919,Z1919⟩,(R u117 Z2865 117),Z3858⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4311 u90 90),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u44 44),Z7092,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5411 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2404,(R Z7733 u28 28),Z2404,Z2404⟩,Z3471⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2611 u118 118),Z3677⟩,⟨⟨Z1088,(R Z5109 u84 84),Z1088,Z1088⟩,⟨Z1955,(R Z6362 u28 28),Z1955,Z1955⟩,(R u57 Z2939 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4072 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u118 118),(R Z5181 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),Z6887,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4627,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5332 u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7337,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z621 u14 14),(R (R Z4936 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1585,Z5482,Z1585,Z1585⟩,(R u107 Z2444 107),Z3545⟩,⟨⟨Z897,(R (R Z5029 u14 14) u78 78),Z897,Z897⟩,⟨Z1758,(R Z5700 u100 100),Z1758,Z1758⟩,(R u117 Z2757 117),Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4103 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6925,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4750 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5355 u90 90) u100 100),Z1427,Z1427⟩,⟨Z2323,(R Z7502 u28 28),Z2323,Z2323⟩,Z3372⟩,⟨⟨(R u7 Z723 7),(R (R Z4955 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1605,Z5532,Z1605,Z1605⟩,(R u108 Z2498 108),Z3591⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5058 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5777,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R (R Z2848 u53 53) u56 56),Z3811⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),Z4213,(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z6995 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z462 u14 14),Z4828,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1484,(R Z5381 u90 90),Z1484,Z1484⟩,⟨(R u62 Z2360 62),(R Z7590 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨(R (R Z782 u8 8) u14 14),(R (R Z4977 u14 14) u78 78),(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1655,Z5598,Z1655,Z1655⟩,Z2560,Z3642⟩,⟨⟨Z1054,(R (R Z5077 u84 84) u90 90),Z1054,Z1054⟩,⟨Z1930,Z6111,Z1930,Z1930⟩,(R u120 (R u116 Z2909 116) 120),Z3862⟩⟩,⟨⟨⟨Z285,Z4331,Z285,Z285⟩,⟨(R u121 Z1280 121),Z5296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2177 108),(R Z7128 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3232 u64 64)⟩,⟨⟨Z547,(R (R (R Z4914 u14 14) u78 78) u84 84),Z547,Z547⟩,⟨Z1556,Z5425,Z1556,Z1556⟩,⟨(R Z2423 u43 43),(R Z7742 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5657 u100 100),Z1706,Z1706⟩,(R Z2635 u52 52),Z3692⟩,⟨⟨(R Z1100 u30 30),(R Z5126 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1965,Z6390,Z1965,Z1965⟩,(R u57 Z2943 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4079 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R Z5194 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6891 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1374,(R Z5339 u90 90),Z1374,Z1374⟩,⟨(R u108 Z2284 108),Z7402,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1590,Z5498,Z1590,Z1590⟩,Z2458,Z3563⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5035 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1762 u100 100),Z5725,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z5216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2070 120),Z6947,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z424 65),(R Z4768 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2332,(R Z7523 u28 28),Z2332,Z2332⟩,Z3378⟩,⟨⟨(R u71 Z739 71),(R (R Z4960 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5543,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3610⟩,⟨⟨(R Z969 u67 67),(R Z5062 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1899,Z5818,Z1899,Z1899⟩,(R u120 (R u117 Z2854 117) 120),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5257 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7016,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 Z3188 62)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4860,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1495 u125 125),(R Z5396 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),(R Z7596 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3437⟩,⟨⟨Z804,(R (R Z4981 u14 14) u78 78),Z804,Z804⟩,⟨(R u1 Z1663 1),Z5607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2581 u52 52),Z3649⟩,⟨⟨(R u117 Z1064 117),(R (R Z5083 u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,(R u120 Z2913 120),Z3868⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4383,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5313 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7132 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3246⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1562,Z5437,Z1562,Z1562⟩,⟨Z2429,(R Z7754 u28 28),Z2429,Z2429⟩,Z3508⟩,⟨⟨(R u65 Z853 65),(R (R Z5004 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5666 u100 100),Z1723,Z1723⟩,(R u116 Z2646 116),Z3710⟩,⟨⟨Z1104,(R Z5146 u84 84),Z1104,Z1104⟩,⟨(R Z1974 u118 118),(R Z6494 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2947 57),(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4055 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,(R Z5165 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1986 7),(R Z6558 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z318 71),Z4419,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1360,(R Z5321 u90 90),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R Z4926 u14 14) u78 78),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1574,Z5458,Z1574,Z1574⟩,Z2435,Z3519⟩,⟨⟨Z866,(R (R Z5011 u14 14) u78 78),Z866,Z866⟩,⟨Z1734,(R Z5681 u100 100),Z1734,Z1734⟩,Z2659,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4089 u14 14) u78 78),Z35,Z35⟩,⟨(R u7 Z1146 7),(R Z5200 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z6896,Z2024,Z2024⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4740 u14 14) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1388,(R Z5345 u90 90),Z1388,Z1388⟩,⟨Z2308,(R Z7444 u28 28),Z2308,Z2308⟩,Z3322⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,Z5519,Z1597,Z1597⟩,(R u108 Z2481 108),Z3570⟩,⟨⟨Z921,(R (R Z5042 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1790 u43 43),Z5741,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2789 62),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4149 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1187,Z5227,Z1187,Z1187⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨Z436,Z4799,Z436,Z436⟩,⟨(R Z1470 u30 30),(R Z5368 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u125 125),Z7536,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4967 u14 14) u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5565,Z1640,Z1640⟩,(R u121 Z2541 121),Z3615⟩,⟨⟨Z1023,(R Z5068 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z5837,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2862 117),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),Z5269,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2154,(R Z7072 u28 28),Z2154,Z2154⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4906 u14 14) u78 78) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1530 126),(R Z5406 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u78 78),(R Z7691 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3449⟩,⟨⟨(R u1 Z814 1),(R (R Z4989 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2590 116),Z3670⟩,⟨⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,(R u120 Z2924 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4063 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1125 u118 118),(R Z5176 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),Z4531,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5328 u90 90) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7314,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z615,(R (R Z4931 u14 14) u78 78),Z615,Z615⟩,⟨Z1582,Z5471,Z1582,Z1582⟩,(R u107 Z2440 107),Z3530⟩,⟨⟨Z879,(R (R Z5016 u14 14) u78 78),Z879,Z879⟩,⟨Z1755,(R Z5688 u100 100),Z1755,Z1755⟩,(R u120 (R u116 Z2697 116) 120),Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4096 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u8 8),Z6919,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4745 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R Z5351 u90 90),Z1392,Z1392⟩,⟨Z2319,(R Z7448 u28 28),Z2319,Z2319⟩,Z3337⟩,⟨⟨(R u7 Z716 7),(R (R Z4952 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1602,(R Z5526 u100 100),Z1602,Z1602⟩,(R u108 Z2493 108),Z3578⟩,⟨⟨Z943,(R (R Z5050 u14 14) u78 78),Z943,Z943⟩,⟨Z1819,Z5762,Z1819,Z1819⟩,Z2825,Z3784⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4195,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1210,(R Z5235 u100 100),Z1210,Z1210⟩,⟨(R u57 Z2102 57),(R Z6982 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨Z456,Z4813,Z456,Z456⟩,⟨Z1478,(R Z5375 u90 90),Z1478,Z1478⟩,⟨(R u62 Z2351 62),(R Z7578 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3413⟩,⟨⟨Z768,(R (R Z4972 u14 14) u78 78),Z768,Z768⟩,⟨Z1652,Z5586,Z1652,Z1652⟩,(R u121 Z2548 121),Z3620⟩,⟨⟨(R Z1049 u53 53),(R (R Z5074 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,(R u117 Z2866 117),Z3859⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z4312 u90 90),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u121 Z1276 121),Z5287,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,Z7094,Z2161,Z2161⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,(R Z5417 u90 90),Z1553,Z1553⟩,⟨Z2409,(R Z7734 u28 28),Z2409,Z2409⟩,Z3472⟩,⟨⟨Z833,(R (R (R Z4994 u14 14) u78 78) u100 100),Z833,Z833⟩,⟨(R u65 Z1701 65),(R Z5653 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3689⟩,⟨⟨Z1089,(R Z5114 u84 84),Z1089,Z1089⟩,⟨Z1957,Z6366,Z1957,Z1957⟩,(R u57 Z2940 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4073 u14 14) u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5182 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z6888,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4691,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5333 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7354 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z638,(R (R (R Z4937 u14 14) u78 78) u90 90),Z638,Z638⟩,⟨Z1586,Z5488,Z1586,Z1586⟩,(R u107 Z2446 107),Z3546⟩,⟨⟨Z909,(R (R Z5030 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1759 u100 100),Z5710,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u117 Z2758 117),Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4113 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1167 71),(R Z5210 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6926,Z2058,Z2058⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z396 1),(R Z4751 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2325,Z7506,Z2325,Z2325⟩,Z3373⟩,⟨⟨(R u7 Z725 7),(R (R Z4956 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5534,Z1606,Z1606⟩,Z2500,Z3593⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5059 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,(R (R Z2849 u53 53) u56 56),Z3813⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),Z4215,(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R u120 Z1223 120),Z5246,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),(R Z6996 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z470,Z4837,Z470,Z470⟩,⟨Z1485,(R Z5390 u90 90),Z1485,Z1485⟩,⟨(R u62 Z2362 62),(R Z7591 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨Z794,(R (R Z4978 u14 14) u78 78),Z794,Z794⟩,⟨Z1656,Z5601,Z1656,Z1656⟩,Z2566,Z3644⟩,⟨⟨(R u117 Z1056 117),(R (R Z5078 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,(R u120 (R u116 Z2910 116) 120),Z3863⟩⟩,⟨⟨⟨Z286,Z4339,Z286,Z286⟩,⟨(R Z1282 u90 90),Z5298,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,(R Z7129 u28 28),Z2187,Z2187⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z4915 u14 14) u78 78) u84 84),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1557,Z5429,Z1557,Z1557⟩,⟨(R Z2426 u43 43),(R Z7743 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,(R u116 Z2642 116),Z3696⟩,⟨⟨(R Z1101 u30 30),(R (R Z5133 u84 84) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1968,Z6398,Z1968,Z1968⟩,(R u57 Z2944 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4080 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),(R Z5195 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6892,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4736 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,(R (R Z5340 u90 90) u100 100),Z1377,Z1377⟩,⟨(R u108 Z2287 108),Z7410,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1591,Z5502,Z1591,Z1591⟩,Z2463,Z3564⟩,⟨⟨(R Z915 u90 90),(R (R Z5036 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1764 u100 100),Z5726,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4127 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z5221,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z6949 u28 28),Z2071,Z2071⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z427 65),Z4776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1445 u84 84),(R (R Z5362 u90 90) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2336,(R Z7524 u28 28),Z2336,Z2336⟩,Z3380⟩,⟨⟨(R u71 Z740 71),(R (R Z4961 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5544,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2521 57),Z3611⟩,⟨⟨Z971,(R Z5063 u84 84),Z971,Z971⟩,⟨(R u117 Z1900 117),Z5821,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2855 117) 120),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z490 u90 90),Z4867,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1496 u125 125),(R Z5397 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2382 126),(R Z7633 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3439⟩,⟨⟨(R Z806 u78 78),(R (R Z4983 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1666 1),Z5609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2582 u52 52),Z3651⟩,⟨⟨(R u117 Z1067 117),(R (R Z5086 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,(R Z6194 u28 28),Z1945,Z1945⟩,(R u120 Z2914 120),Z3873⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4391,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1312 u28 28),(R Z5314 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7134 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3255⟩,⟨⟨(R u108 Z582 108),(R (R Z4922 u14 14) u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1563,Z5441,Z1563,Z1563⟩,⟨Z2430,(R Z7760 u28 28),Z2430,Z2430⟩,Z3509⟩,⟨⟨(R u65 Z854 65),(R (R Z5005 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5667 u100 100),Z1724,Z1724⟩,(R u116 Z2647 116),Z3712⟩,⟨⟨Z1105,(R Z5149 u84 84),Z1105,Z1105⟩,⟨(R Z1975 u118 118),(R Z6534 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2948 57),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,(R Z5167 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z6566 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R Z4469 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R Z5325 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2230 107),(R Z7248 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u108 Z591 108),(R (R Z4927 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1579,Z5462,Z1579,Z1579⟩,Z2437,Z3522⟩,⟨⟨Z873,(R (R Z5013 u14 14) u78 78),Z873,Z873⟩,⟨Z1743,(R Z5685 u100 100),Z1743,Z1743⟩,Z2665,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4091 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5201 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4741 u14 14) u78 78),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1389,(R Z5346 u90 90),Z1389,Z1389⟩,⟨Z2310,(R Z7445 u28 28),Z2310,Z2310⟩,Z3323⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,(R Z5521 u100 100),Z1598,Z1598⟩,Z2482,Z3572⟩,⟨⟨Z926,(R (R Z5045 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1791 u43 43),Z5742,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2790 62),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,Z5229,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6965,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z440,Z4800,Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z5371 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2346 u125 125),Z7549,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩,⟨⟨(R u71 Z751 71),(R (R Z4968 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1641,Z5566,Z1641,Z1641⟩,(R u121 Z2542 121),Z3616⟩,⟨⟨Z1025,(R Z5071 u84 84),Z1025,Z1025⟩,⟨(R u117 Z1911 117),Z5841,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2863 117),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u44 44),(R Z7085 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1535 126),(R Z5407 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z7692 u28 28),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5637,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596,Z3672⟩,⟨⟨Z1082,(R Z5101 u84 84),Z1082,Z1082⟩,⟨Z1952,Z6351,Z1952,Z1952⟩,(R u120 (R Z2928 u118 118) 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4067 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u118 118),(R Z5177 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),Z4567,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R Z5329 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7322 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R u126 Z3293 126)⟩,⟨⟨Z618,(R (R Z4932 u14 14) u78 78),Z618,Z618⟩,⟨Z1583,Z5472,Z1583,Z1583⟩,Z2441,Z3531⟩,⟨⟨Z882,(R (R Z5019 u14 14) u78 78),Z882,Z882⟩,⟨Z1756,(R Z5693 u100 100),Z1756,Z1756⟩,(R u120 (R u116 Z2703 116) 120),Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4097 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),(R Z5207 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6920,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u57 Z3033 57)⟩,⟨⟨Z387,(R (R Z4746 u14 14) u78 78),Z387,Z387⟩,⟨Z1393,(R (R Z5352 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2320,(R Z7450 u28 28),Z2320,Z2320⟩,Z3339⟩,⟨⟨(R u7 Z720 7),(R (R Z4953 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1603,(R Z5527 u100 100),Z1603,Z1603⟩,Z2495,Z3579⟩,⟨⟨Z958,(R (R Z5056 u14 14) u78 78),Z958,Z958⟩,⟨(R (R Z1839 u44 44) u52 52),Z5767,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2842,Z3787⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z4199,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R u120 Z1212 120),Z5237,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨Z460,Z4818,Z460,Z460⟩,⟨Z1479,(R Z5376 u90 90),Z1479,Z1479⟩,⟨(R u62 Z2354 62),(R Z7588 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3422⟩,⟨⟨Z777,(R (R Z4973 u14 14) u78 78),Z777,Z777⟩,⟨Z1653,(R Z5587 u100 100),Z1653,Z1653⟩,(R u121 (R u117 Z2550 117) 121),Z3632⟩,⟨⟨Z1051,(R (R Z5075 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,Z2868,Z3860⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4315,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u121 Z1277 121),Z5291,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u44 44),(R Z7097 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3211⟩,⟨⟨(R Z540 u67 67),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1554,Z5421,Z1554,Z1554⟩,⟨Z2411,(R Z7735 u28 28),Z2411,Z2411⟩,Z3475⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5655 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z3690⟩,⟨⟨(R Z1097 u30 30),(R Z5120 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,Z6367,Z1959,Z1959⟩,(R u57 Z2941 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4075 u14 14) u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5192 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6889,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5334 u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7356 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R u126 Z3303 126)⟩,⟨⟨Z641,(R (R (R Z4938 u14 14) u78 78) u90 90),Z641,Z641⟩,⟨Z1588,Z5493,Z1588,Z1588⟩,Z2451,Z3547⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5031 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1760 u100 100),Z5711,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u117 Z2761 117),Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4115 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1169 71),Z5211,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),Z6931,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4752 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5357 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2326,(R Z7512 u28 28),Z2326,Z2326⟩,Z3375⟩,⟨⟨(R u71 Z733 71),(R (R Z4958 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5536,Z1614,Z1614⟩,Z2504,Z3595⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5060 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1893,Z5788,Z1893,Z1893⟩,(R u120 (R u117 Z2852 117) 120),Z3817⟩⟩,⟨⟨⟨Z194,Z4223,Z194,Z194⟩,⟨(R u120 Z1224 120),(R Z5247 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6998 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 Z3181 62)⟩,⟨⟨Z481,(R Z4838 u100 100),Z481,Z481⟩,⟨Z1487,(R Z5391 u90 90),Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R Z7592 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3428⟩,⟨⟨Z801,(R (R (R Z4979 u14 14) u78 78) u100 100),Z801,Z801⟩,⟨Z1657,Z5602,Z1657,Z1657⟩,Z2567,Z3645⟩,⟨⟨(R u117 Z1058 117),(R (R Z5080 u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,(R Z6130 u28 28),Z1936,Z1936⟩,(R u120 (R u116 Z2911 116) 120),Z3864⟩⟩,⟨⟨⟨Z289,Z4347,Z289,Z289⟩,⟨Z1296,Z5301,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7130 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z4919 u14 14) u78 78) u84 84),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1558,Z5435,Z1558,Z1558⟩,⟨(R Z2427 u43 43),(R Z7745 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1714,(R Z5664 u100 100),Z1714,Z1714⟩,(R u116 Z2643 116),Z3707⟩,⟨⟨(R Z1102 u30 30),(R Z5138 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1971 u118 118),(R Z6410 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2945 57),(R (R Z3973 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4081 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6893,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4737 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R Z5341 u90 90),Z1378,Z1378⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7413 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3317⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1592,Z5508,Z1592,Z1592⟩,(R (R Z2475 u44 44) u64 64),Z3566⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5037 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4135 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z5222,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),Z6950,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),Z4778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2339,(R Z7526 u28 28),Z2339,Z2339⟩,Z3382⟩,⟨⟨(R u71 Z742 71),(R (R Z4964 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5545,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2522 57),Z3612⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5065 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,Z5822,Z1902,Z1902⟩,(R u120 Z2856 120),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z5261,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7043 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4878,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1497 u125 125),(R Z5401 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2386 126),(R Z7644 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨(R Z807 u78 78),(R (R Z4984 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1672 1),Z5610,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2584 u52 52),Z3656⟩,⟨⟨Z1070,(R (R Z5087 u84 84) u90 90),Z1070,Z1070⟩,⟨Z1946,Z6202,Z1946,Z1946⟩,(R u120 (R u116 Z2921 116) 120),Z3874⟩⟩,⟨⟨⟨(R Z297 u78 78),Z4393,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5315 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7192 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3257⟩,⟨⟨(R u68 Z586 68),(R (R Z4923 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1566,Z5442,Z1566,Z1566⟩,Z2431,Z3512⟩,⟨⟨(R u65 Z856 65),(R (R Z5006 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5670 u100 100),Z1726,Z1726⟩,(R u116 Z2649 116),Z3713⟩,⟨⟨Z1107,(R Z5150 u84 84),Z1107,Z1107⟩,⟨(R Z1976 u118 118),(R Z6538 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2949 121),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27353 ok27353)
