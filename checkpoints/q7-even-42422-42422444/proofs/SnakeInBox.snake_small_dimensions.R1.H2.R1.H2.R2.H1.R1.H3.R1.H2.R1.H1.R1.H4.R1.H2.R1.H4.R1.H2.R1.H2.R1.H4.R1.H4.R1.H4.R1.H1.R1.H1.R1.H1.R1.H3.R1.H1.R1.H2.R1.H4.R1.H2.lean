import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s26260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117019160485757030) (lf 90117) (lf 90117)) (node (lf 105563922071696) (lf 1144008871808286764) (lf 105563922071696) (lf 105563922071696)) (node (lf 7449731147) (lf 1103500666968145956) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 891813891624452122) (lf 16711884985) (lf 16711884985))) (node (node (lf 79790579942186610048679940) (lf 119852807815192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611177100) (lf 1035944469373550644) (lf 11611177100) (lf 11611177100)) (node (lf 118211661586583) (lf 693629112627183624) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 122058139484208) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 819740898920677404) (lf 1543675923) (lf 1543675923)) (node (lf 532539) (lf 126450682888250) (lf 532539) (lf 532539)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (lf 3408225)) (node (node (lf 85232590957989897477251082) (lf 918834384642424872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 882806691967041556) (lf 1892581) (lf 1892581)) (lf 954848892238331932))) (node (node (node (lf 1597573) (lf 3892641816) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 954863182198259764) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107619411) (lf 1103503967650562116) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 891813892027105312) (lf 3227907) (lf 3227907))) (node (node (lf 1400971) (lf 981902372551442456) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 136347495694388) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 7969732104954111623176) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522869) (lf 999906881764573252) (lf 3522869) (lf 3522869))) (node (node (lf 29139004497941) (lf 7822284264148849655836) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 1026940568519524410) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 7969714092754625363980) (lf 140202699579551) (lf 140202699579551)) (lf 3342703)) (node (node (lf 86322065875085) (lf 981890277923356712) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 9150611997831264501844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 6051252714582900473878) (lf 974947) (lf 974947)) (lf 9060483112))) (node (node (node (lf 1409392645) (lf 117653515960344) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 136347495383092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531270608053633044) (lf 828739306377019400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 972867685371478052) (lf 3293453) (lf 3293453))) (node (node (lf 253963) (lf 774704900767809564) (lf 253963) (lf 253963)) (node (lf 65425170161703) (lf 1144014369366540342) (lf 65425170161703) (lf 65425170161703)) (node (lf 103971162662587912732344344) (lf 882806691161735176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227975) (lf 8191327255104513048646) (lf 3227975) (lf 3227975))) (node (node (lf 30238650343447) (lf 8412679153700431380508) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356162593) (lf 1116998268757803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 7231799298206673846292) (lf 1876195) (lf 1876195)) (lf 3359103)) (node (node (lf 4228112411) (lf 1035944469373550632) (lf 4228112411) (lf 4228112411)) (node (lf 12101460469257547055112) (lf 1117012562409160794) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1108019663920054450) (lf 7969741119849947774998) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 125351036878859))) (node (node (node (lf 73735) (lf 112155286781976) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 6443040820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 666607519023661064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522841) (lf 891813892429758502) (lf 3522841) (lf 3522841))) (node (node (lf 1695919) (lf 7822194192156302082076) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 105557948629050) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 7969903241739952013320) (lf 121510733373595) (lf 121510733373595)) (lf 3424597)) (node (node (lf 13745439023113) (lf 1144008871808172072) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 1035944469373550664) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 6272631656766815633428) (lf 15369789605) (lf 15369789605)) (lf 9060286488)) (node (node (lf 35736342749213) (lf 963864884029063212) (lf 35736342749213) (lf 35736342749213)) (node (lf 182524098199620) (lf 134702523547656) (lf 182524098199620) (lf 182524098199620)) (node (lf 16712130791) (lf 7453367393773962166294) (lf 16712130791) (lf 16712130791)) (lf 139646432919563)))) (node (node (node (node (lf 155655) (lf 819740897712504856) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 94564443029548) (lf 6644080675) (lf 6644080675)) (node (lf 1695947) (lf 1103490771497566246) (lf 1695947) (lf 1695947)) (node (lf 2089087) (lf 7305649331493499338784) (lf 2089087) (lf 2089087))) (node (node (lf 79174032212100) (lf 136347495497752) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 117654187327540) (lf 4228259887) (lf 4228259887)) (node (lf 135804116066455) (lf 720650710391455752) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162411) (lf 972885277557686320) (lf 3162411) (lf 3162411))) (node (node (lf 3422773267) (lf 8412535038512355262492) (lf 3422773267) (lf 3422773267)) (node (lf 532533) (lf 981896874993221690) (lf 532533) (lf 532533)) (node (lf 69825364451415) (lf 675616913140924428) (lf 69825364451415) (lf 69825364451415)) (lf 3375461)) (node (node (lf 8043492070650799079562) (lf 105557411708968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 8486529206778466173004) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882660) (lf 999900282278887444) (lf 16644882660) (lf 16644882660)) (lf 3489988615))) (node (node (node (lf 1204363) (lf 6442778648) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1026920777309929524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295916691) (lf 134703462858822) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 81000833945388945089052676) (lf 1117010363385823256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681310224) (lf 1144039658134208564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106505241) (lf 7231871349203642138632) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871))) (node (node (lf 46732801122309) (lf 954848888547246108) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691372719) (lf 126450683084858) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144036915530023070) (lf 7969759128750899150860) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424627)) (node (node (lf 121506572181645) (lf 112155286896680) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059)) (lf 100059182432267))) (node (node (node (lf 4630814725) (lf 126450682724376) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 954868679756480564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510599237829) (lf 5682263782215928414216) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244303) (lf 972878685588357156) (lf 3244303) (lf 3244303))) (node (node (lf 1187975) (lf 864776894657396764) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 8412670160794827784246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354006221012) (lf 999900281473581064) (lf 136354006221012) (lf 136354006221012)) (lf 3457353)) (node (node (lf 84023517546404981246148614) (lf 9150566931048665137180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115624272032) (lf 8486457142587358347328) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 6125012668180596998164) (lf 15504007363) (lf 15504007363)) (lf 9059893259)) (node (node (lf 6375858207) (lf 117654187327528) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 9372063002007264231514) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 882787994900496406) (lf 2023543) (lf 2023543)) (lf 100059450884107))) (node (node (node (lf 1122439) (lf 6442926104) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 139646433034292) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151174) (lf 6124994647185017716744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 101166210727974) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 85765799706652) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 981890277923356730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 5682263784414951669772) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359063)) (node (node (lf 48929945346057) (lf 4832264232) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 1117010363385823304) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8191093040436098662420) (lf 61029808136231) (lf 61029808136231)) (lf 117656804573208)) (node (node (lf 53330676293661) (lf 1035922479140732972) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832738507) (lf 1103490769752735756) (lf 14832738507) (lf 14832738507)) (node (lf 17114783959) (lf 6051252716781923729434) (lf 17114783959) (lf 17114783959)) (lf 9060483144)))) (node (node (node (node (lf 286739) (lf 963856087935844376) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 134704670638128) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 7231871362397781671968) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9664798854) (lf 1035940071326973976) (lf 9664798854) (lf 9664798854)) (node (lf 7449468971) (lf 1144031961552699444) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 8191075019440519381000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 882809992917844030) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 85766739279900) (lf 14161191059) (lf 14161191059)) (node (lf 434205) (lf 963886874261880890) (lf 434205) (lf 434205)) (node (lf 105785658228184424664121374) (lf 6125012663782550487052) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539301)) (node (node (lf 1286173) (lf 117653516009512) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 8412679184486756958292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1654954) (lf 7969876226739257507860) (lf 1654954) (lf 1654954)) (lf 100064618266664))) (node (node (node (lf 1597587) (lf 954857684640038936) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 4832313396) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 8191327234213792120864) (lf 3227913) (lf 3227913))) (node (node (lf 95118293049477) (lf 125351037239320) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 963870381587251254) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 765686706665242632) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309887) (lf 122058139615326) (lf 3309887) (lf 3309887))) (node (node (lf 117108525670533) (lf 1144000075715379228) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117023) (lf 1144039658134208570) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818520) (lf 891813890684928012) (lf 193520556818520) (lf 193520556818520)) (lf 3408249)) (node (node (lf 990878240020267148) (lf 139646433034280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 1144031961552781398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007267) (lf 738672805482364950) (lf 2007267) (lf 2007267)) (lf 4832264203))) (node (node (node (lf 13221568645) (lf 918834384642424856) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1026926274868150324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 666607514862911496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 8191246171619522560036) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 85768349745180) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 8412679167994082541622) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 7305793433487435923464) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 118209782145171) (lf 9371972895929856196636) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 1035933474257371200) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7969687075554907602964) (lf 1876069) (lf 1876069)) (lf 85770966892568)) (node (node (lf 14966595743) (lf 1035953265466703912) (lf 14966595743) (lf 14966595743)) (node (lf 13758980291) (lf 1144040757645852768) (lf 13758980291) (lf 13758980291)) (node (lf 8121147447) (lf 882806692101259286) (lf 8121147447) (lf 8121147447)) (lf 9060286522))) (node (node (node (lf 1122313) (lf 139646432919576) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 112156629106740) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748119) (lf 7231799291609604079624) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244321) (lf 7969885243834116915238) (lf 3244321) (lf 3244321))) (node (node (lf 3288604689) (lf 954848888547082268) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1116998268757737530) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 6272559594774731063308) (lf 14832853205) (lf 14832853205)) (lf 3359067)) (node (node (lf 48930482233353) (lf 119852807651368) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734143692867) (lf 125351037239368) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007367) (lf 7305658332095684329492) (lf 15504007367) (lf 15504007367)) (lf 136348502523928)) (node (node (lf 87046201075363972919820304) (lf 94562832302124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14832738501) (lf 1103500665894404116) (lf 14832738501) (lf 14832738501)) (node (lf 16577650871) (lf 7305631313796454940698) (lf 16577650871) (lf 16577650871)) (lf 1026938371845161046)))) (node (node (node (node (lf 1106053) (lf 1116978477548142616) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 9371972904725949218860) (lf 15235080355) (lf 15235080355)) (node (lf 13826097296) (lf 134704671424600) (lf 13826097296) (lf 13826097296)) (node (lf 17114579134) (lf 101165807566880) (lf 17114579134) (lf 17114579134))) (node (node (lf 352267) (lf 1026937269984591896) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1117012562409111604) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 828752500516749320) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 104465953570878) (lf 3309873) (lf 3309873))) (node (node (lf 12013756563) (lf 85768349892636) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 981902372551442490) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 6051252709085342334988) (lf 122610245099679) (lf 122610245099679)) (lf 3162479)) (node (node (lf 18143888187405) (lf 126450682773544) (lf 18143888187405) (lf 18143888187405)) (node (lf 47833655337027) (lf 1035944469373648980) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493358686254) (lf 891794097462362132) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 9060286504))) (node (node (node (lf 872488965) (lf 105557411659800) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 119852807700532) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734814781461) (lf 6051162634893771505672) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 828755800930730020) (lf 3178765) (lf 3178765))) (node (node (lf 7527046280383705464964) (lf 1035953265466703896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 7822284278442500816950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769417) (lf 855758700152225800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227973) (lf 8191327250706466537534) (lf 3227973) (lf 3227973))) (node (node (lf 116558232961156) (lf 8486457122796149047324) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287591070) (lf 954868679756546112) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556769312) (lf 6124994653782087483412) (lf 193520556769312) (lf 193520556769312)) (lf 3506553)) (node (node (lf 2214846487) (lf 963886874261880872) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 9371981935014948159574) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 747680004737122326) (lf 2023603) (lf 2023603)) (lf 117656804573236))) (node (node (node (lf 11074183301) (lf 1035927976698888216) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 112155286896692) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834291348) (lf 7305577260705321746440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 891803990382477350) (lf 3227927) (lf 3227927))) (node (node (lf 1433735) (lf 6715389547731715719196) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 1026920777310273590) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 7453376393276635529224) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457357)) (node (node (lf 963870385950048390) (lf 94562832187432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6644359235) (lf 1035940071326974024) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 7231844334202947633172) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9328558104)) (node (node (lf 12819095703) (lf 864785690750517292) (lf 12819095703) (lf 12819095703)) (node (lf 14698504387) (lf 1103464381204840456) (lf 14698504387) (lf 14698504387)) (node (lf 7986798679) (lf 7305766419586253045782) (lf 7986798679) (lf 7986798679)) (lf 119852807700491))) (node (node (node (lf 22541666230281) (lf 1116998268757737496) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119165653132) (lf 963886874261880884) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 8191029983444245594120) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162407) (lf 104465953177648) (lf 3162407) (lf 3162407))) (node (node (lf 10805715081) (lf 1035913683047710748) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 117653516124218) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997)) (lf 3211615)) (node (node (lf 50029859676187) (lf 136347495333928) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042086981) (lf 1117018059967332424) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 101165002260500) (lf 15503777959) (lf 15503777959)) (lf 85771235524636)) (node (node (lf 88521290514576) (lf 94564442914860) (lf 88521290514576) (lf 88521290514576)) (node (lf 990904631520952460) (lf 1103500666028621846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161176) (lf 828753601236353050) (lf 206716307161176) (lf 206716307161176)) (lf 126452897726560))))) (node (node (node (node (node (lf 155653) (lf 85764591550488) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 1103503965503078436) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 7305793443383040573466) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 79791760533807327459983364) (lf 6443040792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1117009263874179124) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 828747002958528520) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326247) (lf 12348932144) (lf 3326247) (lf 3326247))) (node (node (lf 1812111379) (lf 7822239228152575868956) (lf 1812111379) (lf 1812111379)) (node (lf 483381) (lf 136347495497786) (lf 483381) (lf 483381)) (node (lf 69825498701915) (lf 666609718046916620) (lf 69825498701915) (lf 69825498701915)) (lf 3440993)) (node (node (lf 120407194837147) (lf 954863182198259752) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 891813891221798932) (lf 16711999717) (lf 16711999717)) (lf 981870489734168604))) (node (node (node (lf 1204359) (lf 105557411561496) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 963870381587218484) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430150867) (lf 1103492972668338246) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 909828290536620064) (lf 3318163) (lf 3318163))) (node (node (lf 1663115) (lf 117654187327512) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 139646433230900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 8191093033839028895752) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359031) (lf 107764488454212) (lf 3359031) (lf 3359031))) (node (node (lf 46731190542357) (lf 8412580074508629049372) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672799) (lf 1035947767908483130) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144036915530088654) (lf 7969732107153134878732) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3482023)) (node (node (lf 88521223348365) (lf 105559559241768) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9371972926716181774420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 828750302432985110) (lf 974931) (lf 974931)) (lf 125353386082344))) (node (node (node (lf 2483134469) (lf 119852807651352) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 139646432919604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522401300) (lf 7305541231908302716936) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 855785095276511268) (lf 3326221) (lf 3326221))) (node (node (lf 647199) (lf 85765396955164) (lf 647199) (lf 647199)) (node (lf 11437260579116744491030) (lf 7822338321638029361206) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043093) (lf 891813890416492552) (lf 136903762043093) (lf 136903762043093)) (lf 3260743)) (node (node (lf 47832447000599) (lf 8486466129995403804700) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389089) (lf 7822338327135587500096) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 7305586274501646270484) (lf 15369789635) (lf 15369789635)) (lf 3383707)) (node (node (lf 6375596059) (lf 1117009263874179112) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061188665352) (lf 9371972930014716657754) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2040053) (lf 8191102048734865047574) (lf 2040053) (lf 2040053)) (lf 126450682724363))) (node (node (node (lf 188423) (lf 116553870163992) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 125351037042740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232641470535) (lf 5682272789415183171592) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395))) (node (node (lf 7600842271574581133446) (lf 774704904257503260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 918839882200645690) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 8191327221019652587528) (lf 122610245066955) (lf 122610245066955)) (lf 3473749)) (node (node (lf 48929945346069) (lf 100059182432296) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624729795) (lf 1117009263874179144) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 738671705970737172) (lf 15369543845) (lf 15369543845)) (lf 112159246352408)) (node (node (lf 35736342732825) (lf 981879282806980652) (lf 35736342732825) (lf 35736342732825)) (node (lf 1495237412451287052) (lf 1103490769484300296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130775) (lf 7969876227838769135638) (lf 16712130775) (lf 16712130775)) (lf 963875882433953856)))) (node (node (node (node (lf 155659) (lf 85765799510040) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1116987273641525292) (lf 2886000675) (lf 2886000675)) (node (lf 1695943) (lf 1103500667102363686) (lf 1695943) (lf 1695943)) (node (lf 69826438225983) (lf 7969732118148251156512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 79174032212100) (lf 139646433034264) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1026938369496236084) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 828750301493461000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195179) (lf 972886377069330480) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 8486322014807327686684) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 112156629106746) (lf 532525) (lf 532525)) (node (lf 69825364451407) (lf 828744804203675660) (lf 69825364451407) (lf 69825364451407)) (lf 3391845)) (node (node (lf 981871590655615114) (lf 4832313384) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026937276964839618) (lf 9150611993433217990732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15235375275) (lf 7969849205141493235732) (lf 15235375275) (lf 15235375275)) (lf 9060122664))) (node (node (node (lf 1335435) (lf 125351036780568) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1035927976698888244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698602707) (lf 1103500669518282826) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 882793495277371424) (lf 3383707) (lf 3383707))) (node (node (lf 81000834017446539126980612) (lf 1144031961552699416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 7305658325498614562824) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391803) (lf 108864000081990) (lf 3391803) (lf 3391803))) (node (node (lf 83417800140907063963435012) (lf 981870486714122268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691372703) (lf 136347495694394) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915261587614) (lf 891789696731316236) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3506547)) (node (node (lf 720662262378037388) (lf 116553870278696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023044291) (lf 1026938369496318038) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987)) (lf 3892740107))) (node (node (node (lf 9463472261) (lf 136347495333912) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 963875879145439284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 5903624711100845686792) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260687) (lf 101166076510244) (lf 3260687) (lf 3260687))) (node (node (lf 1302673) (lf 85766739132444) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 8486457137089800208438) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354006221012) (lf 101164197462024) (lf 136354006221012) (lf 136354006221012)) (lf 3490121)) (node (node (lf 84023517546408279848181766) (lf 1026906483659112476) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953567392) (lf 9150539929242110165056) (lf 12953567392) (lf 12953567392)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (lf 85770966892555)) (node (node (lf 10805829787) (lf 1026938369496236072) (lf 10805829787) (lf 10805829787)) (node (lf 12175202411205714526218) (lf 1035953265466703968) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523817079) (lf 891795194289455126) (lf 8523817079) (lf 8523817079)) (lf 963870384875814966))) (node (node (node (lf 1237127) (lf 125351036928024) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 954875276826345524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038939215151126) (lf 675614714117668872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326235) (lf 7969849215037097885734) (lf 3326235) (lf 3326235))) (node (node (lf 3288473613) (lf 864776894657495068) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 105559559241786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 5903624713299868942348) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424599)) (node (node (lf 18143619751945) (lf 112155286732840) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 1144031961552699464) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 747678905225494548) (lf 65427854647335) (lf 65427854647335)) (lf 9060483096)) (node (node (lf 53330676293657) (lf 1116987273641361452) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980237) (lf 1103500665357533196) (lf 13758980237) (lf 13758980237)) (node (lf 17114783927) (lf 6125039693076896153626) (lf 17114783927) (lf 17114783927)) (lf 116557293027412)))) (node (node (node (node (lf 548883) (lf 981870486713761816) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 8486466138791496826924) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 134705073340464) (lf 14966972615) (lf 14966972615)) (node (lf 17114775774) (lf 7305658338692754096160) (lf 17114775774) (lf 17114775774))) (node (node (lf 9664798852) (lf 963886874261880856) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 119853210615860) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 6125057697579801018376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211569) (lf 891817192172601406) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 918820090991296540) (lf 10403111059) (lf 10403111059)) (node (lf 368669) (lf 981901273039798330) (lf 368669) (lf 368669)) (node (lf 105785658228184424395685918) (lf 7231817308207136849932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408231)) (node (node (lf 18143888236565) (lf 119852807700520) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 8486466160781729382484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15168258218) (lf 882786898207604756) (lf 15168258218) (lf 15168258218)) (lf 100059182333963))) (node (node (node (lf 1597603) (lf 1026915279751708696) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 112155286782004) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 5534653800828964536328) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681))) (node (node (lf 112711552966797) (lf 126450683084824) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 981884780365168694) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 828755799051681800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 7896161312436369653788) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551833775) (lf 1117019159478976570) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315872) (lf 7305793435686459179020) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424633)) (node (node (lf 990879889489035404) (lf 954875276826345512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035945575865442438) (lf 8486529212276024311894) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2007251) (lf 828752501456273430) (lf 2007251) (lf 2007251)) (lf 112155286732811))) (node (node (node (lf 10000375941) (lf 954863182198259736) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1035933474257109044) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406036) (lf 828743704423596040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 8191327236412815376420) (lf 3227925) (lf 3227925))) (node (node (lf 1433739) (lf 1116978477548240924) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 8486466144289054965814) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 118209782210711) (lf 94561490010152) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 1116998268757999680) (lf 5033730115) (lf 5033730115)) (node (lf 55531981545509) (lf 6051252713483388846100) (lf 55531981545509) (lf 55531981545509)) (lf 85771235328024)) (node (node (lf 10671579287) (lf 1144039658134208552) (lf 10671579287) (lf 10671579287)) (node (lf 14698520779) (lf 1144050653250650208) (lf 14698520779) (lf 14698520779)) (node (lf 8523800679) (lf 891813891356016662) (lf 8523800679) (lf 8523800679)) (lf 112155286781963))) (node (node (node (lf 22541666164741) (lf 105559559241752) (lf 22541666164741) (lf 22541666164741)) (node (lf 24741897609229) (lf 1026932871938015284) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 981870486713958428) (lf 9731940489) (lf 9731940489)) (node (lf 12886417590) (lf 1144019866924613690) (lf 12886417590) (lf 12886417590)) (node (lf 14832853197) (lf 666609713886167052) (lf 14832853197) (lf 14832853197)) (lf 3391835)) (node (node (lf 10330573015638421454868) (lf 6442876968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 46734412161093) (lf 126450683084872) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 7969741118750436147220) (lf 15504007335) (lf 15504007335)) (lf 139647037456408)) (node (node (lf 87046201075363972919787536) (lf 918828887084318764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931085) (lf 134702523662358) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929)) (lf 1035945571099918422)))) (node (node (node (node (lf 1138821) (lf 1144000075715018776) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 100059450884148) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 1103500668712976446) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 891800691847594016) (lf 3162371) (lf 3162371))) (node (node (lf 614411) (lf 1035944469373550616) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 1144034160575987764) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 7010501413119470108680) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391797) (lf 891820490707484740) (lf 3391797) (lf 3391797))) (node (node (lf 14161240211) (lf 1026906483658801180) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211759) (lf 117654187327546) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612367) (lf 6125039685380314759180) (lf 140202699612367) (lf 140202699612367)) (lf 3260783)) (node (node (lf 2214830093) (lf 136347495383080) (lf 2214830093) (lf 2214830093)) (node (lf 47834058006599) (lf 1117009263874277460) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740299874350) (lf 8191327227616722354196) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 116557292929064))) (node (node (node (lf 1409359877) (lf 4832264216) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 6442926132) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933972254741) (lf 6124949611188743929864) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7969759141945038684196) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 1144039658134208536) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 891787497708060680) (lf 53332287234073) (lf 53332287234073)) (node (lf 3342661) (lf 7969885260326791331908) (lf 3342661) (lf 3342661))) (node (node (lf 954848892909928580) (lf 9150539909450900865052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9371810785588483047582) (lf 105559559307328) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1859683) (lf 675621311187435540) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 4228128799) (lf 981901273039798312) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 9372062999808240975958) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795)) (lf 117653515960331))) (node (node (node (lf 13221666949) (lf 1144014369366392856) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508196) (lf 116553870278708) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1761367) (lf 7453151213295266594824) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 972868784883105830) (lf 3277079) (lf 3277079))) (node (node (lf 1695879) (lf 774704901707366428) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 9371972910223507357750) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 7969885227341442498568) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 963870386419851398) (lf 918828887084204072) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277955) (lf 1117004865827602504) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 7305631310497920057364) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 100064618266648)) (node (node (lf 14966579351) (lf 94562832252972) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 1103472077786349576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647)) (lf 125351036928011))) (node (node (node (lf 40133852274697) (lf 112155286896664) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611226276) (lf 981901273039798324) (lf 11611226276) (lf 11611226276)) (node (lf 135804250415255) (lf 5903651732698609958920) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211559) (lf 107764488110128) (lf 3211559) (lf 3211559))) (node (node (lf 1187977) (lf 1116978477548339228) (lf 1187977) (lf 1187977)) (node (lf 16644571321) (lf 119852807815226) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (lf 3277151)) (node (node (lf 50031738724379) (lf 139646432870440) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 1144040757645852744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 891794094777827348) (lf 127008828350631) (lf 127008828350631)) (lf 85765799510027)) (node (node (lf 105563922088092) (lf 1026915279751823404) (lf 105563922088092) (lf 105563922088092)) (node (lf 1695823) (lf 1103500666699710496) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 101165404913690) (lf 25233924184) (lf 25233924184)) (lf 136348502524000))))) (node (node (node (node (node (lf 286725) (lf 774704900767711256) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 954857684640268332) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 134701314867238) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 6125057710773940551712) (lf 2007261) (lf 2007261))) (node (node (lf 79791760605864921497911300) (lf 125351037042712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1144030862041055284) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 6051252706886319079432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408169) (lf 972881979022753840) (lf 3408169) (lf 3408169))) (node (node (lf 1812127763) (lf 7896026204447548293148) (lf 1812127763) (lf 1812127763)) (node (lf 483373) (lf 139646433034298) (lf 483373) (lf 483373)) (node (lf 69825498701911) (lf 6051207673089068548108) (lf 69825498701911) (lf 69825498701911)) (lf 3490145)) (node (node (lf 120407060603027) (lf 1035927976698888232) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 8486466156383682871372) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 909828289731313684) (lf 2040039) (lf 2040039)) (lf 1026906486007955484))) (node (node (node (lf 1335431) (lf 4832165912) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 981884780365135924) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698586323) (lf 1103500669249847366) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935))) (node (node (lf 1155085) (lf 1026938369496236056) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1035953265466703924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348761) (lf 828753600028393480) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408183) (lf 909835988728627270) (lf 3408183) (lf 3408183))) (node (node (lf 46732801155093) (lf 8486367050803601473564) (lf 46732801155093) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 1117012562409111610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 828753600296828940) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359091)) (node (node (lf 121506840682645) (lf 1026926274868150312) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 8412697199984778100822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974899) (lf 7231844335302459260950) (lf 974899) (lf 974899)) (lf 126452897726504))) (node (node (node (lf 4630618117) (lf 6442876952) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 105557948629044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311307530437) (lf 7969624018563054534664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 882806693040783396) (lf 3162383) (lf 3162383))) (node (node (lf 81605370723245044590002182) (lf 819740897712603164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221012) (lf 909828288926007304) (lf 136354006221012) (lf 136354006221012)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 9150548916650155622428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624272032) (lf 918839883542921280) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789603) (lf 7969669061156398088212) (lf 15369789603) (lf 15369789603)) (lf 3408255)) (node (node (lf 4228112407) (lf 1144030862041055272) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061188648968) (lf 9150621008329054142554) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007269) (lf 765694403246637078) (lf 2007269) (lf 2007269)) (lf 136347495333899))) (node (node (node (lf 319495) (lf 117653516009496) (lf 319495) (lf 319495)) (node (lf 10994520702001000833034) (lf 126450682888244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 52232641372183) (lf 5903633718300100444168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 8486276978811053899804) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 954868679756480570) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 972852293685411848) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 18143619768329) (lf 3892740136) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 981902372551442504) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 828752501322055700) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 116557292929048)) (node (node (lf 53328528777241) (lf 94564442865708) (lf 53328528777241) (lf 53328528777241)) (node (lf 182524098150412) (lf 1103500665089097736) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130743) (lf 7969885235038023893014) (lf 16712130743) (lf 16712130743)) (lf 116557292929096)))) (node (node (node (node (lf 286731) (lf 864776894657298456) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1144008871808401452) (lf 11208532131) (lf 11208532131)) (node (lf 1827023) (lf 134703328297008) (lf 1827023) (lf 1827023)) (node (lf 1720444884563640414) (lf 747685502295261216) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 79174032212100) (lf 954875276826345496) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1035945568885194804) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 7305631303900850290696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309867) (lf 999907975236206640) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 9371765730346996776988) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 1035940071326974010) (lf 532509) (lf 532509)) (node (lf 69825364418639) (lf 7231799293808627335180) (lf 69825364418639) (lf 69825364418639)) (lf 3457381)) (node (node (lf 981870491076804746) (lf 112155286781992) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 954875284410613892) (lf 9371972922318135263308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1851594) (lf 7305793440084505690132) (lf 1851594) (lf 1851594)) (lf 3489988619))) (node (node (node (lf 1597579) (lf 94561490010136) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 1144014369366392884) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 1103503968992739416) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 7453376406470775062560) (lf 3178761) (lf 3178761))) (node (node (lf 95118293082253) (lf 119853210615832) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 1144040757645852724) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 7969741112153366380552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211583) (lf 999917876880851032) (lf 3211583) (lf 3211583))) (node (node (lf 83418980732527781374738436) (lf 85768350007324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200686117047) (lf 139646433230906) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371950412022486253726) (lf 972854491231944716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3252619)) (node (node (lf 990879889489084564) (lf 125351037042728) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 1035945568885276758) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1666396739890462770) (lf 6125057705276382412822) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105557411659787))) (node (node (node (lf 10000343173) (lf 139646432870424) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 981890277923356724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307415701) (lf 6051198663690790535176) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 8191237164420267802660) (lf 3293455) (lf 3293455))) (node (node (lf 1433745) (lf 918820090991149084) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 9371900852629469298742) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644776150) (lf 7969849198544423469064) (lf 16644776150) (lf 16644776150)) (lf 3162443)) (node (node (lf 84023517546408279781031942) (lf 1035913683048071196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953518240) (lf 9371927879724791709760) (lf 12953518240) (lf 12953518240)) (node (lf 1859779) (lf 7231817312605183361044) (lf 1859779) (lf 1859779)) (lf 112159246352395)) (node (node (lf 10805829783) (lf 1117012562409111592) (lf 10805829783) (lf 10805829783)) (node (lf 12175256455500821782538) (lf 1117018059967332448) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121147495) (lf 972859988790083606) (lf 8121147495) (lf 8121147495)) (lf 100064618610742))) (node (node (node (lf 1368199) (lf 126450682773528) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 963882476215304244) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 828744803935240200) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178785) (lf 7305793449980110340134) (lf 3178785) (lf 3178785))) (node (node (lf 2214731785) (lf 85766739230748) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 1026926274868150330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3539287)) (node (node (lf 48930482233365) (lf 116553870114856) (lf 48930482233365) (lf 48930482233365)) (node (lf 8338874188302428700867) (lf 119853210615880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 828753600833699860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 125353386082328)) (node (node (lf 87045020344130017658339344) (lf 1144008871808237612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121509793849541) (lf 1103503963892465676) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781975) (lf 828750302701420570) (lf 16577781975) (lf 16577781975)) (lf 1117009264881107028)))) (node (node (node (node (lf 548899) (lf 1026906483658555416) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1026915279752134700) (lf 11476983971) (lf 11476983971)) (node (lf 1695949) (lf 134703329247300) (lf 1695949) (lf 1695949)) (node (lf 17114775742) (lf 7969741125347505913888) (lf 17114775742) (lf 17114775742))) (node (node (lf 106507) (lf 981901273039798296) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1026940568519524404) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 6272631650169745866760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244337) (lf 972881985465417790) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 954848888547131420) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 116554675683386) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 7305604284502109274124) (lf 122610245099727) (lf 122610245099727)) (lf 3457383)) (node (node (lf 18143888236557) (lf 6442926120) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839556) (lf 9150548947436481200212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15168258218) (lf 7453376399873705295892) (lf 15168258218) (lf 15168258218)) (lf 9060171816))) (node (node (node (lf 7158066364012550996100) (lf 100059182432280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 116553870164020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043744303020015894674) (lf 5682227753418909384712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 6346382602072256233604) (lf 136347495694360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100067571941522) (lf 100062001053750) (lf 100067571941522) (lf 100067571941522)) (node (lf 48933972287513) (lf 7305676339897124077576) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 7969885257028256448574) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 8043735265026314502172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551833759) (lf 1144040757645852730) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 8191327223218675843084) (lf 193520556818464) (lf 193520556818464)) (lf 3449251)) (node (node (lf 1302559) (lf 1026932871938015272) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 9371972927815693402198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023651) (lf 7969732112650693017622) (lf 2023651) (lf 2023651)) (lf 116553870114827))) (node (node (node (lf 11074117765) (lf 963870381587218456) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1116998268757737524) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 7010429355525432049672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162391) (lf 828755801064947750) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 1144000075715117084) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 9150548930943806783542) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 8191237149027105013768) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342667)) (node (node (lf 819742003734659206) (lf 94561892663336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 6125039689778361270292) (lf 195719848542276) (lf 195719848542276)) (lf 9060024344)) (node (node (lf 12819095707) (lf 819749693805723692) (lf 12819095707) (lf 12819095707)) (node (lf 13893198019) (lf 9371981942711529554020) (lf 13893198019) (lf 13893198019)) (node (lf 8523800663) (lf 972878684648833046) (lf 8523800663) (lf 8523800663)) (lf 116553870163979))) (node (node (node (lf 40133852209157) (lf 1026926274868150296) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 1035940071326974004) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 7453160220494521352200) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195173) (lf 101166478655530) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 85768349843484) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 112155286896698) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 828743704692031500) (lf 14832853149) (lf 14832853149)) (lf 3440987)) (node (node (lf 10330573011789929414664) (lf 125351036878888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55530505183301) (lf 136347495694408) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 8191102047635353419796) (lf 16577781959) (lf 16577781959)) (lf 85770966990876)) (node (node (lf 106113677910173) (lf 954857684640153644) (lf 106113677910173) (lf 106113677910173)) (node (lf 14832738445) (lf 1103489670912180246) (lf 14832738445) (lf 14832738445)) (node (lf 206716307161176) (lf 6125057707475405668378) (lf 206716307161176) (lf 206716307161176)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204357) (lf 94560953106456) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 100060390408244) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 1103490773510832196) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 855785095008075808) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 1117009263874179096) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 125351037239348) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 7231862342004387381256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473717) (lf 909834889216999492) (lf 3473717) (lf 3473717))) (node (node (lf 7748434236364146507923) (lf 1116978477548388380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1026938369496236090) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 7231844329804901122060) (lf 140202699612319) (lf 140202699612319)) (lf 3285391)) (node (node (lf 88521223397525) (lf 139646432919592) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 1144030862041153620) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503584176538181550126) (lf 7231817313704694988822) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 117656804573224))) (node (node (node (lf 2483101701) (lf 112155286732824) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 125351036928052) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531272257522516036) (lf 6272523563778688778248) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 101166076002340) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 1117019159478976536) (lf 385041) (lf 385041)) (node (lf 34638307680295) (lf 954863182198407222) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 972852292208689160) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162439) (lf 891820485741428804) (lf 3162439) (lf 3162439))) (node (node (lf 116558702747780) (lf 9371900838335818137628) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019320927797406) (lf 1026926274868215872) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 6375612447) (lf 116554675683368) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 1026940568519573594) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 7231871356900223533078) (lf 1859763) (lf 1859763)) (lf 119852807651339))) (node (node (node (lf 13221798021) (lf 105557411708952) (lf 13221798021) (lf 13221798021)) (node (lf 1333088032240467976) (lf 117653516124212) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 52232775721031) (lf 7969660047360073564168) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 1433759) (lf 774704902646890524) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 8191246156226359771144) (lf 122610379350219) (lf 122610379350219)) (lf 3375445)) (node (node (lf 7896026205551422750854) (lf 954857684640038952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 963886874261880904) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 7969714097152671875092) (lf 195719848296484) (lf 195719848296484)) (lf 3892510731)) (node (node (lf 14966841503) (lf 918828887084269612) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 1103473177297993736) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 8191210135125922136086) (lf 7986667575) (lf 7986667575)) (lf 126450682773515))) (node (node (node (lf 40134926016521) (lf 116553870278680) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611226252) (lf 116554675683380) (lf 11611226252) (lf 11611226252)) (node (lf 122609976631495) (lf 6051225685288554807304) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227943) (lf 108863999754288) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 1144000075715215388) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 6443040826) (lf 34638576050203) (lf 34638576050203)) (node (lf 995415378645057692) (lf 7453151215494289850380) (lf 995415378645057692) (lf 995415378645057692)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 100059450884136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 7896161338824648720460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 972858889278455828) (lf 135805189808295) (lf 135805189808295)) (lf 85771235688476)) (node (node (lf 864779649745649808) (lf 1035922479140782124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 16712130777) (lf 855785094605422618) (lf 16712130777) (lf 16712130777)) (lf 136347495694347))))) (node (node (node (node (node (lf 548869) (lf 85765396856856) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 981879282807144492) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 1999068) (lf 738678303040503840) (lf 1999068) (lf 1999068))) (node (node (lf 79791760605869320014209030) (lf 126450682888216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 981902372551442484) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068439) (lf 6125039683181291503624) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457321) (lf 891820483057057840) (lf 3457321) (lf 3457321))) (node (node (lf 5570224147) (lf 819740900531290140) (lf 5570224147) (lf 5570224147)) (node (lf 483357) (lf 954875276826345530) (lf 483357) (lf 483357)) (node (lf 52232909938767) (lf 6272568601973985820684) (lf 52232909938767) (lf 52232909938767)) (lf 3514795)) (node (node (lf 711654513434574986) (lf 1144014369366392872) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 1026932871938179148) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 972878684514615316) (lf 2040037) (lf 2040037)) (lf 1026906483658555403))) (node (node (node (lf 1597575) (lf 116553870016536) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 100062001020980) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 1103503967784779846) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795))) (node (node (lf 80999653353768227677749252) (lf 1035945568885194776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 1117018059967332404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 7010510420318724866056) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473719) (lf 972886383511928902) (lf 3473719) (lf 3473719))) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251522628260181950494) (lf 125351037239354) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530088606) (lf 7305658327697637818380) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3391859)) (node (node (lf 121506840682637) (lf 1144019866924613672) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768226848774) (lf 8486484176279750525014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 7305631311597431685142) (lf 811091) (lf 811091)) (lf 136348502523944))) (node (node (node (lf 4630683653) (lf 125351036878872) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 918839882200645684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117112149942421) (lf 5534689829625983565832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 891813892295540772) (lf 3211535) (lf 3211535))) (node (node (lf 1187979) (lf 85765799608348) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 7896161326730020814902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564376788) (lf 972878683709308936) (lf 14564376788) (lf 14564376788)) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 8486484144393913319452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953567416) (lf 954868680561950784) (lf 12953567416) (lf 12953567416)) (node (lf 1892579) (lf 6051225691885624573972) (lf 1892579) (lf 1892579)) (lf 3441023)) (node (node (lf 6375596055) (lf 981902372551442472) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 9371981937213971415130) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 101165136478230) (lf 2007253) (lf 2007253)) (lf 139646432870411))) (node (node (node (lf 581639) (lf 119852807700504) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 136347495497780) (lf 11745468587) (lf 11745468587)) (node (lf 65426780905495) (lf 6051207670890045292552) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 819740897712701468) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 963875879145439290) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 48930482233367) (lf 105557411659816) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235342531) (lf 117654187327560) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7969732111551181389844) (lf 1892455) (lf 1892455)) (lf 116557561364504)) (node (node (lf 53328528777233) (lf 1026915279751774252) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758980293) (lf 1103463281961631756) (lf 13758980293) (lf 13758980293)) (node (lf 17114783975) (lf 8191327228716233981974) (lf 17114783975) (lf 17114783975)) (lf 117656804573256)))) (node (node (node (node (lf 548875) (lf 85766739034136) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 134703462531120) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 828753601639006240) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9195012228) (lf 1026932871938015256) (lf 9195012228) (lf 9195012228)) (node (lf 4228243499) (lf 1117010363385823284) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 7969714090555602108424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326251) (lf 999917870841004080) (lf 3326251) (lf 3326251))) (node (node (lf 12013707411) (lf 864776894657544220) (lf 12013707411) (lf 12013707411)) (node (lf 434221) (lf 1144026463994478650) (lf 434221) (lf 434221)) (node (lf 105784551419033653416149022) (lf 6051225687487578062860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506533)) (node (node (lf 981871590588432522) (lf 116553870164008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 963886874932985940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1851562) (lf 7453367392674450538516) (lf 1851562) (lf 1851562)) (lf 9328558120))) (node (node (node (lf 1335443) (lf 94561892663320) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 105557411708980) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 134704670818392) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 7969885240535582031904) (lf 3211529) (lf 3211529))) (node (node (lf 112711552868493) (lf 1144034160575987736) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 100060390441014) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8191102041038283653128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277119) (lf 118759604731992) (lf 3277119) (lf 3277119))) (node (node (lf 117108525670547) (lf 1116978477548503068) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200686117039) (lf 1117018059967332410) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 882806691430170636) (lf 53332690018337) (lf 53332690018337)) (lf 3375481)) (node (node (lf 990879889489084556) (lf 126450682888232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 1117010363385905238) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669)) (lf 9060286516))) (node (node (node (lf 11074084997) (lf 100059450884120) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 105559559241780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 6124985639985762959368) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 7969885242734605287460) (lf 3326223) (lf 3326223))) (node (node (lf 1695889) (lf 954848888546983964) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 963870382258569270) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776148) (lf 8191210127429340741640) (lf 16644776148) (lf 16644776148)) (lf 3195211)) (node (node (lf 100615985488019) (lf 1116978477548699676) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 1026926274868412480) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 7305604288900155785236) (lf 1859747) (lf 1859747)) (lf 85763786211335)) (node (node (lf 12819112095) (lf 125351037239336) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 1144039658134208608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 999881586956959766) (lf 8121147479) (lf 8121147479)) (lf 105557411708939))) (node (node (node (lf 1630343) (lf 136347495383064) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 981896874993221684) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 7010438362724686807048) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 7969876236634862157862) (lf 3211553) (lf 3211553))) (node (node (lf 3288473609) (lf 918820090991247388) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1035933474257109050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178841)) (node (node (lf 48929945329673) (lf 117653515960360) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 1144034160575987784) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 7231871355800711905300) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 126452897726488)) (node (node (lf 87046200935750735069642768) (lf 864785690750566444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 1103489670777962516) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 7231844337501482516506) (lf 16577781943) (lf 16577781943)) (lf 117656804655190)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913683047514136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1116987273641721900) (lf 12013854883) (lf 12013854883)) (node (lf 1679505) (lf 134703463465030) (lf 1679505) (lf 1679505)) (node (lf 140204243140798) (lf 7305676353091263610912) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 221195) (lf 116554675683352) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1035947767908483124) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 738665108900970504) (lf 1777753) (lf 1777753)) (node (lf 3260721) (lf 999903583229689918) (lf 3260721) (lf 3260721))) (node (node (lf 14161207443) (lf 981870486714007580) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 1144030862041055290) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612375) (lf 7969687071156861091852) (lf 140202699612375) (lf 140202699612375)) (lf 3539303)) (node (node (lf 15944730714125) (lf 125351036928040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1026937269984690260) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 7969885233938512265236) (lf 69826438291535) (lf 69826438291535)) (lf 105562176487464))) (node (node (node (lf 1089541) (lf 3892740120) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 117653516009524) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 5903588682303826657288) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 7526974222789667537028) (lf 139646433230872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557072917) (lf 1035927976698921014) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 101164196954120) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195205) (lf 8191246185913173721150) (lf 3195205) (lf 3195205))) (node (node (lf 116558702747794) (lf 8412670146501176623132) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144030826654) (lf 918839882200711232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 5903633724897170210836) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473785)) (node (node (lf 2214846491) (lf 1035940071326973992) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964805) (lf 9150621006130030886998) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 8191093041535610290198) (lf 2023635) (lf 2023635)) (lf 116557561364532))) (node (node (node (lf 13221601413) (lf 1026920777309929496) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1144019866924613684) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 7231790284410349322248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 101166210220070) (lf 3211543) (lf 3211543))) (node (node (lf 1302663) (lf 774704901304713244) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 882780301137838088) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391821)) (node (node (lf 963857191810515078) (lf 864785690750451752) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5570617411) (lf 9371981922920320254016) (lf 5570617411) (lf 5570617411)) (node (lf 195719848542244) (lf 828750302298767380) (lf 195719848542244) (lf 195719848542244)) (lf 9060122648)) (node (node (lf 14966579355) (lf 94561892728876) (lf 14966579355) (lf 14966579355)) (node (lf 14698537163) (lf 1103463281693196296) (lf 14698537163) (lf 14698537163)) (node (lf 8523800631) (lf 999900282413105174) (lf 8523800631) (lf 8523800631)) (lf 117653516009483))) (node (node (node (lf 40134925950981) (lf 1035933474257109016) (lf 40134925950981) (lf 40134925950981)) (node (lf 95119232770189) (lf 1144026463994478644) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 7969669054559328321544) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227941) (lf 972870983906361386) (lf 3227941) (lf 3227941))) (node (node (lf 1187981) (lf 1026906483658752028) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 116553870278714) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045)) (lf 3162463)) (node (node (lf 1269787) (lf 126450682724392) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 139646433230920) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 765693303735009300) (lf 16577781927) (lf 16577781927)) (lf 85765396856843)) (node (node (lf 106113677893777) (lf 981879282807029804) (lf 106113677893777) (lf 106113677893777)) (node (lf 121509793800333) (lf 1103490770423824406) (lf 121509793800333) (lf 121509793800333)) (node (lf 25233924214) (lf 738675004505620506) (lf 25233924214) (lf 25233924214)) (lf 125353386082400)))) (node (node (node (node (lf 1335429) (lf 3489988632) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 918834384642424884) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 1103500669115629636) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 882806692772347936) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 1144030862041055256) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 126450683084852) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603545) (lf 7305649318299359805448) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506485) (lf 972885284000301124) (lf 3506485) (lf 3506485))) (node (node (lf 1220629) (lf 1144000075715264540) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 1035945568885194810) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699579599) (lf 7305631306099873546252) (lf 140202699579599) (lf 140202699579599)) (lf 3309935)) (node (node (lf 121506840682651) (lf 963875879145439272) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687899719) (lf 8486529211176512684116) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 7305604289999667413014) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 119855827861544))) (node (node (node (lf 4630585349) (lf 116553870114840) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 126450682773556) (lf 30239724199971) (lf 30239724199971)) (node (lf 1531272257522515988) (lf 630578717843881992) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 891802890870849572) (lf 3260685) (lf 3260685))) (node (node (lf 647185) (lf 1144040757645852696) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 1035927976699035702) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 855785093397463048) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 972885279034245188) (lf 3211591) (lf 3211591))) (node (node (lf 1237015) (lf 8043744272225569259548) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1035933474257174592) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7010438369321756573716) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 2080595991) (lf 1026937269984591912) (lf 2080595991) (lf 2080595991)) (node (lf 1477229061188665412) (lf 1035947767908532314) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691)) (lf 9060483124))) (node (node (node (lf 1105927) (lf 4832313368) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 119852807815220) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 8191020976244990836744) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 1695903) (lf 7527046286976412385308) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 9371981917422762115126) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 891787500392595464) (lf 121510733439179) (lf 121510733439179)) (lf 3391829)) (node (node (lf 18143619768341) (lf 94564442800168) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 116554675683400) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 6125057704176870785044) (lf 15369789637) (lf 15369789637)) (lf 9328607256)) (node (node (lf 1318945) (lf 954857684640104492) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 134699301601288) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 7305793441184017317910) (lf 17114800375) (lf 17114800375)) (lf 136347495383051))) (node (node (node (lf 40134926082057) (lf 117653516124184) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119165653132) (lf 1026937269984591924) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976631447) (lf 6125012661583527231496) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260711) (lf 118759604551728) (lf 3260711) (lf 3260711))) (node (node (lf 1204243) (lf 819740897981153308) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 125351037042746) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 85232590831888008332066826) (lf 864791188308672552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115941660810297348) (lf 954875277631717452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108012517094375590) (lf 855785094202769428) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 954848891969896476)) (node (node (lf 105563922088080) (lf 1116987273641410604) (lf 105563922088080) (lf 105563922088080)) (node (lf 6375989323) (lf 134701180649508) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 882806692369694746) (lf 16712130745) (lf 16712130745)) (lf 139647037456480))))))
set_option maxRecDepth 524288 in
private def p26260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb603783ac9def0d8c77b405180a21bda763c06d1d8d3e8e7d18080a01307347b2c06b1ec9401e2a680349f2b03bc7ca500580d607340aa4fd3851203c41a082a28a0f14242838fd3064d0ed603783b4a00714a4295842b09dd1ac637e86b08dab1acc36a46638e76198a800c09501d609d402180a69fff04040af81449ffb00c41c948db832e236a7fdc20d046d192e00f808a818b192c062408d809601a40464ff9809e1bda048c0cb01ae02427fbc40d01c50226012801f01113fd633c80aa9fb701a4048465980961bda049c0510125192603080c500c2192439686591fb605127f9c6bd0c593f860368fe08e4f1c9c3894647818a1b3c3234ff186aa0f3a7becf7d01893d661468f589eff1afc367c73d0d9d191603080c50c8a1cec3168085000a08e2360c0c51efe051a003c0c50c8a192439d872d0c5a1b04041800707413fb60e080971fd908a6114830905453fbe15f86809fdb041415f8f9c9fd70aec19e4fe9807202aa7f1cfe301893f9e20b80e29fcb03dc1404fe38c9218c40424fe18af20eca327c64f01893f7e0308165028d3f7618b81ec9fb70aec1244fb782ca3eda7ecc64501892d36305834109a62d3211cc23904853f4e7e980c48e4f1cfc39385ac9faf0c644be4fd58c621a527c5c16501da095c14386809ec70d04154468180c23e2c37e8681048200440028f629f17018431a865d1f153df67be82449fa7192c357c71d0d5d3f467c086668d1b1bf434646b98e5a1ae27e7c20f04f93f360858f5a8d8f1acc3634fcb8606244233cc67901893f2602a82771f8f083c1184fc58c8e03127b4c2fd018a3da40be4fa39f4607b27b9c20d1ee53f0e2f982f89f83042c03581d902a93efe318863c84c30bf41304b0594d20c0c5824fbd8842140426b4fbb8a022f3a7dcc41f08791aae39f86aa9f6f018407681b903da05147c086709f6b140c35446878e461a1a79ec41f096e3cf27d9c5cb0bed1bce39f86f29f6314cc7d7cf110bf11cce39a87328c9b193406246df8e7e1b7a2eac5d50a0a184279cc1d506791d063a187411e713eb618188da9eb701ac0ec8f5a8d131cec3444fab860627b27d4c04f01153e9e03480fb01213e960ee80e28cfb1cb433e4fa38ce218c639686309f43064c0f64f9580ca095c7ca408f80d201340474f9f82ca07b27cec063018a3dfc0a64f9b81fa07fa7ccc0df06793e5e02686f69f2b00ec040463b8e7a18ea7aacf5505493d7e2d68f5f0e111a2e39e868a9efb3df433e4f8f80ca3e3a7bcc1b7032a031405486798c8a1cec31c462581d609d415246238d8e0314312864e8c3b19e4340861d0c4618b43628f789f2719240624f799ef202127c8c72d0d813e3e10582429f1b0d5423283a89f17020400181449f13013c7734f878c761cf43494f85814610240714f839efe03127bdcf7b01893e0639686589eff19647bec72d0c913dee3258efb02891a6631186989ef3001c1d146558e7619527bbc063007a03b40b28f7581023d4e0628f530c593dce14e806d05a20922334c71d0cd13dc61128baa9edf06fc0a24f6d853a0bb27b5c73b0cf1199639e86648d7b1cec35e4f698cca1cf43234f678cda07ba0c5c09f03153d9608581548cb7196c38e867e9ec705140408f618caa1cec31646518e7a19427afc7430e493d7631186809eb70b4c0aa42398d020314311864c846708cc00f8238831f027c0c74f59841609020c7c113031d3d5e1518f55818a1a447a9c73b0c893d460658f4f819a0cf27a6c06d053a08341244f4b80da0a74106824a9e93008401982309e8f0144045408d81e602327a2c09f031d3d0e24784910826149a307c5cb0c1d3d0606f83388d5312e478a46298c521aa279fc5c70986180a10cc2170432170279ec43f0c4f1b942fc86270e7118ae793862b0e813cee0f285329e73172c3084f378e621a6e39f869a8c5718ac39785f89e6b17641cf84689e67077419c8f3181c214aa797c5e50b860bc43014f2d8b9617e2795c21100693ca6370843e9e4f175c30846a38e861a8a792c5311e471b7c39f87009e43107c21f4f1f89e6181a78ec2ab047a0b12370c7350dc11bc62ef86148dbb1b743a186f08e53135c2d686f50e6a1ca278dc6dd0dd31d0c374446b8bba12940a1846a9e3316c476a4f17853609aa78ac5f51e2714c4788c7330e6a1c0a787c49b1e1b107421e4f0b803a00c41c6411d890a11f408e4f0983f607e40e783469e0f043c0994ee586c63b92782c10b02653c0e099802f046d3c0606780df03f13bfe03783af0bda0eb277ec6c31df71c7432d4ef9875e15d62b885750b81084610882130b8112362f6848d00de103c1d74ef780de103c1d64ef58bbe178c2914ef38c02133a778c5b50b76123a777c40d1ddb074429245358a0614d2775c1cd03f11bde07c8ee684031cec37b41fb8402032c0fd4ee98b86177c3014ee780d20232772c0a3081e0f6a249c4930b6e1232771c1d103f13b6e051835d1db53b86205852780de0d6c1d745238a4e037c2914edf881a14a276ec06908160eba045c06901f6022a76dc3e708120f6a76cc40b07593b5e2d98ed589f6181a769c21504d53b462fb85570e621c2e39f870a8c1f17dc307872f1d9f1d0c3a04ecd82360622765c4b90bf53b26213842900693b1e10a829904a13b16280842109a93b0e250839f077d) (q (ReplayFast.packedGroup 6 0x81430d50f388020d542b483a8a1e315a41d350ef820a1b02876c09b07fe1c1a875c0eb01e230da874c1690295439e0ea8186a1cb083c13547418e821cba26bc41f09ad0b2603582c8a067017481950e3839e07fa837d06f0741438667f816919cd437e0b0816f1b9943761798602859301bc24942c38586169416450db89a60f2286cc0590271435e7df80a6a037011c80d50d581420a6c07150d3853a0922868c101020a33a2360c0630d81433e02e8563046d433602e8034a19715242f785c0a1930a14103826f04c5431e0e9811302b943162398f8388260eca1cac40f07291cce0dc8f8302951c0e0ea829b066d1c0629887010e061b7c399843f0b4617d2315c3210c551836767860c9403290c1878a00a17f24541868ae48a6742fc24c850521820c5436f83490e02077c29950c38a7a155a860c41d093210fa85fc41d0932175421f86e10e8d42f621584ea827b04340c34137827a007409b50bb884a11421cac363075d0e2e1c58021072942e607b80b887df015c1f7835d071942de2818532a16b13c42128452a1671b7c38585550b4e10f21f1c37907c542c62e28606a15f109422b50ad8a8242ae1e9858ca15317c424a50a78be20baa852c42308a9428e2118452a1430e142b2509f8a82163284ec4f307a613a284dc6df0a0a4266380853089b3140c26c4f29812e026c26d841f1e521bd284bc7310bf142560988456a12715142a18034a12312bc21f811f0366077c29c47dd884a13a23e1c7c306061f72847c7330bf1136e20f84da9e730a6c79c46c580ca1b147c88f5d1f260034121508d81361004383508b803a08c2844c4f309dd421e1ad83ac8e4f1c9c2b6503583da40d4053508580ae02da193c2fd064d420e02c82368d7f18ec35f508187463fcc042507f83a203f47fb507d80c611943958efd029941ee020806301d241e439086550c7141e60cc80a6a0ef171411b50758a8e1632192c289068219343588324a0e703ac1ef80451e0541c601f83b9074641be7f980829d0f3a2474583bd1d0d3a261dc83bb1d11012e02580b6a0db145421584e8a0d7074c089818689cb139476650698bd21852833c1d302a941960e282bf0289418e1ad902b890a40aa803c54f200d418623c9038a0bf13dc82ec5c70c0d416e27c8606a0b30d9c1b285c09ed302641478f68a0af0fd40d380b6a0ab102c1d750538cfa0902828c4130769413e1ad84791db141360ed8154a0970a447c9504981c21062823c1dd066d411617e81c102f9410e2a38592a0830d441d0503f88b6055a81ec10b02b940ee2b383aea073055c01883aca06f07bc05490358c7619ba819c35f07210b9617282dd0b8140c62098485076540be2a08592a05b194c31e502b88260eb27f6c6310ca63e047f68082a05313dc2295027871e00cc11b502588161062811c0f703520fd405b502180660e3a80fc5c30c0d4076232814c9ecf1c1c7b3501b887604b27e8c1471fa205fa80cc47502b5405e27b8606a02b0d0c17950138bd2184a808c5630721403e1fa8606a01b04140db863d0c7e3e04339814503da0aec7ffc33f066d3fd607b83f301713fc61ad83909fdb04b424d81469fd303f40fc4fdf9ec202027ecc1a70c0d0d7e1b0835f0b813e360408f611edd01360268ee69f1703f420c4f7d883e0dcc21e4f7988f20eca7bbc1651edd3d8e181812a9e1317c417442e785ce16e4177464980da1922781c0951fe908e603282389df301947be474381d23de239fc06f1df11876033861c8e7b06e47bb448d891a123a130c09904c11cee1448f628e6b026c7f8472d85263fb2395c3ff1f191c9627d8f088e470164781472183723ffa38fc1b91fbd1c760dc8f8a8e3302547f4408580c20212040c0610101020e0308082810f0184043417d812e05f2120c065048102ae04a80aa84c70264131417f812e05fa1d2c06707490e8e03383a2814f025405343cb81360f2a1d0c06707410ea603383a8874f019c1d34181812e0602123c065048d090e0328242848b0194122414d80c605320a3c063028d052603181488297018c0a5414580c605121e4c09b07910f3604d83cc8153025405443cf81360f3a132c09904c91bae39a86ea8daf1cfc36b40178e5a005a33bc72d0ced194e39686528e0f1cec7ec461b8e76186a366c73b0e311ad639d86cc8d431ad435046618d6a1982382c7070e091b9638386e48db71c1c36d46cb8e0e1b2a38ac7230e291b6639186d88d931c8c364470d8e461c32310c7430c411ace35987208d771acc35d46fd8dfa1c7a37dc71d0df519ce38e86728c3f1cf430f46b78e7a1ada33ac73d0ce916b639585ac8c431c942d640178c42005a30fc61f002d186e30d80169f4703b40308fa2a0170bf40e0828f06493d660328f589edf04140318f6e9fc3102c7f04f3f8bc63cfa78bc0a11e2d3c1e02c8f069db301bc76c43db81460f6a05cc09d01710926036824884a301b4128424d80da0932125c06d0495093e036824e84d702841354ed381423b4a229c5c708a50ebe03783ae82ab01ac0aa415b80d6056a0aec06b02b902de04e80b6816b027405a415980d605620abc06b02ad15962e2856488b3171c22c44558b8e1152228c5c708a1115e2e384568c07170c3014ecd813e3b320c4c09f0311061e04f8186831b027c0c643b180de0ec21d9c06f0765) (ReplayFast.packedGroup 6 0x31e409c87e30fd301b403580690fd231a40b78d388fd301b4034816902c6313a3f2c06d00d601a43f247b98a7a430c2ed8f5e8f3b0064012823700da01ac03487690f3a1ee43f882250fcb324c0b48dac8eb70bbc3cb87290eb61f943f3cc790ec31d843f487ef09761f9a3f4c4a509521fa23b0c76b0ec212843b44c7980de01ac21184908fcb1e2c3f1c76b0eca12b43b0478b8f1612d425887e88f171fac25d87e48e53036c06b85e30e511d6e3f982f10f2e0bbc0358069003200943c58c770eb61e443e6ccbd04a632842c382368eb701ac0348c7705e2036c06b806f004600642f18491084610ac09c852918ba16143ad815f191e0d0c378478b8fe61e5c17785c301b6035c3f187cd05e201bc03580230032178c2488423027235143c585850eb51e2e03590df04ae1e2c092879a8fc70bc406d80d7019201bc0358023003210642c2875b02c205943f185e30922108c76b813903f235723f1c5c301b6035c3e6c79f0a491e5e3f982ef00de01b403584930f2e1f2c3e68de71ce631e417887e30f2131e617787cd00d6379c3cb87cb01ae03240ff8e3102ca01b473987550fc7095c74747cd85de1e5c3f187cd0f9601ac0368dc301ae03240ff8dab02e21d5412b8dce8f9b01b403587e31b861e5c3f982f10b0a1d6c25287cd0ff208f43d0475b8eaa38f43ad47e385de1e5c3e581690ed612843b047cb80de01ac0348ce318f2118466e479780d60bbc03784930fe601a43f78caf199e338c3cb87e30ed2035c064806903d607fc648479780d601a463c82f10ed21f2c0b3879706863242667c2ef00d601bc24987690f3a01fc3f34caf80d601bc249806d00d239cc6578dc302d21da23f9c2ef199e01ac037849300da3ab47548dd71cce118430185e10bca1fcc3e5823d0f39333e06d80d70c0643ec394c5df0a550bbe3948ccf05dd3ac66ba8eb118a601ac034915b82be31b2758c06b1aea01a46454d759aea05940b58d3c9aeb355c0b08da28cb7091c32d814c999f036c06b85290b861e7e06d80c91e3e10623ccc44b0c0d0bbe3cf85c30c020bbc392c0c901b61064308c7250c0d0bbe17784c70bc61804035806f092a01b42dd86110afe161c1a68799199e095c7404ccf80d233223cbc06b00d231e415f8cce8ee71e840f587968dff33246eb81611b111846036806b00d2008c00c8caf1b86058409c8d7485df456c2fe86010e52125c036806b004e006475884c30ed61dcc3b087650ba614c437f8ecf0c220c54177875b0b0e1d543b68391047a0ddc72f4eb18c021ca406d80d700da14ac733872922b6035c06d852b0c0201bc75485691d61456e2c2876e8dd31ba423547298c021ca271ec23d0edd38ae1f886069c231e5c184878a8f4b13d430347298e521e7e2e1879581b6032480b84188f231d543ce81430f211ca600c80250bbe161c11b8585098e170c03486f10c2611b428b8729065a38443a887a31932094c65b475180da01a46528e5704b238ca394c0db0192106400c8025046e035c01182b50b8214ec78c81f90ea21e6c3cf87a50f221e543ba841f0bb61ca23a8c023003204e4036806b1c561e8c6dd8e0f1ada05943a84e2b8046006409c806b00d231b46458c5302be1d42708c0d7019207fc3cc87548f47095c12a8e3c8f33009c00c839100de01b43d087990f361e8c3d2879706ee07ac7158e110ad238a28acc2551c8d455e12b8e7ca24700640128236a183448c84c4f35883a3cd429886e98dd21bfa78dc41d21823c6c23550c1824a43028aac01f0491454e14386c4a2a30a1c11c461d8c3a090a8a7c4f5036545361a883b70741452e14a8242a29304e4099914789f211428a2c021004e00b40198ec908a9450e2bc90f4a283037c06781fea27f0d741ed513d8bd6185289dc28b01d63e4a89cc3cb0b321bf4369513786d6170289ac4e71dc9068602d838e827b068409e4fd1837e04140c9815f1fa1441e8838598926f44d489b8815024a24da89bc121024e226289ac84711ee048c53f47518ea21d940938756a26701ac0ab802901c544c6398870b0aa91ca6157817b0e5144be2f38612a25b108c895c5f10b81156e1bb84430dc61b9c38686a10ab644a62d482b8a24f17ac1968616a24b10ac274839509293cde1ba85548b4b169438685570b4216a42fb8f370571169634e8737057216942fb469f844a0ae434e869f0e1a1b942ab85a7087d448e256912186ee42ca21cc5a70872156a88fc3d307f1447629e855507c21b6c387511b8be2122a26ac50309a94466059827c9ffb00747fe5043814602848214eab9d46332c1dc8eaaa22f329472f83b91cc109fe04e80a104fd44562f38614a227088c2ae51118146027c27a84eca21f1b9421e510d813a00a400d809f027206c2015c09d00360284015823704fd442e04e80a104f944262ce91078dfa19323c0cd53032a33b23bcc4b11e411d9e26185c30846178c39f84908ea71d4c3bc8759024e1d9a3bcc12302421eda3a9c7530ef204943c05105883a127c21f51038072020283bc09d00360284015860720ee09fa880c70d0aa943fe00d802b046d43f605180a10b2143ee2f186029a43065c69046238c460e827b0c299042a092a4dfcf61028926ae4df89b306ea26aa87cc21b043a170287bc099050a193287ac20d04953dfe1fe835507523dfc1e7461b80ca))) (q (q (ReplayFast.packedGroup 6 0x1b45f784671cc235c46048cce88cf2fbc3fb87f108ce1e640378cd51a96356a66ac0db0192106406b81f91de6352c76b84fb08ad1e665f7806f182e1c9471044679a8200fc5f787f1004a06f407680db01921064037806b00be119c6a1816519aa36646bd840704ae020431690ed0e0e365404a902c88cf119c3cc4dab857e1c723ccc02300321e6409c4d8f8bda12526c6c2750155350603787f717de3a6c3f88d4b1b191d0e143874297df35041dc87f70fe22fbc0358c151ba21c9471e4d418772009420187f70fe201bc036806900be35040e384651b1e397c7558e7b0ad203bc12b8e150ff1363e3f883b917df2fbc6a5c467199f18046674d4180d637446a0860100d62fd4667c799099d1fde3f88019004e333c1c684490fed3356036806f1ae20a1c6bd4ccf87e21fda5ebc4d31a951ffe3ff8cc3077a3a6a3ffc3bb076e33023fdc5cf0bf11fc63f8802509fe0b2406d80c908320fc43fd876100de01a462e8d97077236423fdc7f101b603248b484188fe300943f884ff059201bc3b087fb184a181a3fdc4ff05921d841dc87a70c0d1fe60778257050e1c1c360862d000602023f8c7f108ce181a3fbc56b0c0d1fc60348bd70c0d1fbe61283bd18391fb610582388f4f15ac60f428d851a3e3a3d0c7411f651ca6143820504ea3c0c055839d0c7a1c0633e82428c1b094c8a8456b804e00642e385c50721119e01180190b8e04e2012c02522be1e9a012c7a10e021e9c23383bb004a1fd2233c7290f421c0417787fb00da01ac03487ed18ee32b43fb856b0ff231e43f784670bea0dbc8b3456b85de1fec1cf856b0ad21fbc2fa87f10e5e18343ff47f781b6032466a87eb89ee1062394c70105de1fec03680690fd612cc6678cad1b1e334c1bb87290fed363e38082ef0ff61fac2598ccf004e00641c8806d00d232b4394c5810e521fe2667c70105de1fec3f584b30f42009c00c87f507220e342e28e2a8feb0ee40368e6f0fea3a223d0c70105de1fec037806d00d21e843f584b3199e336c73887f51d151e863d38f5f0f42036c06b80c900de1fb4760841909ee11442118daa8f431c0417787fb0f4e363c3f584b3099e01bc0348cdb004b01b4012916122ba1e826c7cc5907e241723f6c70105de1fb262cc0db019210623d3c7010f4e01a40378c5900da35c43fa8d7a8f4f363c3d347f584ae1e823d3c2ef0e021e9c3f6c76b097e1fea3d3c0690fe91c0603487a705de1fb438087f58fea31726d6c6c31f223bec7c9800b028d1fd606d80c9083201a45eb90808fdb0bbc06d80d700de01ac24b84b9095a12843f687f509261fc429490b50e030bbc6d687008d3b1a74343825c8e031c043d382ef21de036c064806900462f946508419202e43628b5c5fb0ee145a6011801909ee13ec09d51658b7616d4248470185de43bc3d382ef22ca1c0425c84ad0fd91c060368069195a32f41298700a2cf0f14365873899ab036c06b806908a2108c212852519c60edc66a516581b603248b1d05f0831404604b87428f4f40443d3915f85de43be2678f5f889641723d3cf5f0776364c3d3480185263fba3d3cf5f07760ee480882ef00da00948af880121de3afc3d391618ac6420a8afc06d004a160484187a78f4e45768ae825504b2396a8aece3722a7095c72050ef87760ee406d80c900da15a460590df1cdd3d7e1778dad05de01bc0368e711ebe3a2a63cc5ed18f1437e7158418a103405c267501185de036c0648d8f0832404424b84b9095a12843f687f520e313dc851502d87d633ea808c06d00de35c46bd8f5f84ae3d7a6c7c3b917df2fbc6c74f5f8f4e364e78985fa97df009c00c85c70b8a0e445f74d8f81b6032420c8e2b1b263d7c7588d8e9ebf01b46b78569052a101406d80c908320f741aa91389d630fa43034e599ba238f60b28e1e9c6b397c12b8e7a8f37009c00c90108ea31e8c3a847018f4e1c043cd4e15a2a6003c1d44df18ac6448a3f2c1990fc9345668a8df1032e347a68ac19903263452708c06f00d6369c0b08d5a9b8713cc61a4dad897212ec3b84dab884a149266ec34303fd333e17784ce995f11142624c9186aa0f22624c1bf21dd30d606b80231daa06223f9c06d00d232b402f8ce50e520a5488447f18bd231e23f4c4f10c0d1f9e3f38c4b1862065462447e78fce30dc0cb8c7a8fcf06640c98c348fcb02a4816812c8fc70a5466547d1802a001484047cd8a7a15523dcc06b00d23ac23cbc3030fa11afe35f80a88f230494221478b85561ee23b9c4611b591db61a890708eb738d412c8e588eaf094c12a8cbc8e5301bc0348ce50ad2336a177c79705de1ca43ab87910fc51d5e3aa875700da01a46568019004a1f323abc7550eae095412b8019004a161c11b8e408eaf161c3ab47298b0e1d6c06b80c903fe1e5c39482ef00d2006401282370eda1e2c3f287e7191e1dcc1298cbc8fcf095470847e580d601a46da8ca102ca382a3dfc25702de358a3c5c7910f151e76635816318a11e4639487e68edb0064012823700461db43f487e5027231e43ce84a50f421efc11287f68edb01b40358069195a37040b28e148eb71e5c39487f305de01b403580690046006401282f10eb61fc46568dc10b0e08dc3ab8e3702c235cc09c8c791cb609643c847578eae1d540368019004a08dc3b682251c6d1fc601180190ec2) (ReplayFast.packedGroup 6 0x181c222806b0fe20fc46d24025802e009c012856b00760ee42228c590e42181c1ee844500d601b402f84f3186a0fc41f48dbd1a1a36746f0809507fa1d0c6e4472198b20fd41dc84450c0d15ae06d80c90832009400b806b00d215ac6198041004e0f745f786390d6a1c841f883e918e231d41a883fd07951c86034806b17b2181a30dc4fb036515ae00b806900d62f6406d80c9201e106229bc1990c351116035856b17e90e762e383718b86133a06cc4f708ad005e1b88017004a036430084cd023e036c0648601099e108c3f5845686e3005c06c8601004a0dc40af849700de01ac3b584cd099e45ac22287390e0a14c417c84ff21510dc6012802701b2005c39083710c02125c1ce8f1122d50e7624b85390ed50dc630080db019201b4034805f02c2321c1b88c371912010487584cf08320f741c2839d0a6d1c862b587f08d9b01043cc460d840a183229bd12319090e76102828704a63634394863d0282414a1cdc4e703110e660dc80f10d8108c6118856485df0aec38142c9833208ee0749034803306640c98d16802f009400c8161004e005c27f846505921da200bc017003200940b082ef0ee1005e013801907760ee43d380db0192106400b8e2b0fe9005e012801902c2009c1dc83bb020201b400b8e891cde3afc7ca8287080a15a431686550d9a197483287a10b39005e0138019077617ec39c870501b6032420c83dd004a058408f80d700da017c1b883f1073a42d4851852504760e64232839b1ce634d400b8536873b01b43cd915d0ea908ee012801902c21da200cc0250032009c0b1846100de01ac3b4849309fe1dac17784b90ee100660128101004e047c034823b0e42323c0dc8725073a0e6c1fe876f0ed2051c6708c790cae00643b2863b19a60dcc023876317de0fac6224725847601a401287210e92323c01381b900da01a4656810101b6035c65e828701e21b0422d84650f9614ac30487f28e4301a45f287f0847701a45f2802502be1fc464740d980d2009c03580d918da2fcc1dc87211ba1036601280d902c201a45f08025023e036439287b881b3036c064841900d203645f0900f18823ac4013806901b233141fe809b07ba1d34660835100d631b40368ca517c2017c11f87e3047632dc64180eb037e3f123a6c06901b22f84390c0db0192437a11fc6cf0795005e0208095020206e45f780e90c7a18e47c080170e0e08fc0a2437181b603241f9841881b3036403e875481b3009406c8027077201b41b88e5f1f2a39ea1b8c025007603640408df10ea1036606c83710ad61c921b8c02500d618bc31d802700760eec06d80c908321dac1ee83f30e420dc427f82ef1e2645aa390cda317de342a1b8c0250e9218b432a802702020dc4713865d838e11940a34371804a040431686550c5e00ec013806d00be1c7c39081b9073211941cd861f1cce08fc38340d9804e0ee40368e5f0c5a1b3403780691d5639ec202856905161662013c06f06e2305c39280d88033009c00c83e71db642d41c6437186e215ac3f880d88c3709d4053437181b2197403787f10b8e3bcc3f740d980de036470d802500de036432e80d700460dc40c8861b030e345230dc0250cba036403783710322047c708806d1c263e5431a8699050e095c07780c9003202d4136830d05450dc6037806b1b4e040408f8e1100da384c7ca862d0c5e194431d80ef0076017c09684370eea38a41b983710152333c68f8e171f92382430d809b0e9a0fac716477580de009c00c838d07ba0fcc0548d1e8e970c240f640d981b206e4035806f036e367c035806f17ee036c06484190477370c30340d98cba00940b580ed0076036c06b80c900de008c20c83dd0f061e7c3c2860709ee13ec27983f1031234543a5877f01b20dc411d863d17de34ac12b8774847705ac076803b00de01ac02f863101023e546e58f8102021c8411d801681b3036406b806f00d634cc6ef8e0317de0404806863d1d663e048324785823e01bc03585c50c0a15ac5fb8c1d17d206cc08081990fca0ddc3c2479f81b6032420c816b00de01ac02f83f307d60fd430385c70b862fdc60e8c23077a026c61284c508b6303c61484010ff11e0e06d80c908321974037802500da30243c1900f1a4d1e0e035806f00da36fc0808c0901b6032420c83dd02d603b401d819917de1f9431e863f086e3e047f686730e3e39c40f7845b098a0bbc28086070f3e13ec3c1476184aa38fa32ec06900de01ac63980250ec21fdc64681b90202057c0a3865d0d32195c034806f191a036c064841917c632d4020804718860fcc6684cb587ba18ec034806f00d631cc080806d1956017c5f78c4307e633441f58cd519b232d41a98cce99ab032400c80b504da01b403780691956335464f8cbb04a60a1c07882a497df06645f74cd58192006413b80b497c701a40378be31da9333e04c820b0c3d2fbe07480a88fef01bc0348be30fe3036c06487f11daa10623f8c0d7019207e2333c6530ccd1e660cc90368f2b010407487e48ec3116c03780690ec2336c2638be30f2900963f887f7004a036c06484190c02352c233c4cf099a13dc2118456804b119c3fb802500de01b4035806900be00645f08c53198632946368cc10806071c23283511d5632dc2b483a90d8e1e6462090230c0d1e6604a828701d6193a233c7f100de)) (q (ReplayFast.packedGroup 6 0x156e092855aa237033c2964b5b86ee2d6a5c8c4f908a51d262518b908a9317b42e085490e91443e25588b69a870e0422b47418b961d023a3c5d51a861d1a882ccd91f7143c635a86388a3f147c30950ef881a1492875ca15061e2a72871c0c50df6143a6f8c1251be1430625690c0a1bf1b2c3874e898986428a4f6ca19061e2aa24b0c961061e3a224b0c96113d9435e24c8d9ca17f13ec80f509b89f23b0284cc1611b992286281850511414256111881ea06f03e40d9456d847a15b221ac0330869135e81b84d6a123298c1848b3c9f7b1c3c36583c48dd7108428086eb1f79423e82c83b4a10f0de47dc8cd90ab92d7602981389127224c5ae84a510f9417682e8b67093e220a840c4bb16c541f606f8418a0f312d4530506f81c241a42928618a0cf045c0ac46e98dd214c2832c42d1b19417624d84b51145224e25084bb11253c3e256909b1e1d415e1b984ad20a73c947dc50378dea1b847dc446b88421404235503586e63c3a816c4ff0a611de60928778a04706f411d46278ba2189c7dc5017803e00cc1c64fc99f922e52806c4af096612dc4414fc9896212d45ba4e25855617441624bf797ee2d1a597cb2f14ce2a842568a82965f389459784b914b5389653084b314f92fde25c8b38972b22d444484ad1139129e208852a80d3129c5fb887f113a01a45ca44a7894e3f247124fcb8a0a3c6a253cb8f1736129c5af4fc9893a12cc5b34e2596ea126c5d74dab9baa39946638e7f1c4a36ac74a4231806600842a182309a833ef42808d4095372a6c41d84a514b92a6e25d84a110812a467e48a9b0a022a427e4c5050a062a1a7cacf95108a12ac5444f95897a128c420487f897a128c25c887e9f1f3e3c25584bf16cd3e3e44184a711453da606785249e1b03842924ed38a0235047624ed183ee0d2a760c42309861142375c6f50dd611aa670c42319c111a623486eb0de92b862818ae092bf089c112895e99c3130c670454b8bde152c2e04eb38a12140c5d74e8b8a122eaa744c22312f538f62f685c09c5b08844e74e2989e2109470dc05d00b2115a70bd10f0e1d255e113822512ad3856124857e9c2712b41bb843c9c2301741c84e0986f242ca701c0211dcd37ce091884c91e3277c18988f09be312d42ad4961844a25826f0c31311cd377e29e85cd1da1372638285050a61370e2f782ec901f04944074dbf86d244da6dec49d095e2eaa1b5c03300420daa6d3c30f11c10dae1b5835d046136961c685649b47015405b4d9f844a430a6cec3791e1936663da83030fa936566ca831106061dea6cac777060e1eaa3bfc77f092536362f485c09af707a40f188b0954f2a9c1888fca974b0c1c476487590ea248a5b8cba516e212fc4584ba5897212f44424ae18a0a2e92522cae11489352e27b83872129350e2e5908e95c30c241818ae09a831bcc84c4d0d895e34342fd4d35860228fa527ca3b0602293a578c30315e12bce1818af29a670c24574c30315d134ae51c83011499349e15582b89a4310b401a4d1f824a3cf268bc031004204e2686c4fb0e621ce436f87052121342e18388f299c3178c2454cd98dca1c3a66ac5e70afd33460e981130311333e39885fa996b18046454c8d824e049440d4bf589622fd263cc42f0b8131d62ef86128dbb107c26d86dd08792eb62848bac98e710bc0a890a898e30ddc62cd0b30e61203609381251019310e010823695cb0c0451e4a4994920c0c1848ae4949328d41808a48986f03740ff4c359e2217ea619c30114851d063a085f898530ddc7874c238396038a399c0630e651ebe00b87ae921f12b42578b7891d7243c475487583ca21d260bc4ad093229721a4c2f9069130262ef861697ef12b4257849916d12fd6256849910fd2fce181880a83fb072c0fe4be997d22fbe188830312312fa651d8be3860e23d25f0c8f1060e28d2487c30906220c0c48748f7947a0c1c47b48eb91d60c36186830111d12f6617a8c1891d723ac1838a2e948b29141808a30965f12bc258884a954f23b41838a308c57100489c45d78bae18aa4d4c1c11ed114de07885368d9b03a43664921812a44ea41cc37522391fde0e3907c864f0a3c193419f8396067a3fac0431b191fce279911e8fe3171c89647ef880a43c23f5c1d10a551f96020907884c30a3c130473b81e21cea3b5c401079d1cd61fe87348e57019c3954217842e1daa222c1d708890e6e0eb839a8fc701045f747d1839a055a3e5c11320cd1ee607a90568e33039c38c44e583ae13923d3c2991da518762b4861c8f3f104c23990868f370c2418187ce8f3308341244785824a44123c1c2250aad1dfe88d90088eeb0cb489e4771805e007411b4007800e0004007906e8edf042c00e8031072241c41c7476b859a09323b4c20d04991d962df82ec8ec70d0c871476184de3f4a30ec7d10c391d6e181830110711d5602c813a8ea342fc18083071241006600c8d211be51c961bc8377135103ce01c8724809703cc025474d884a13aa3a4c54b00691d0e5538303165d1ca61ad8ed88e4b039c86b80808e431d6c12b87608ad703e47ed44458822139c294419f833e07e206dc10b059e0552034c49f094a12ac5cd405f9fb6022c06780210759009e2e6853d226217da012c5692295005e0358069002e009c012805f17b21fc4632405f81b6032420c83b9088a) (ReplayFast.packedGroup 6 0x37be8e386169a3b076c904852d065244f2689cd13032e064c68e4d139a2606646f74d4f9a9e33ea6a4cd4919dd380e7018ed89aa333fc6a881951ab9483e6a681951ab1353e6ad81951a9d35266a481951aa91a5e01e920e83e307c43398696a44348840b881651b9948869118c6a9b6b48840b88db4a447059c65e52219942059c633521f84ae19fa90ec02f0265486e01c80a6a43304140a35217a1f209aa89fc411227d48562688188a42743e478b4fd59faa0a8a908c5730b81483e12c8080a41b00e4041520b822e057235dc01d0d7548260ed815a8d7700c41c746438d76190a903c94d102e07ac4924931908a2104282884c925724c4496850312553b7e0ed8ede920f241c468823d1299481610a82990491480e8f2824f022e03740aa5201849e03740ad51b3822646ca207c40f06c60ed28ffc00f002a08e28fec4070b3d47ee1e99088a3f3042c0ac51f783b2056a3a3c4a30e8d47d60918442a3e713d480f51f18bd2184c28b91ef88220f6a286c50d018947b6204858c9f4b105c7d251eb87b213a28f4c42f09210ade38586df0aba0adc22051e7a0fe102c2454fe380c23f8a8f2c2190499478e2bc8526a3c300ec081819301da05fc8db8082a11f085c1da908f00660b64126514d880645328efc0a10532038a8eec3fd06aa0e828edc103036e05fa10ec26b043a163280ec1c720391d36278874c9b6b05946da51d99cca0afc74a51d781de02128eac3c70b191ebe15782c48f2f1ebc00b87969f6312bc7d851d39cc2119473351cf994a15a46614537808214da193c1c1064d057e0af91cea2e702cc8b9430d86120c323fac0eb0fe91f9607487e4a29713d48a550bb89e242ea8e8c10b0fa13fb60b18fec9ef7018c7bd432583760c926d6c0631b591efe12a87bea39f06e48d3467f8cfe18cc04080050485312604b8c48a39b3c2c57851cb8e1615728e4c615238f0cc419780e2a38b361c66381611ba9470e2818f26a38302b414047a78b1e1e9c2bf51bf813a028c1fc51bd87de123a8ddc15105d946e616a85c0a0db13d483651b78cca18ba8d7c1dd067141b68b784ef20da075c071513788121062759c30312f93a0621284291e8902e67408ff5017242c261bc0cd186d39de0e58f4487ab06cc0d7810d21b102e68d780b909ea3acc73b909f07aa00c489b4eb3a33a3c2c5788eb3227e427a759c0df228245c25e0c2b31e892ea67598ba9178146d60e781aa964b0c0c52f45458a8a2c921b6c42d06d9456e8d585289c8339045974e7789ea465c84f4e4186062c5271dc30113ad35d64b484b912e534b66ba8c8b22b6314a587c303161d34a61c1842708ad31e62f68c7886bb028c1ae4d239a4639dc69682731c81348e691826f04ea34a2691cd2304e238ea573c30315cd452e0c2914aa25710ac8955003a00613b28d9c1d302ad46be2e2860709f646bc0fb84192363102484f51af89f613d42e2834d0696150417c82d50596170484f840906d141260669048a35b07547a251ab819641f2845c02f21150d761ae8034a3530d748cbc40907b52c568cb8afd09662c528cbc4af232d27e618789f89f570c147d54b25803e00cc6d24a9995320c0c59251a3a346357462e81651a89469e0808146a34b15042c751a3a34231dc0b58da8a343057c0b08c8ea33f0be41a6519d8a8215928b5d16b15410da61b483da98670bb417481d902ad295e52b83091865466e21184cca3330dcc1f2517d998e39fc12b8e64a237032c88d49a7853a092a253c4a709dd0fbe20983ae817302e4118c5c50f4902e611889a707de17142a0856500aa427c76a80b9019e0f6a118c9a707de08c27ebc3d9213d3e3e17e8820934f15041f789a69b173a54756860b1d5d269e2b282770b1d060e0c184ea915b22b46c5499d8076020a4c4c10103721b024c3c987133a0c5c4d3497f93123f5c4bf47a3a2fa32643d18e3290ff21fc7c7519789722bda8caca7d23270c0c58a519185da462e08b85c09feb13ec8584a178562462a507c0571fe9282e5058a17095a283a8c7c0df075d463623d84710b8127e618189f8a30b10ac8b7517da30a45f28c5c2b300694626206841893130c741908988a103420443e84bd16bd420625b84af11053f26206852a8ff301943fc4e8189f242c26ebce6719923a046eb871d1c4d2ea62828ba897373f245ca908117350fbe2e2909f20b60fba8c3cb2d06062a8a8c2c25904a6329260bc5f1085e0acc2e04a79982e29e42508a5a825f13e47648035025e114a89cd13906020c244b25139a272259a8bdd17b134d44de20c80cb01fa44da8c1cb0323030c0c5334bf78b7e0ba25a5cbf716822d2c2568b5297ef2fdc25984af16752fd62598af8915b376c0b08ccc9143228445685091145224e5fa8892915f22bc8bfc5011155271e2828503138d45f672b87a3196d001e0338006a2f70c044ce4af180b604e252aca5506120c045204a5595e22952579c1532151295e5798a56a2f3043c08885c0a2ef0acc1745175839e0ce28b9c4fb07f145c67a281aaa2df13d4274516d855a0aac55a51379e8a44da8b5c303165545a608a8490a2cf0c0c585515f8a06415a8aec0ad035d452e21984eaa2770c0c4cd51398606262289bd0d9035544c6056827ca25b1244826848aa24709d4079511f819a032c19d511d86b60ec25adc37916b5)))) (q (q (ReplayFast.packedGroup 6 0x75467b457798621db406e8cff0aee117c2308d0119f6075c0e88ce919d6340c07691430e7a3e3401e8cec8113037412480cb01111db60488c311ef21db2925c65f0d8e0e9a7bcc0791a0526c62028d028edb0374618876d21ea49aa3b6cc3100c206d42b385791a0633ec202876d19ce07640e981db039a33dc6748d0119d60a5c305809701da44222cec6fd0b391db6681857919f610146188f79136234040e8876c9ef330c406e926c8edb1db467549b199f611946818567036a0aec0a5865f0d8e49bc1d4807d001e004c7bd82970522492c67b472d812230c203cc0790aef33fc8708171039a33aa03cc57700f233aa2bbc0dd17ce05946738cf50e5a33bc16b824f24c209242bb847104311cb606f89b102ca339c07681b500c2076467b829703a633a404b864d0dfa076c680860b23fa159c2b48f7919f501e64d88061039a072c0e881cf19ce33a46808cf700f233bc396927181de33ca396c2970c16025c0da80df0c9e1cb4359845b08ca167491cccfb0ace0eca4d8c4070d5e34040ed90e08d5f1014203840119f6340491c8cfc80f3059467581cf19ee0744680860b00c61abc03d861900f226c2937c465074d1abe0e78cf7052e0744680860b080e072c6748097036a0374062864f0d5e1acc2ce8567049e3d8415d832719e11cf615d920519e20a4404c80dd04920834676801f049e032c7738c310e7a10142bc8cfaa4db1e64935476d98621db4935cced24d309646795267801e33c41d485671ec11db661880ed01ba08348a190f519f6159c68184050eda433c67c5265a40a02646784105820a025c0da80dd0c91498e15d8248a497492c6785261849200bc0ac518b86a60f2a87bc3af06b633e24acc567053233c46798d0300c60a0c87b86fd0b3e038406e86090c1614ac680465b838a018c15f865b1f263e7433e8011048d196e005800d0cb509be13c826f04b22562170cce705c233da7ffc11523153f560b28f9f82aa339a142c28504de3ffc7ea468b88b611943454edd9f3e3b7292fc011048549760c88186a4b706ec1448706a4b302641478f92a19b0d7c8665257838a495667a82d719cd1a4e0ed81568d170574673459b85ae33d218fc28501324324137868f0d161acc3498fc50b360c7c15352538f3233b2925d20524830b4467a47ed81321fb289fc70319d1429e129908184ae33b47d48c30a01b15a42028f910cfa0e8c00a80249eab0a1c03282391eaa080c105826d1e2e33c27f7cce721c23fba801c76319e93fee12c8cec9fa7022c6184763836a3f4c6759005022633a40e08cf706861d8c06683369fa706dc3e58ce89f3f00840454d378ad20d4420283a883e33f4c1a081bb03e12e6e071840d0c252cd65cd8adfa1022aee80684bf0972225a517c4b7097a2e5a18ec9ef060a0c2c517431795762cd418b8ade86332aec18e8319156d34260b4816f02e234da682c0ed1f3d09ce682827304de3422682cd0504e236c244fc8c9113d238650b90a6906320c47fd88e1024a235a7fdc1210246277a418c831100a049c416418389ea060a4f7c309061e0c0c4f7475b8eb6217418488369fbb05940a54f6f8b8a3fea71ec021075d351e04c8d469be7101c3834c158b860bec60a413b80b604ea6d6c1cd1f352f662e18bd8991b015c920459b8522166a4d1c6c11b5a004c1d04939902e24e409288f8919332346f988fc905303dc1fa91889047208c41481eb03ca2322414c9a303c62342411c829104607a440145298a52353c0714de992ce255c4d2417d820a18f431c863f1f02198c3398f6f1fba05f21f6c3ed09ba44fa6a9c01f249535462118e3c8143028c0508592887f107424e843e803300646a84d4f81aa0344051809f2005351e1478f7a9a3709cc1388d628f031e046a34d199a3237a40cb8d529a2b065c68d4c979a2a353a61ecc3d192e30e41378c3e992f09c41398c969963140c6644c95889a0e4261ecc3d192a09d4658469d8d3a0ae215ac03300620ad2817c0a1014640ba928c51720253efe7df8718a49f20d4429c853024e2022716c101038e051a50ac973153a088c4f2495f92be38b450a4f719ee22722923c6bd0ddd2e565ca9247096e12fc25e85c716bd491e2e185c717352e5692385c30b8e2e52926c05d046e492e0198390a48f171c923883f096620ea923c5c7248e0c0c43152478966491a924c89909662212923c5c721013fce7f991dca48b0a1c12152438c761f8a91fc62d01012f361f99084941718ec054406ba47e01ac2d785b323ce038a487c5c30b8e2cbc2e28a0b044e2e844878bcca48317142e38ff0a47f16bc2d981d1039a123a5cccb99097a226a49dc4af096e22ca457c93b024a23ea035c5af0b6601ac03784909143228445788b6a47b13dc80f456d8bb615b291dc5c720b548e62398ef6a46f0cd40ab50b3a166425a16dc5c10afe086416d5021803e408216dc29d05b6092291ac845060621a21c2c4f7070a1142919c5e90a42185a918c41120e91ebe11e87aea45f06fc0db8c649fab1a5c12c8fd4a45b171c3f4522b8b9e140478a4f058846428c228805b1e0948a602d84508cf7151c2c742298cf619f433a8695045142e61f580532171489e086811109d5489627c8456835b18140d64d118332064c6884bf78b6e2fda55dcb5715de0c8455d461d880a1872911c40b0765) (q (ReplayFast.packedGroup 6 0x1e407280e3081a102468087f719f9051e0f3814706b200bc1e68299053a33c467b8cf302fe05221e6c1471f190d6605f8325936233ea0a3c1e7023a339c2b38d030ae6051c03180bf19f610140df8577012e193407f8f9d08b6119468086fd2462167c03c86090a55052608e8ce7012e06fc07f857700c619343588fc50cca411417e900b03220c9419f81fb19d5051e15d92050b1d02fe08e8ce700622f9c05f81c7037e340467484130232046c39f40bf86b233bc6798577012202fc9088567028e30c412b87ed19e204746738149057e33dc15d8f55079a025c19f913e879b02447aa82a9001a1c0434a43598af248420a3c01d011502fe00e8fd3023a051c05f90e1042b1abc6814147a42215e410a8cee817f02fc06183fb2422159c08e8ce70aee03fc01883ad08b6051c77d867f06b10ed667b90d519e10526205801d1fa633cc01883ad085e116c1d7811d19ce03fc03c8be7029211cc68081c7029a3bec1da816519d603f420c8ed503f10ed60488567023a339c2bb8be7243e33bc2bd81191a0633a42038c48829333cc0488031075e159c1d6842f1dfe04742bb848f21c2052477d921f06b315e4677435784ae200400282408293047467380ff08b611cc8708148857b3e740bfc2bb049904766818cf3023a33bc67a8115022e00bc16b90d104990476853809102fe3404203811c838702442b4860d0e7904760e18065022633a404b85771f263e443268f5d00f2047467d8569004a3be400a82bb0752116c0ad411d823a038408b811500622f9c39f42478c8a3f8c2b3803f21ed05fe018817f080a40ac67d417f812200747e981c300ca044c67480970aee3e4c08e80e1006201e40bf8cfb0ad2403477c83bb0576406467f41c3823a0384066811319d2045c08a8577006201e405d81c3036e07046808ceb19ee15ac14e8d03186233cc6778257048e33ec30e83bb077233fc67c918908ea3e6c1f390891a39091e5f384850aea0ed20bfc48507590476014802300f205fc07182c11a061cec0898ce9036e091c6818029004601e40bf80e301ca15f46778065012e15dc32686fd023a167a123c35719f605fc018903a823b044c67481b702fe0d5c67d80310c1240ec2be8cef022633a404b85770052008c03c817f01c60394123811d057a33da1abcd03048e00a4011807902fe038c072811d19ee15f46778065022633a404b85770ad2101407e8ceb036e193477c86fd05763de42cf42c181fa33aa15ecfeb1df1091e2be872c82ff05fc0f3c1e724e230c20f3c56b19d603c4679417f823a33dc0bf8cf505a61d8a0bfc409022633a42be8cef19fa0fec04b857700ca193c36a909f02fe134c2068d0082ff0fec018801d079e0f341a983dd071e33e208ec11319d207042be8cef0aee03fc011802900f2340c08e80e501c6102c2068cfb1a0215a4305817f0e3647f20bfc40d1a02102467e84d3017e19a437d817f0a2206440f38f0119d50476681811319d207042be8cef00ca025c2bb90e9023a19347c98f5d1f22414422d921119f615a469b87ef075233e400a835906ae08e412382c1057a3d1c67a862118621cbc1dd807f0bea33fc30088bca42300c482a5051822633a404b8577038215f46778065023a193437e803120a234049088569076233ea908c60b0aee47f2828c11d0062414467d92090afa33bc2b4811319d2025c2bb81c10576475e16f8ef8823b04540898407080a10046808cfb19fa047420750e980f243a42f685ef02b543a608b811517ce151c2e0473b822a044c0188407080a340467d811d1db115f62cd873a8af715ec2be85c0a1a32f9c03c815b1f1f17b49084f8d805e092a39dc02f049115de39d8283005e092439d8d03052e15da7bcc609067926fe03c81569003095c8eb473d9f5233b2396ccef05bf429c679426381da05c4041414f8522098a082cf6119dd01e6396807919de01940da814f19ee073c0ec81d503ba04146758ce719d2434468080ed012e0b7c67d876d0e7a3bec38f845b0e5233cc67c828704ae00fc7ba473d829e33dc0ee8d0103aa073c67580ed0eda33a404b807919de01940da873d01891db62038d028e7b01e439dccef050e33ca16fc14f19ee0754674809703ba34040ec8ce7020a01e467781b5080611943fc8cf2829f33cc0a78ce7039a33ac07681d319d2025c0ed8d0100f233bc12b807919de0a4c03281b50e76340c6f98690829f3de403c8cef029e085612b8cf2829f01e467781b524e22002082c1cf03b233ac0b28ce681af0e5467e409181e203bc675856b1861022667c8ee119f501e603c80911862166c04440919ef2024403c81cd19d603b40ec8cf70eda037404086350d32035c1249205041a33c4676876119e5035e2cd8078812301e406e80d701a22f9c01e803f19da33e4106824b049217bc16f814f219901e63b68ce71a060244618821500f21cf40824577a48233da10acd0319ce1db40da80dd186201e408280ed137e33fc2bb90e91df618cc0438081077600f467d914319d9041667581cf19ee074468081cb19d208546818407052e49c4082421599d6073c67b81cb19d21db410a8f8f19e126fe6818c3102ca03b43b681b50d5e1cf44df800100063dec1458cf2937f05943b6873d01da06d47c68081001626fa7c6c07900c21db40da80ed0e7a3e347ba8ce9052e) (ReplayFast.packedGroup 6 0xd6208eccf7081601e40e281c919ce34048188485222a14aa036c01719f60e542b3806d19ee005c67d8ef7005233cc048802519de0a1c22d865b19ce12041b1840b17ce1cfc06bc00700f205541678cf480db005c67d840b00de01e486a867b072900a600b8cfb0052340c20080d6805301e400b8cfb00de0fec679802519de0a1c0488fa71862095c0368215005233dc86a867a80db005c67d800700f2055c242876d1a01005e003807900da030c00b406d800e01e410582bb1f3e0474105806d19ee01e40dc8ceb19ba33d20a0c2bb000e01e40a08f9e84173e9c6188cf3004a33bc143825702fe340c12281498d061acc2cc411d800e01e400bc017207e05241fe840319fa0474680414999e60094677828701220f34681411d881a3e9c6188149077204720a4ccf3004a33bc1438fa71862095c048861d1a05005e68181490ace3e9c6188cf3004a33bc673828704ae024403c861d080a0f3400b87ed08b611946788d01081a14ac86a91148293339c679802519de0a1c7d38c3104ae02440308d030ad210141e687c304723be43838005028648fa08eccf907ce1062036c1c506ad00960368299004a33ec2bc9055072a0d9c2ca402580da0a646788d03004a101414e8cf719e602447d38c3100c2047418f8cec823b083486740259f4e30c467c83b9023a01b414c8cf119e600943b4826f19d900967d38c3119f20ee401f811d00da340c202829919e2026414e8cf705060384679814904b233b467a80250c02119c20c414981223e9c61892571fc5047603682990cf501b60368cf301223e9c618806100f22f9c7c28cfd0136052467d811d07fa0d5412c8ced19ea340c87a8f730f320b5c16682d90516159c2b98cf719ce17040e28f931f220e8c1d483bb0772116c67f8cf90c0232ba0a4c06d00f2102c071802d0af2415208ec06d00f20f1c08e8d01081a477c2c8411d99e6001c03c8d0302920a2c1aa83fd013602447d38c3100c2001c03c8f931f220474395820b0751047614580911f4e30c4030908d0d2218b400380790ace43d46768697055233ac08e8fd485530a2c7cd833f055105260a481c71f3d0d6615f8f9e86af0aec8018ce685c33f5467542bd8432092a105d2550d1507f600389be83cf06f46754149838e072417041479a0a4974674411d82ca495208cc03d01ca49a4042410584ae0a1c048800700f218c433e808706ae438415d81548053339c0e28fee804b101467f828b01220eec0128cf1013200a467790a70c3900a667f83bb1ee61da467b82d719ce438423081c513450096145809100523d8401240bf872a41541b3858c81130eec1de808880530eec30e8104804b429c6774023837a43b2003c0bf19f626c46818cf3017e33ec0038cef0ad20524680802506b2046408e8ce70aee008c01490a7028e06e483f8cea804b04640038cef017e33ec08e8ce70aee00940f38d030ad2196c67b829b19e633c4853828d0d061b1c8798d3719fa3b6c67c40259a06009467481491a02139c67e84d10232001c67780bf19f615a47bf411983ce0474673845b029234040128ce9004600a408c81b9038a33ac67b907f019a03843f58eed065e06140fe4119800e33bc05f8cfb0a2233dc08c829b19e633c46818099041615a485391508233116c08c82bd1a0504660038cef02320aec2888cf7017e33ec0bf852d19e61834840452d800e33bc0128ce9023a339c0318577005e1fb46788f170e0609b419f8f5719e5046622d81188a230474673845b000e33bc15f81199a0604640038cef017e33ec2bb856923ae0af605f8cfb000e33bc2b481491a0200946748023005201e404c809b0f8633c467e841109ce038c88d858b19a904660038cef029234040128ce9017e33ec03c80e10232026404d8cf119fa139c681852d0b1615a466a87c2823333cc0038cef023a339c03185771f2619f468180bf19f615dc2b490a70489001e15e811d19ce001c6798091053a33dc0e2802519d2046c08c8be71f1e256215ec1491a02001c14c8cf1013215dc6798091023a339c031829d19ee071432786d50a22038407f802f00f20af422d85248a23009467480bf19f61344273873519f9001e0a48d0106b20094674811d19ce15dc07f8023005200bc03c907f081a33ac07181b901f630c40b2800708b614942738cfd01361922003c1491a02009467480bf19f60474673857701fe1b04003809b077233f467c84e71db50d66011802900f203947fb4149805e0d646778511053a498c1ac8cef0a220a7408e8ce7038e02fc67d8465004a33a408d81190aee03fc0178be7203a197c36381491f3a026404d800f19e233f41d4856704a2162c17185c0829300bc0a485670495144667b80bf19f603fc08e8ce70a22407432f86c71f020d6467781c708ca018c2bb81e71f3a4964933451186b233bc67980910576047467381c7017e13fc0128ce9023600bc12682491b1e25621acccf3003a0d647e943cd8ad2429c0a343598122047467381c7017e33ec232857704ae070e0a3817f8ad2340a0a3c6c523fe0ea2012cd0303ce02fc67d8405028e33bc2b4811d19ce06fc04b80630aee19343278f5d0d8e05fc67990a7038600946188015000a0ea40a18f7482ff02fc67d8405023a339c0df8577012e051c677856923ad052605f8cfb023a339c07f80230052))) (q (q (ReplayFast.packedGroup 6 0xa7412842a98a7a022206dc4232146114402d838f00620d841ad848b0922076c0aa80db0fe10a6618189fe851b01141bd864301510a161b7922484df128c3fd424784663f3c11b424388ea46ca11cc303132d08360b6901a841705ac8f0420188ea48220fec187031a075c274418f8802462a0bfc17f031e26d20f9c05b1a2e0e420f3c0a504e636bc13a8dc483ab298c0e1ca5906f2296a0c7c9ab02fe0dcc4d6417f8e4a26aa0a4c9390292048c09388488293226c0908a80828f100c297845d0742491c260414187fe14bc287411d87fe436a08cc05900aa06c2082c1111a41035e07a8053016d03265d48bd28187030c0648c8904aa3832064c25904a6321a061ce07190a095c70240c18a46077488a40918e161a6c894855681130de42aa4087870e036203cc031004204ca037c06f126a048453d406f82460494479406d92762e6201bcba70a0a2efa014d1c5005234f40b78c6c805305a40b18c52804b16dc2df82ea802f074c0c7401599c633943058ccc801f12746ce400d8b5e181a005c3051475001e09b8d2c800707548da4001800233cc1458d028003005c00180fd0001000e6798fa71862095c0038cee800300047d3800b19fa33ac4d88cfb001e339c618800d19de000c31686551ed63bdc1ca845b0ace497c38f400b8802340a001cceb001a33bc0078ce71f4e30c40b2801719e6002c00089b119f603940408029000633e477087290ace116c90f8efb0e3d00360058017019a494c0078ce71f4e30c40b28cf30016005c07280cd00f21a5c31a8699001a33c43b0828519ed00360058001136233ec2bc8ec6800f33cc0008fa71862001c7fd400b80020aec0058cef001e339c00b8fa7186203f4675871d19e5002e15d89b119f6030c0078ce7002e03947d38c31000e33b407e8ceb19e6059434b862d0caa052c22d8fe0800f005c066914306490006005800119de001c9208fa718623d349354007800233bc005800f19ce3e9c618800702ca33d467582d12029001e037800119de001c0078ce7002e03947d38c3100c23dd4001803d1ef633b415d806c800f001c03c8be70136025c67e8ce91e8a13843034001801e339c00b8fa71862005416f800b001e339c00b80e51f4e30c4679800d067e00043198635006e19cc34c8ceb054606e41898d0480030b7c00b80e51f4e30c4040806f0002009201bc34319e9003616f800b001e339c00b800d006e0092037c017001e339c01bc1b90581009667982df001e339c00b80e5019e3e9c61880610e0e3e4c7ba87f90c5a19f4002845b010e090c1cf9238801b003c673801701ca3e9c6188099012e03046788ce905de1a02005ccf300163e9c618800d04b2095c0378ced041a33ba006c01701ca3e9c6188061001e339c67b81c5001a3e4c7c087070cda00dc67782bf004900de0058fa7186200dc01e8ced00db083400b80cd049100de005800f19ce33dc0e28fa71862018400b80e5001a001c03c80371ee900a67d38c31007e01b2006c00b19ee003c6738017019a0264000800d19e200a4676820f00de01b43168f6b01121e646774089857e0902037c017019a3e9c6188257049233ba036c01701ca3e9c618800700f2020401bc0fd05c100a6005800f19ce33dc7d38c3104b200a467782bf0f2500a6932800b99ee33cc014809719d2002c15d800f19ce005c7d38c31000e01e407e8ceb068249747db40298576003c67381c5002e03947d38c3100c21c1c7c9866d1f0200960078ce7038a005c7d38c31000e01e407e8ceb19e63ddc1a08146802b0594160400f83fa3e9c6188cf3004a33bc12b800f19f611e4240848919fe0054316801701ca03240638fa71862001c5f380fd19d605c4043869701020224676803707563caa00ac1fd001e33ec23c8cff19e6009467782871f4e30c412b801701ca00a407e801519d6022433981710ace19fa014c1fd001e33ec23c8fa7186233cc0128cef020a19c400ac20103fa003c67d84851a0211e467f8cf31f4e30c422d801701ca03f46758171037a14bc0f98cf5067e0d0467b82d3223e18243b68512801f33cc0128cef050e3e9c618825703fa116c014862d0d7a3dac007817f048600541d2400f805218b4679802519de0a1c0fe845b1f4e30c41dd8cff02fe11d40078d008053001c03c81551f4e30c4679802519de095c0fe845b002e039406480c7000e2f9c2f880291a0211fc23a8cff077604640428ced007e035c10890cd19f100a61438fa71862095c00b8403005206f41604029802e03940e14025800e01e42cd8154801f100c35e801701ca3e9c61880610752003c07e81e70e0d005e00b8cfb081601bc7d38c3119e600946778257012201e4105811d21aa33c40a485671dc233e401f80290da218c433e808102823d62014c01719f6102c0a48567075e0d3c0368cfd00520f2c10ac3dd20490526681801719f6102c03c806f0416047486a8cf1004a33bc0148cf3050e3e9c618825702920a32105c06d19fa026c00b8cfb081600a40378cf3004a33bc1438fa71862095c0488079042a1fb410583b4842b33cc0128cef050e02440368cfd01363e9c61880610052340c8468691002e33ec2058257048e01e42b38ee12446022467c8cff007e11e47ba8ce702ca0aa4675420b805233cc0128cef050e3e9c61882570122001c03c8ef90576) (ReplayFast.packedGroup 6 0x2bd4518822515fa0de42ae870f0dca435c57c85a78a2e31d22d1c5a7011116862d08a31061e27c459f83111221168657f8b0315ee2bd457e8b150aab0de429685a10b46385c2aa4ba79c12425a5d2c4b717991e2e112878a96831e5c8858b410c0e105c20a83e9238e2f742c64b79878e41d25a0c79721fa16bc2d886150c26163c8f681dd05363f9a59fc7971daa442c88c85b10b5e18548f682671f4a184a3d3c5470f4d2cf64d7862696770c0c4b449af860a0c0c4ed462793e20c3c51842eb8c4e170c1758ed5135e297e1818ba4935f170c76a87cd92220c44518462797920bac313918105d6189c1818a5f060e0c0c18282eb083e276c47680b31a1a2982313cb0315f6107c518830f062227c448880b31a1a2bf2175c6270f9a1e5c2ef85c321fa185463a832f0e6a087480f854f09fa41fc175882921061dc439f47cd8f9a2e9a10ec29b043a1ab490947cd977e42441bc8b3916761f3459e8b248f9b0de43e6855d135e08945324b3d8e1e1b94181818d1f712cee57d8b01083e1f3438786e5088228c4092885e8e6b164439a858e8c4f189c5bc4b398f2e44bc88a81dd0bce151c83a867b24623b9435683db21aa33543d382db00423dbc7f246278c4e1dd42c485e70a8e44bc83a911523de3b9419780331c29189e3138b39167a0e2c1bc8b3b0bce151c83a91151dca1ab460a82da96772cf45f38b41167e17342968b3a97cf0c043134bdd8b6a185259ecb3d0c4f2bfc57b8afb16060de45228af70eea2c543138aae97a71e5c24491c8886b00bc21a4bcd9c12333a356c5b70d5a184a4afc95f0dc52f2657b830314b52e9e5d38af4977f2ce457b4ba786022cda59cc30116712cf61808b3c96f32bd41818a5896c72bfc1818a6296b72d8c5ad8b7897331e5c21891eb00692e3e2af85c0971317045bac797200d2dbe1bc8b388e6b15348f7472d8e6a1cb25b6c4f307a642742768ed70866061a5b5ce7703650b7e1c082de96d3042c0ab4b659ffe055a1bdc35106f52d667538e65163b15a47574a89894648aa541ce5319c609547394a1584a62f724ffcd6b18a209546b149bf89e242ba4dad0991af926c6634825318cd26b60b781691a7526ae061922102e2059c6da825318d1268e12a8db88ccb19946ee499781660a0205dc0bb0105257e29e910092b347646ea493d889a2bc249dc5e10c0524e612c8cac91f719946ed48e183ee4572464c4251d99156629e8558917b13e422c48af847a389244fc335246522768e39068912b257c50a4781912a1e0244bc09f1845225668c81990326343a3c9ca910f262a4a07cc0f90699224e18189f49113184c19e4801860629720a5c80102951ab6271841106d1117e230845f1d191996332846508be3ad2332ceb708c23ae2193c1c1064e0bf43568665030110c6219843100692006202924a8ff707146a340db8b0a036a2acc70d0d921c542ac83c104aa15ba3fcc3f721091fde02a82368fdf0c1c18188fa8fdb190c8db873c8fbb48bc63d81b918c5153e2a787c384d2163a3d7cec70b1d1e665ac8b8106ee2e223c9caa30a122a223b6ce8b179d1d96281850116d51c063808ef08ec70c441878fac8ec3346c0004755942e46e239dc73b03551cfe0d581b309ea46b239ec03b01da05ac040473ba29e005a39ac45b10fe2dd425288888e5b21fc4548b6909762eba395c45d08be37621c2c53d1e6d0a4e1c285bb21410636149818d20f229f2149c83b108a12b441f40db8b0e036a0c6c4bb0962296a08dc18d0316334408d803101be0ebc24a40db8bc6108c2618ec105263cfc78280db070246f2392c1d7031518963fa8f870c491c7e2578f208e3b31540b48d3e8e37059c62347039192227c49e812115091c061f791648df7009414e856c81a7034c50b86fa8dfb01742b18ff08df717c47b688e08ddb039c881406f80de225409388428d671bb435988368ddb04840918a348d8b1b14457812302422a0a362c89d1032049c42546b38d662454092880a8d67049c09088628527178c7828490851f0a4c1478e5483fb07f427746b186421752357ca8b06062c7234bcba917911a2e24d8dc8841706dc105468383723f72340c5c71aa119fe0e881fe8b3703742cd465b87fa324218ec26d0639195627b8d428c93039c906464588ba4532321c19323b5068e27887dc81af068c06b451f8bd2147a30ec0f7179918360808fec8b3f0acc8c8459b865e41ba2ccc1632341152e158854a8b2b0d6c1b284568b17102c7c5457d96ca2dbc2828b6c8af703d4842457780b23caa2bac133026e016c85d4573837e4862138c271243515b62db87648393072430591088aaf0a74127452d86f212bc859451b897a30d479d451398b217ea288d0df1d85143e26180db1e7d13862ee839f0a7a08f42b7448983ee0d32233c5db0f5d114679b83751f790f362e784af1e290ed620680cb0a550ea6279901e874b13942484367a41640f4229436180fe0f121acc4b31ef90d5e29e856c84531984376404384a6081413a80eb008608a2192c31f01c614746f7431f8a36184a177d06d07ae038c28c818285db17ac174923705d90bae303882905010b86449905d16be225c2548b8e85bf13dc22841f3889a07ca139c05b1929079e0f382731a0d0b66845875485af0ad482c42d18922042c89642cd9c1e36ec0b28ca48583)) (q (ReplayFast.packedGroup 6 0x34ec0ca8d4c8c4f31e431380349a7b0e5484f4d3b9ab20ee46ad4d358a8e1a02626cc4d04a6313a690c0df1ec9347601883908e7f1cfc1a54d1b89f213ec1c54a3d8f02095451e4d19a40a469243fcf4b068d1cb643f872c91531d941a2487f90fe22a268ac5231a2933ee73281691b751ffe3ff8cfa995332ac1db8ca89a2b15f47564939a1a60d2a3abc9390eae454c65049399cb624e471b4d1180b60e42687ce531d1e096467149b59a1e095c4da4d0f9ae605846e04d0787d244da682c3f107152d9e5b38cac993b39f473d83b9196d2ebe1118c9c96ef3a1c12b8b679cde0ee47384765819a03740fc457d96ce15f43b28b7691532ebc25d84a111512ebe45a84a9175d340e7c18c749a0347dc904861699f733ec74f49839306050c4dc4cff81c23e6267ec19b07c933ee66383b91d4d32d665a8c8e968f2f7450b87f094d307545344b45968a0de45a34cf9897214e47888eca8b47131473242b78b460ada67bc08d19492dbe1ba8b6e95d30c0c5714a4d95d2293267ac27f2382038a5fac08d050120367ed808d011e40da325c64b04991d464068750977b412412749d9875616224abc2571cf121d64ab8de904462762407c87b101e23b2255c4ab1af621d45a74b1181c22c424edc53f13b51556257855484e3039c1384447888e2ef233fc0fd0cfd1956213865497930694225813680870a1c021450f80c23dd20e0c5e30a1d05f60e0817c962303545e4460d80761832177c42b05dd05060de8140924703c492d41f181e207c2035c0fd00d512ae491881503d6252a24ec4ab093a2fd2255c86309562c425bec37706ea2b0c446814316f90e4e02d839299e70ddc1ba888c99e30ddc1ba8b0699df12e425f92349127224c4ef83051469224e187889292ab2554576830314a1337666e88d7060a23a2676c311119d33ae1888da6887f049c21f4ccf8622333c46c4ce983ca14e2444c40d11112b862e785d115a11db6570876c99cf14848094bad953a12bc53f4ad39a6a294a18cc30306122bba18bc319062d1226244889c947b35246888d151bd514ae6de852a91831734569485b824a216a01bc0370a062eb23fbc7f711820c3c4614a2f945e4922500cfab140110b6018842d225927ee0fa834b03ba076424949e793f628f418289e693df27bc18e8e3b13b1072620381c899bb0c4c4ebc30713ad333e1878de095a7173c2e88ad295ff0c0c58049fd95fe09ea4f4c9fd13d132be07b8da282ef17cc0bb4c9583ea0d2a4fdc303061e27ea648c10b0d25322606e8f0c826b45e409a41b380aa01640d94c85866a259263dc96506670ccc89e4c59a2de41aa4f4c9e9060a28fa4fec30f060627f24c7c303131d2ef60888af0976317142a08c1696633d842c74a4b94960c0451b4b2595ce292a581d20703c607a44594aff9b4609f257dcf011f152abe2808bd093b7150c3804965882e1054071492b862224aa4aac301061228f211ac033004208d2455c02505791db63b68bbc90032004181830f12a920064b2830512a51fde183831312a91d262e385c08a571d245cb44ef8a56075c27747cd84f61fdc13e4453a452114a12fc5cb04bd128e2518bb1097a22aa251c4a3221d1d1e1818b268e83077407143cd8a0a0f32358caa90d570c0c598459f8b3e30ca313c42d0a91175e0bb9182891b073c7a781f882ef05dc62c830702ee1f3217fd2091ba905de91d817684bf140c78a41779c822abc63d8f2d0e5e3b3c24683211606470c59284f51e5a1cbc76783211606470c59285d709fe0abc39886ab0c4e42f48c28177060a0c0c17f89db04be446489891368c4f2c0c3588800891b29145578c7b1e5a1cbc76785d103aa2bfc57b8afd091a0d2c18a87410e8e470c27f8af915f613d485e8f390aaa2bd488c8626891b2bf457b8f2d0e721c140ef8fb1216e13fc2828afb15f213d485e842b091a461263dc1d516092d9e2be85030a122d9a246c4cf0f96124c24683ab072915fe2bf907498c709f410887f6843b087430a4a5f88421e2a0eacc6303aa48ec52f4c638f9a48ec0ea4aaf943a1cd61818aae843b087439a4c5994be24422bad2270ae931560e6815a98a336d46288e0b02d23682628cdb519093126300834c986b371c6d9825918d930c600f826a90bf217c181883a96d72dac0d84c2388ae466c45e4b3b83b212524c5cb3b131524b6188892c901f21ec407489d8a3e227244bc89706220c4c4ed489791da0c3c46e47978f2e225a218c797086115de3cb85768eab1e5c3aa40d38f2e034a177c79705dd0c963cb8324820b1e5c08245498f2e152244ec797113930563cb8f8497cf1e5c8664b9b8f2e2e6a5eec797212514a63cb8528979b1e5c8e34bc98f2e479a1aec79706b904be3cb812e942f1e5c50b4a678f2e43524d7c79720fd038e3cb80e2806b1e5c01a492f8f2e3b22470c92f0622299a43dc127024620ea2d0c54d20c90bae1bc887a83ab238417591f30b42297c0ea8b3f135d2efe14d861483ab0754470ca5f0b4115fe77b857e83ab291417584f503aa10ac2f48517225e449c8a5818302aa44920eac2eb0b4201a426284f50716181c60f830303a906b63cb84f521fa181c2d785b1063e1854309858d238e139c0fb81ad11c242e40d749af935e1682581c30314c127c616991f68b430bac2d083a90b42262c1758af715fe) (ReplayFast.packedGroup 6 0x48ec5878303165a155458b44c984720f34195c3110606247a177c239079a237c355423b8606263211cc911247608ec1e68911047217cc3a382ef06562c1c257825f097b0c0c584432b9f661cc415b830310c612f458942ef84f6099c8e0910b0f4a0bbc2d88069099247b460c80e305f20cac64a4747879a08e48b38fb30e620adc8c94239922248ec11d8281011a24441e6910b11be17cc517874704be08e448983031641244e17787a509922f946088259180124461e688df096e3ecc39c87050e6e1b2439886d70e160c441818be9122614b448842b78e160ada47ec3030622244a47cc31117e512de181831112350f3647c83cd11be2aa453b923b150a0de442684b70a2523e61e6851b91fa0c1c52143cd8476254c28d910b247623e45358a71079a12bc53682ef04be29ba47cc9530a3648ec7d987390e0a1cdc36487310dae1c2c2e588f90aaa14b452d48f994fa32ec42248f3947e0c1c47c451b92b648b45f4851b11e6201c25ec4bd04bd146e1838a390a06146c41b495b91de2f842aa8be891df23bc1838a3292a7256c2e3905b12a5256e46f8a731f661cdc3648a7f175a25d44238a6306c30dcc1b0495391be23da11dca01047648ec3b1452d870a256a11dcfb30e622dfc46f823b061e254c1878fb30e621c2c18182250aba27d41bc89f284773ecc398870b0b96277411d896b0a5a25b211dcfb30e620c143859113146a0de411d49dd8b9627744ef8ba7096e20b25bfc8df13cd257618783051485256e25c853106ea140c28283e11efe0efa296c52d06f222542ae49538e16256c4a9895d056f0de415b4b4799320ee472349f785f20d1a4f2ccff083125464a883111551278e5bf8b8692d317cc2c444ed849e0a741a340a3813e028c276404b809627ba46fc8df0be602e2496c301148d23c6817919d17620e22471c4cd2175237e02588ea91bb1704356c6ad0b1923360708f4091971c844fe8c9e915f076c899438987120e0c5a3469389f200740988b6a8c4f189c01a85bf075612521afd1770d260b9a025d19d1a8e012c03bc4f12161012e2f98b35009601dc2c088ae80ef01dc1af48afa33a3d1c2f984cf0a822cc42f980b9178d0d7e2a0919d0b8a0a042bd8057069a0d2c6d282cb05aa0d7a44bc32d068d1516589812510cd0bbe8e082ef04ce09ea259c30313ed012e03b804a847727741828a32814b278c1828a388017002c4f24077a33a17143d28d46809722bc03b854504760a0402580a50b0212cc46740a58622029211dc8af00ee23c2052c8af00ee15144b680a511e101de11d88af00ee16042a2824d0be6225c140804b062235344624897847601dc667423b80ee258c457854504760296140804b112d01de2e888af0a8a01dc09485f50e621b5c66e8281014a012c44b896b233225a244bc581096709342f98d4c825317cc5974077915e17442c08545049a23ac19f84b30bea1cc439c86d70dbe1c141888077119a234446583730f22110c29c853107ca0c3c094902280ef0cfc44b830f0622237447188df06e601da44bc281011a1e8c7798756896712cc257892c80ef0c3c03b889693ab0c4448143138626275267ccd1f10152c1e1818b06943720dc183880691ff0c4418188fe91b3239c1838a1a847737844ea40778bf61ce438287370d921cc436b8cf90a620f141f281bd00ee01fc188823a915f236445785f3050209ec04692051a9b0be43d148d991b235346acc303118d353618888d893af0c4446848d99aea25cc916897104be2a244bd88d912dd239625c8a26915f353445748d9a33a235e84f9251235122be44b8d5b11d61fdc46b8d590bf61cbc351858119f2077c188834b11b2239418a88ae91af275c46b4d5b861e33726acc31111c535467248cc704b239fa3b1c76319b933ae07c8fda91e333ac47848059aa20c4418788049aa320b418988069a9b225c25c8d4d11c60c3c47a4d4d86260c444f246ed9f7e1bb26a4c42f0bd245a46c64d479db6427a689c4b31f7132ee25b8ba6995710d410c44dd89ba16425e3c7570fed2f0e0658f68976f3b34668848e93fb1c846558253197515fe2a3857e927f0cbc88a4935819a0a6c4fe83f504f9179e2f39075225e185420883310a4924ce49f8933084224d256ed1f702b607341a5493f883e107449f4ad5976e2b542ec8adc976f176c2ee8bb6977f16442c685b5177e249a5adcb5316b5249e4938614974308043094b8b9a26483c00042c18582185230bd04d0c2d253e2c785910a9a0f6a30bcf5b0c2d041601a81050216123a493d0470c2522d63b08d60805b00b41c891be89bb1374309421d8bd2494410e861290f322d443c81eb129d21e643c88b5124d094607082509033079c0b08c3c83d307a440c42eb90fa0bac4424b8382b200a2218d111086213aa3f5cc8b1786387a34bd1410fd500de01b869696a72d4c5d0837306ee2e2a5a9c37506ee2e0a45ac1e503c62d4a0f4c8b503d221e25e1c3b91c410f6601884f107b207f25ddcb0310ed2ea67dd8bc2972f0f442c944a7894e13aa01bc037178e14045dc4697806e2f42064cba901921a5c2808bba970f2e5c1b98b8696ff0dd41bb8b7e937726f428189ba9a430fbc1d788839a42123a440c8811116140c441481b8642206a51eca3d0fcd350e1de87e69a7f08f440b4d3b992e1f9c1dc8d130002))))) (q (q (q (ReplayFast.packedGroup 6 0x3940658e670a5e101c0de8f6721c606440ca84d1176e37e2219ce0f194a0b340b58f651ad909a619b8a66830b061421991fa81630a0413d80b104d1076e0ed8fc8972f00c435d89bf07b52e1e467896d0242209a534ca6917752dfe0b086ec96c3285c7844b338b0e02e2494c92916652aae20b889c92530c0c55548fb81da3d9a476c563071521ee2458493085e4012407c80f11da21ec52d480f901e24a4090887c8e431c843ab46658cca23ea5a3c4e723dd18fe31f830f0fc92ce61a983df023a2cb687880a8916b10343a04819893e1264422476190321d8445a4b17803e487204cc09920952c3e2688522874f41041d38ea30ad2397a584c34b03ee038a583c0cf082e0f6a581c4f903812bfe0fd8d568707108c26185e321362e441c18d2105a12be617888968f07087c11c45a98b521e0a2bfc67b240a15fa52eca5d06062be256bcc39187e094c61d422d845e08b401a482190420c0c40f48e3a27625e21f6c3ed0ac6150456b86150bbe186420885eb11c60bd47c5834a91c718542ef91a5222a17ac763861920d246ac2928f8b11c61314034815b1b550fb62a086190b8a15941f6860695af3ea47a3856494cb2bfc5324ad381ea368a53ec581072929de033809b07fa3e4a536c5c10ac21dc20f1c0f104ea40040f182a28087081402182532489280e44a81eb10ea37a45288221140529ae71e808a94d3481c48881e516a1298e7ed808b019600740aa4a4384a632e2520ce851cd6095c6664a3f88f2056251ac5df174127f666289cd9992134c641476d978a2b5c11e89cc8e571cac3b68bb493e726f405c8232937b161c11944878a7a15ba23fc47f090e0842241c48308fa08423dfd021219d0cde06680cb066d1dce39886f309a910d621a82108e571db45d4445f9d1e117c6e7845d1b951c8639587210ee6094c4fe846118d11dce64f846118cd1c86390825904ae1dca38dc16f0f7e05a469c4599a346342438d859902da319238dcd090e36312a4d5ce531d1e094c73949a3893e12944de472b93e611846d889a318d519963958664930f26ac3ab497f92fe261a517c15920ce007401887ee94032f0c8c448ad9a7e202238ec8ad0e3a05bc0b18c6e84f3481413c49f9803a34724facdbf07b524be497845493e727f471f49eb8aae1bc24f2cd3118820ee469749df80c2019c66149dd9cb205941dc8dd293772d1c722432d8bd60cb41af9126894f13d425345118b6e14424cdce610806399a2cfcb8b00320edc64b40d382a2167c069824a929701e48a2491d8a063c947904913a16e3c8c790459f8be2167a271c21f23390cd62e285eb0c2a4694309909f066a484c20884e30a4923de02e803491a7092c21a82bc915717bc47b488f91a60c1c4cd455998521564371482d9376271240ec5e50b8622ac173476180021d8413a8d769007200c188881e844f089c40e82251059167e15991ba804b054c0e88025215114462dd85bf0b3d11661bb8a6a870f12d43c842df86ea14441c2412f85be04bc1c3813108b11fbe814838f08a91c063f78a410622247214cc29913d60c145204299861e0a622a6c54d0e011e662a8879906f2223a113c227212923de6e1810b18651e9e83a8ef70f4d21d62a8887484d309a4051469381621a4a1e8c37706ea2d0a016c01b00590e0627b891307020f4413b83f891cb02bc4728551016613ec4cb923b131a1dc447b490d84ce446247bd0d916d50c6618c8ad291cb00344f740a389ea452c05141ad899e2cd460c400d801a417c0d6400d91ee02bc0d684fb0be623940fa81f7221a0be40068347065e2e6a47fc51b0aed23de05781ad1e3223644a5833d03ea23967e1834c91b317cc4fb43498be60d223f9c8f71849146e0198c428657087c69341ad815e17cc2a881ad06551326198832f179a2e6c2da91ec865702bc2f989f709922792192c233047102be05788ea82ef0cac28d40af91fe1d8c19280af0ba22362057c17711ca15442fb87310dbe02bc188830313ba0752057c7310e1602bc1b7855d044a0bba0bbc17706550f4e188890c864b277c2a88be917c212bc289837703a902be27983d31e3e1fcc83b85af0b6202bc2c982670649277e0bb851a91ff417c47244d5a3aa13520bbc8e520be26342a888ff02ed277648b895b122923fe7d9873111fe0c0c5f08129224123fe2e588ff06221acc5f08a1b1e7a28e247fc5cb11d2245c67c891491b323fc46c498d9e3e16c485548e58aa223924adc3771a2523964ad88e511f9256e47788e592b60c444c68953043e29a41ba855d0e1a1cdc2fb85fb0ba223924adc953043e277447f85d112b5277647385d112a6087c4adc95b0bed26364a9821f1f66256e398870b0aba0dd40bb46ad8b761ab24a9c23911d5252e14d858e923f23e450d491b908e0c4440a489992960c4454e488f86ea2d82442c88f11320dcc44242eb99e60baa005c9f9001510c627a8430922715345cb42df884e0b7a0e4c2970391244619f8b028147028c5cc46b383221aca037c19100dd15d6278857521691dfe211877e91ef0ee460f474785f22f4a355c5b722dd13260fb919e8473237c11c84c90be606b60d68b390b1112de25b88f6899308e43ba876311be08e413d9205050203dc81289690a8e33521e6d12f0b110bbe1888d58855b0aac156897c847308e417783cd0992) (q (ReplayFast.packedGroup 6 0x6bc21b819103b2397406e8e61037a03b4030807114ba118c0c081f106a200fc0ec8e5d01be025c0de80ed00c201c410783a70746042431787a3010904261078e33040600cc1a88e5d012e077c35b861f06f60dfc08483dd0aa60f6c3938e631cae0d145a6413580e2445c72f899b1cc2042c603845b08e211ec09a8d2500a62e22067c13900e2077c0b88e6504e6004c0b58d6d059a042c603815708e246340678d25013a014c2a48bdd16ba33842c440cf9bf2266c7308e67037a03b40ca80390216055c22d809700c202ac49e821b1cbe410459c8f91019e398a09cc07103be05c473282731336399c0de816b1ada0b3408580ed03a604f4692925d2366116c730810b007204e4731893d0436397c8ee83df0d7d04e604a91b308b6074c0858061015624f410d8e5f20823e44067cf9305063052009c07103be05c473282731cce06f40b58d6d059a042c07680610156301c2dc85bd0026349404a8039019e0aec16e82b1127a397c10d82351cc2266c13081391bf2005c83581d3236630548c241399cce06f407681950271098606e828316ca3e4c22d8f91208104e672e80391cce018409c826103033954147818084c30254135826d1cd2029c14b8678846b11e48d98df9032a2ce411a421b821624f472f803900e2445c23c8ef71db246cc73180791bf2064459c40cf8026349403881df02e239941398e67037a05ac6b682cd021603b47e091f9147e116c730899b019e04e615081359cba025403083a72081004e2de85b900e2077c0b88e6504e6399c0de816b1ada0b3408580ed00c202ac6038053086607640e98df9027247e451f8013016e3c1c09a90a1089a338488b85d68027266c730845b012e3974029809d0322004c10d8035069e101c055911707e641f2009ce61012e395414789a924b2193400980111f221a3413083a104da283c88b413983a637e404b81d91cba0374029809d1cce06f408582bb0562285c0a9813302720d3c0c88431089a07c472a828f05fa060458c84d31cc60d8c730899b222e188a0c0c2fd012e141c17e809703020c9c334850c83e339740ef826b04da09dc72b83450f460d040f889a10a02267a219c053013a16f42dc8273059a042c603843316ca0b745b0845b08f2397409e8139069e39844cd8df9089a025c88b840787420e9e7c88f93052e39a21cdcf4719490e3e603860683c307841be42739c1e09cc65242a39bf2134400b8dba854324f472f42359dee398a0f1cf471cbd02ae0558e6883c315440ea40cf927a445a055c0fb194a03dc692803901fa383c07280ab03c239940f18e67019e445c11a808304e70b340b58475192235b211ac0cf1cc210140f18e671cae0a2c07d8ca500c203dc692809501fa383c072862d046a1c1c0db8df8819f078473281e31cce02ac72f8e57051603dc69280cf019611cc86283ad21de3bdc1da8567069e1344731860908020f7c1e4859d0da5078e0f08e650156395c14580fb194a018407b8d250072025407e8e0f01ca032c20381bd12423f143838f910c6218ec3368273222e0a8c28781e31ada06643f282a103d9078e07e8e0f037a03dc692809501f6329420380e51cae0a2c0f08e650156397c03089210c62032c7c88273222e0a8c0f180c7180e01641c78dbb074e116c23784770732084407f803506c60e6a1d3ced91dee0e6e731907304da3d221c7c0cf01964182151c0fb01fa033c0659061059909ce6528e0f0c920b340b58d6d16d2116c23c83a71cc107860558e5f1cae0a2c07d8ca500c203dc6928039012a03f470780e5077a098c31681e11cce101c0de870683c3039407d80f71a4a03f470780ab1cbe329401c83bd04c60784317863b1cae033411a8df9032a09c40538e5504da439211ac62f0c7618b40558e5f1cae0a2c07d8ca500c203dc6928039012a03f470780e5046a248c3838e5d037236ec089827307be398c273801684e702a40c890e6846b039407d80f71a4a03f470780ab1cbe0784317863b019e031c6038405080239847318363226a139c1ee87e317860e5477f8d6d08fa15c48bc857683c318d434c862f0c7618c472b828b194a01843d18e330a6e1fd480082751ada0f7c0c881950546398c6fc81e1021a24841cd84071ccd02ae72b828b01f6329403080f71a4a00e404a80fd1c1e039460384831cc210140558e650776098c316862f0c6a248c383863b0d3239740de81b70372399c6fc8dbb046a38cc800827503c21e8c15142358226031c82691b30be20b7423f8be68157120c73084051cae0a2c07d8ca500c203dc692809501fa383c072838f1f8a18ec0f1805d0072158c139823504da02ac3f283dd1ada113447641e3812a329403087070d223f1431d80391cae1e8c71981e30a1d0e3e07e8e0f037a06dc0dc8e67048737e41218dba84e70e3c13983dd0fc635b2241ce57051603ec65280f71a4a00e404a80fd1c1e039406780c7180e0d6c3948eff08b6120c3cf847908de399c6dd82cd080e06f428783990f4603fc10888f689071ca422d80cf06b63bfc7708e57051603ec65280f71a4a00e404a80fd1c1e301c73281711732418c6dd84830802398c1f38edb168e13446fc8fd10b0206846b644838372116c1ad80e5018e143c1cc87a301fe120c47b4b9981f6329407e8e0f1cca05c422d8e570516018407b8d25012a) (ReplayFast.packedGroup 6 0x397c0c78d25008203a40f1839b00c202720f1c04d1ada063c692819901d2002472f80111cba0a5c0dd80931cca399c0da8e630136078c652806107763e4c730860d20c636ea0f1c00903c5063e0048e5f012639940c78cf701560eec730823587e640920c7c0111cba0a5c0dd80931cca06d4731809b009a35b40468ca500c200ec076809d9ea6098a004c0111cba0a5c0dd80931cca06d4731809b009a35b4009843b007e329404e8009029f03440a2c3df0f2902760da8e630136024c73280111cba06ec14b803f194a01346b6808d1a4a03a41ef8099a4863f1201fc061077a03b47a9803e8023024c7328e67036a398c05581dd081a299c72a80111cbe0d4c04e8ca500c20ef4076803f0c5a18c435a8e6901321dac0db81b90545027673480111cce0774055840d14ce06d47318e551cbe02ac72b8fa91c66432434786d5031e0f7420c40118736399c0ee80ab081a299c72a80931cca06d4731809b009a35b400980ed00220eec7308e690e52418c148845b131236ea008c04d1ada00ec73381dd015610345338e5501263994131862f0c760044692819904e2395a008c62f0ca218b4344804d1ada00ec0ee80ab081a299c72a8013013a283c30e88b504da06447348283029e09940088f628127024c73381b51cc60a3c73083fd00ce026c0268d6d0156103420c83dd0222445c1218e571cd203c414582a71f89044673380a9881a02ac20c83f1071d024e733804d1ada004c05580a90126329401d80ed010618bc31d840d08320f741f981108127024c054c0a9025703a40768cf71a4902a620681b51cc60a3c73083fd06aa08d472f82a10cde195c0268d6d00ce026c00980ab04863f1414188af1b7604040a280a9013a038c45a81d71cba37e418d8fa0815302ac11a840d002601346b68e5f008e06d4731828f1cc20ff41aa82a10c5e020c65280670136090c7e28283115e36ec20c83dd1a4a0fe40cc812b09f61df40544243836e06e412142a78c761f8c06842a18d6e1b3c0268d6d008e06d473180ab081a10641ee83c906fa13442a881d50a4508d61478e61036a398c0268d6d08b611d48ee82351b750a3e055804d01810a362778522818311cc2098419075a431406084f30b2a09ce2c284c484c3004c3a742359dfa057a10dc097036e064c47d41f18cba119432f86c7208106fe08987d0836b02ac2048419180e3ac20bec04d1ada00ec00984090816398c73083bb08ba3fcc04140a980c601346b68041002602ac054901102fa0a0c3a08e5c8183431420980c10a49068e0268d6d0026116c23c8e2d1b7506566528e330026395c3d19122830702540268d6d002602ac08081c70d82469c14186570f2e18ec3f18e0e828f186c668412b809a35b40cc8041002602ac6dd8101037204ac22d81470ca604b40c183dd0fc61b3431c84990d6a350432d8e031cc1060e6dd812b027702ac09d4147825601346b680ab0c7a1f8c1ee813ba04a46248e9412b809a35b408081990082004c0af86571df6194431f812a82231f8c692403f807e098a087ce690516395a086c28301c5013609d8147021e131c22d810d1cbe02ac0268ca5007e04440098c07032a39840c1862d0d7a41048ee83fb1cc63ac420c41838026060a0cac04d104a16142c387a30a36415209dc14701560134088810d222e161468b90548223043c0a384ce821f39940a38b3521f639940a382e0821b04340a38af0821b043c730814700260444085810d1e1636ec6fc81bf0276116c2b98f811df619c40d18e650922178c59781b5194a3e5c70783f31a4a0654074874a836b18cc00983bb0c920fcc69241a38276051c4fc84cf180e178c09ec55f22f104ee0a3810b1b76043c730805b0276131c732413b8156118452e83bb0279043e02d8147180e3fc40d1813b021e34f429f8c7922f2178403485a28347051c02d835b071a301c76a4147802602ac82f81b51cbe07c47318353204a10648c48e670346051c0479117043615f463a84cc8437147c44041479cce398421b80131cca0edc22e814714ba1dfc70742038026148c4508e6683e3417c0559136836b113c1c741af9c66004c6528e570f46069e13a86ec8307020c06bc0ef1cad004e05580131c1e033c65280d71cca33ec0b781cd1ada474480485f103fe3cbc59a84231622417c7c540d78026383c05580d703f2301c0678ca5039a36ec0b08d6d1792181a0c0c6390d6a0f2a06bc19101ae34940678ca50072039c03080950026383c7348e570516060405386390c821a64153833f1f3619fc0da8df31ccd0606136827513e638ca06bc0131c1e035c0d3838e81af004c70780ab03f2023465280610c3a397c0098e0f036a072c0e881cf039a37e47338e5d1b76025c0b08d6d01ae395c1ee83eb01de0a24731835307fe191c08e40938156024a09ecee7194904e687f88fe826b042c49e4013802604260678ca481a3023469240cf81563f6a009c1df00e205ac0b882cd1ada39940858013019e11e451f81571156037c1d940cf802601c40ef81711cca09cc733816b1ada0b3408580ed1cc204e46fc80cf01a204dc21b844d0e9a397c88b803f06a204cc03c80531a4a065459c828d1cc60f748cb40d183b2034473381bd021603b4038893d1cbe445c09a815905da0aec5fb82e9030617242f284cb1bf2266c73381df0896))) (q (q (ReplayFast.packedGroup 6 0x24a40a4806d1b0d004e1818ab68013033c6528011036a398c04d804d1ada004c00b8e5f0012116c0118e6707fe00ec1de8e6508f236ec08081c7021e035c360403b8046399c004804d1ada033c6528011002600ec0d18efb0c6600fa01dc009002e397c0268d6d00263994852843b10f9008e00480171cbe033c6528011009a35b4009847308fa399422a843b077a21f2004c0110012383c02680ab00ce0eb41b280830076399c0e880c1004607e2041c01100ce0eb41b283b3002e397c0678ca50012383c02683bd1cca162c06c82728077004403383ad0042033c65280091c1e004c603803b0c9234943dc8606807729740da8e6307fe020c00b8e5f06a601346b680cf194a00ec009862d0c5e1ad435b837d0792154428481d51115020e00880ab0429019e2058010802f00440a78011015640940558011046a3494394840b0012383c02683dd00ce36ec82780170dfa033c0d740678156004411a8d25081606d47318e69080204440678ca501ce01346b6803b0026071c0c191a71bf2195c0cb8a0a802f41c47c540119f4e301c6528017222e38ac60380091c1e00446528017222e3f646928191247623b40ca4017809a35b400b81b51cc6398400991dd0d8e18dc01fc0d7133900460048e0f0022073405581f8802f00247078011039a02ac0fc845b0012383c00881cd0fa206fc08b815b0012383c055801703fd008e732804d17220b8200bc32d094e080a008cfa7002e01346b680111b7604040da8e631cc20d541fe80130152399c32e823f0cad005e0268d6d194a00ec0088dbb020206d47318e6106aa0ff40048e0f0026397c88b81f10046399c22d81d11dde3f24268865b0da21ae40f04011809a35b46dd8101036a398c73083fd002602ac1ee80111cbe0f7c6928017222e07c48c48e668047011c82086c30d8e3bec31b80bb234d005e00486591c1d00466dd83dd1cc2005c69280091c1e0044073804d1ada04040da8e6307fa026c00980ab231204ec73381c7021e1b0200bc0091c1e301c7ec861c802301446524009807e005c72f8009037a06d4731804d1ada004c0498011010634941ef87e3004618f431d85011f02019c0af8e611b76102c0d181d32071020e00b80991cc2020c04691168107043c0268d6d002e397c0238009037a06d47318013025629dc31880828023004408781b51cc6005c72f8353009a35b4023800907fe06f4009809d1a4a0264730812b14ee019c31886cf07920dcc041c083021102660558c07013102761a983df0fc643c41e44099a01e4092033c10f036a398c00483ff037a026c033812b1f89024e00881b51cc6005c72f8353001201346b68df909a6190c33586d5023a0f7c1b98d25041633da008c04d1ada005c72f8047001206d47318013002237e4081819309a60274096402387be1b32008c0171cbe06d4731804d1ada004c00880df03a646ac6dd8101028a349404c804d1ada040403183dd021e06d473180171cbe0d4c00483ff037a13fc04d80130d823f1422d84650d9e39841e48ed9076614042848655225e2e72008c03f021e01346b680171cbe011c0da8e6300120ffc0de809b0026008c00880931a4a026405b8ca500c23e4c3188f810106445c20581a304e60eca05bc09301a102660768cf68127043c00b8e5f036a398c00483ff037a026c0268d6d01d206641ef82610131004672f81b51cc601346b68013015626fc464818901b2007407f80b70021008e04f8017009a008c0498e812449008e0c8803f021e01346b680171cbe011c0da8e6300120ffc0de809b002602ac652806101da143c0118f93222e3e040d190251db245cc7a487a28127005c72f81b51cc6004c0498415011a34941ef888c8127005c0da80ab083213ec04683f8807f043c0da8e63002e397c00483ff037a077c04d804d1ada02ac6038e65087600fc65280bd1bf2027c06284d10126074c66888bd021a0edc730840b01c641248078146821b0024732852f16bd0316732810d0dde01346b681b51cc6002400b8e5f017a37e404d83ff037a043c01f8ca5087614bc1a980130156024c0be814109821be41db86cf018905f60e984ff036a301c22d845d218e39842058ed907660d948658c59178104360da8e63002e397c00483ff06a602ac35e86b50c8a03161e482151cc102f6081819309a6083404ec6670c85005e00481bd009a35b4009809d002e36ec062815f1f023bec3388633021a02f40f68f47194a06ec39e410d8012005c6dd80c5009a35b408081b51cc60ffc04d80130732395a062c45b08ca063a00bc09d1e8e32940628df9013e074c0868e6503c6134400b410d81da01840da8e6300120ffc0de809b002602ac297817d021a23ea0f1d04f1cc2043c0da8e6306aa3d1c65280ed00c200241ff81bd01363f1436783ce818b3294076804d1ada018404e81b51cc600241ff81bd0136004c26987ed0c8619a433180c50cda07b40ddc29f1cad063e3948e60804706d4731800907fe06f40268d6d002602ac030803b01da020c31686330d7a1ad40118673050607bc071840b1cc20d548ee8501079d053e22d8728813b01346b68191033218746924009836a398c00484011cd1024e0268d6d1cca10ec0da8e63002636ec080814e8023051469240099cd2004472e81bb012639940da8e63013601346b682970012) (ReplayFast.packedGroup 6 0x80e437800f10e20044187882f1f661cc42e5875f040602dc42f88671f6a04aa101c0b300221c2c4318821044a024421c82028417147c44f833301c5003e105800f00221d7c3ad88f905f21222105c7750eb5003e437812b001e21ac432801104de082c431831110161cc436f8ff510c240d442f400f90de0044105800e841b0c2442e420ba476247a007c8650b9e218c24e841d0bf21cc436f843f001e202c430830f105e02cc101cd0d025507fe184875083f312ec25a919483e32e1c0918125118506863ab88cb0776329c5218c9a827b016c03c8133027a06820f7d0fd155507b63b4827883c70dcc7874025839e00920f0c5470a9904be27c812e836b037c0da41d5884a0f620e9c0fd231107464608ad4837f17b431341bb89760d8208dc725023506d60708888811312c40448379220906be9118ea683473b447ed419b85e23cfa0cbc19502f5064e0c9858722d50656181812a832717cc0bd82f90b0202a42c083111666241a0bdca4f029e2a844b9815f144e003417c8a9d0b0202ac54f415f829e2a84527815f032605ec54e4193829e2a840af8a9f0b9a21144b98a61097e01fc2fa87370d0e1b240c983c507860dbc2b484e304b9064e0058a4f108a019c0a78aa114c212fc4b9807f0eea339455180b9099e183c82f8315031f46ac7f4834a82bf16040a7815f149d053e42285850016293c0c78f2f02ce019c0a741678ed23b1c13d414f949e1614530897300fe063c7978a9f144e08f40548167029e2a8c65383210255059e1a18557190e32b40b68167189e3f34634418f94c2125c2c28a9f149e25cc03f8587153a14f42288a71082e170c30086110699053e0958a4f0b0a2a7c4b98a6115f2289c2c38a9d0bbe293c005861516820c545388467029e0e120c2c3010255060e2e2854111b905f62e28eb1213d012e4f98ff5009505ee54f812b17c6377c10f85f302f6265c2a8889482f72a843ba8aa31f661cc43858a71154229841ba87830ab9057e550877515463ecc3988a9d154204ac530815f152626349168a71232a2cbc704415f8dbe0c1c4ad817b11e9051e15a85a0828317ec59e8c71112504ae0a0919502562bf40a38b2b162a17ec39886df14760c4448c8ff516160dcc1c38868828f161c0954141a4762fa2095c86902822cac57e84bf164e04ac51d85fb0e621c2c36f815f09ee2654112855d0b4a2fbc1b7811f184505060958b2715fa21a451d81471476050438786e520be057e8ca8377070d05062ae8377247a4652095c9950282057c595812b164d05060af8b2b15fa2c9c585837514762654112855d0e1e1b2c2c28b2902823cbc178849710d2156c03f919507823cfc1cf8b1a82f748ec8ca415f95fa2c2c51d8b2706ea33bc2fd87310e16051c2ae414f8d461c22095c12b0b0a2ca20a3c2251329051627b90b082830c24575413b844a1c2c861412b95fa2ad411e8a3b22da08943c5841b10d201fc34e825d023e04940908685232a246414291ca823b043c4084117861e0042087c31100210436184801081b70c0c00840c18826184a05ecee906863022008c011108e036c06088470023004405e40c1817a160442288490b0e212c41d88df0b9a047478a84ff0eb6449c3b4881f018220d206dcff5143502f642680db017a043c09d812b022d02f606d883f107a043c2c38847021a212405e8841107630a4096ccd90709043e0878a1a81b704b406d883c825b286c91e810f909602e4081884681b72114426810f01b62a6a087c83b07ba043c423812d0b0e212a096c5cb1f5e14c4281812c8277161c423412da45a210a095c84501b620ec09584f309ee13ec421883f100e140c1bb84d702f620da095c103203e212a06dc83b023a212c2c38847031a044427b90bf01b5047625c8844822f20fc42088190c1224c4422883b0d161ce408b8f2d1095045e2c28f3510910446422810f907a0dd4081884b0aa2043442483850e1e0b7c36d870510820f9458181c1100e13c40cd85351085043642381030b0a212a05ec847107620fc1bc83850e1e1b6c3728705108a063441c80bd0a623ee41e3880709fe4614421401180221d6a081c75b001a1dd44268fb30e62040c421922d131a20fc41e8a1b1c122e543d24103801a1dd44268fb30e721c1408183150f42140c42241038696077c29a884480231544008883d021a211c0878103107d043e91d8a1a8207040c2c28848821b211c42581098eea0032081c53d07ba0de40448709106e040c44b82f1004e212a081c53d106a040c2ed82af0c42107420f88410b4e210a081c8350ace212c006884711be1da4060881e81ff3d2482a40e9996639d412c8e3881cf3a0c7258259199503662028569220d035e4ab8cbe81a325844e98a1904422aa201fc227007d033e17182bc818b048c0908a2081830be404940bd86e633f429c40bb883e1dca05bc425030a42ac6a58b7480231d64008809d8666321489e4011813a212c47288470b0200444248835103e0be4055c23d015313b40044011813a212c47288470b02212441a82f71a7a346440f823d0021027641a87590b0a212440f89eb047a002417980998de2105c20a8bcc812708f400440839996095c741406da39e332a033cfa917e901364b7822313c100fe4198847044220aa01dcc7d1bea095c6fb40239aca35e412c8c52802f)) (q (ReplayFast.packedGroup 6 0x6bc2c381e3022224ec77490fb044a014468a8d871c9242ec3b890d8835f078c088893b21f6262c4108051095212ec4e440a98b0e004c49d90fb16c602a44e58821073e12a40d740a98b0e2d8c009893b1dd243ec79780a915a22b6c42b8ad9073e14142548ea71f063ab2054c0a90025096e1a3834d203e073c49a833c84a30c4448241e38b0e3cbc7748347069a407c68d848c824f2d9c65483bd077639b2087c10f1d7a0eec66b410f876e0ef466f40f987620ecc0198250805311547cb834c8027180c2da893b21f600a4009810f03c603e409341e396e6488c3ff41279f121592087c1e31e5e43ec774893b0222043c0148013024e180c2da8abf14ba096c1908b0084b717543a2869b065615920f1c93b0052004c69e919d1f521ffa093cbb917a22dec25080519b0e488c04787fe8027043c181801312762662009c10f12763cbc009810f032a043c0288225022202443a2893b1dd2049c0f184a5117e043c0288225022202443a281e30baa0c541a341e3821e24ec77490fb1772407c0f18f27006e13d413041e386422c7a093ce490ee204446c380590052180c2db914880a300a4088860312763ba487d8bcb17662f5428280511d5a3bd485d8533173d01465d98bcb094a22e2014c5c3024e161c0148d1707263b5409b40298b0e049c028811112763ba487d8f2f03c63ff40ac8029113622fc4598533114d078e088893b1dd243ec1d481e2824f049c82f8f8b0699078e29180371b11049e91d8f010699043e49d81271e5e28ac774810e824f24ec87d8a8c822324ec7748111024e096c0f1810f955a053c0088505021d078e13181271276170c0a48ed504c6049c49d81e31702049444841e384c6049c49d825b21f63ba42c382e10716078c0928b9f0f323a7a0f1c89b117e22cc0f1888684c7049c49d811f0c0616dc5c888f3023e180c2db812712763ba487d90b5006e2e4412d811104c60484183886c84c725344a388170842043212dc1270c06047c2db893b21f62a3412d8b9317220986188894284b743ec49d8127151a04944534127822224ec87d8f2f024e096c13085870222180c08f85b7127643ec797902908aa1aec7a3815909da0024014823d10410146028834c84c302ac4dc425b8222180c08f85b7127643ec797825b205211542768009047a161c35d8f471706208212dc25b024e0444797893b09da002411e831112d9096e49d8f2f09da098412d81270222047c49d8ee921f63cbc004823d119e42d44838523138e3ab4252880284b7049c0888603023e16dc49d90fb1e5e2e448ca850509da002411e88271306129412d4261824e0444301811f0b6e3ba41308b9101522712130c11112763ba479780ab11a9049e13081271dd204444bd80a9847a24ec79780a884c3044449d8f2f024a02ac4104127886e044430185b512763ba487d8f2f0b860984093814f12de08f42c38a7914ba2a2c1bb82630f5e39bc739838b2156148a131ca79047a2a4478f858f07163b1c7374127824a049c130843721f60b8408890fb04c609942c3894084cb43ec59988a484c724ec7978821047a089400487691c9109860888261024a10dc49d90fb1e5e217c170839f104208f40048ea70aae3e0c6c54261822243ec797814f09321414008814304b70bfc756411184c2180c08f85c9127643ec797858704b6288c5158963143a28a41cf811104c62882088c5870c0616dc87d8f2f2052115408886bb1e8e2e0a12dc587023e180c2db893b21f63cbc12d902908aa1aec0ca8f4702b200a442c885510ae217c16f885084b73cbc12d8265217e2752132c5871e5e096c5648abd12762b2c87d8ac715860b7c8ca425b8b0e180c2e4893b21f63cbc092825b071621542c382611e5e1cd41328ac503c62b62132c49b06ee3a7a12dc127217e2314485890504b624041cf826389360ddc2ac42619dd23cbc51683d31dd2180c08f8f2f145a16dc5c8885b159909762c390bf143a28a416f8a1e84b728a409389088487116c3b483b116ee31dc671846519b508fe1108a10846b08d43ce8cbc846b26b44da42279f4e03f42cc421584461c6c10a81631361088e4ff8c4d04b2095c6af403b807632041298c7e842b1c6c3ce420d84b2391a101c397090d06e621182d0808f32b46698c5d18ee311402381b920f60b2411e8910838341c43df90a4825f18043d1410f82f6043420e8421150248b454b410d894a1ba2083c91f10420434435800f0022089408384970b8642fc3d2923b10c2219c8438862821b080c007810d10c2170c76a891e821b21b408384970256003c42f858710d620e41c282df078e1c3c432810f020e003c2618863025604bc438885f22be219c8c2891e820f04bc438800f0b0a21b42e980110eba161c435885f10420894086885d1e5e213c155823d0f1604ec34286a50e26096c12e82c5058e13841ab828900fa0c8c08385970d8104be095891f001e42fc0078c7509fe161c435885f025e21b443082df10ca4944581886720ae218a097c00f0b0644bc43584ff025e218c860885e825f003c00884f90b06177c2e1875f041a08542618423038219ec87c812e841b1dd41064215801e177c2bf42038b06003a087c7052059003e007886b0172043c405400f923e080c430886f001e21c47d987390e0a1cdc36487310dae1c2c095852d10bd) (ReplayFast.packedGroup 6 0x2d4248405b8b0a3b8202bc98b104242944b681f1096a36441bb858712e900ee0f2814e8003161400040338722015c14040038f960e94249400180063cbc2e1810f0bc6000408f803300763ea402d80c3214a05244078045047a049c16b90548187158c02e824680b700ec07b8da307ea407a022d24f018a240c09288e6807700ec08f85e31e5e011402d8e89214a1fe40658155016b045407f405b808a00cc01d808d0eae3cbc0a4880f00b6493c25a80c51205016e09f85e3002602343ab85c3047a176c02d80c3069605b418a8f5b00220b0c21781150d4a1a9c2e0813b0e2a14ec49b856f0abe0e5c093405b81ea3baa022c5e300760234019811f1e5e02d410a81490022214c11e82ab0bb601143898717027618a449b82c513b642c418a856506960fdc2bd40458bc6047c05a81491e5e00ec0468033042a004442985db055608f4022834b062a0b14352813b126e276c30e8564808b178c01d811f016a052407a858702e2080c49b403b850200cc08f803b008a201410a8fdb0116033461840458b863cbc00985e3006600ec08f804500b600bc00e8031085e03fc135808b1062203c0708757075e1704465854107760edc49b876f175d016e3e590050c2e05547ad80eb01ba032c42f8107242e3f6c2408a3d02d2068201dc0330bc6004c79780d5008a00ec02d811f0bc60074045875701fe20c461e830302de004207fc42f0062007409e90a480771f2c08f810701d60074045875702de00ec61e88db15ad03ae802815501963f6c12d80c2808b16fc08a82b5008a44b206ac11f0bc602d44188d2303ce058c08b40b588463d0c8524033823e004c7978ec7042e09343b4824f003e00bc01980cd01ba038404580b502aa07b43b388310ec2024a000c0031e5e0004763824d0ed2093c00f80cd016a07b43b140b584f602d2000c10f0bc6000c79785c3023a000406a80eb020a44b4248811501fd04162178f2f0026407c02d8829092503ae79785e303463e9c11140d59e5e178c0d18fa70b86088c075817101aa124c24585bf020903562f18f2f034610b40c685630372422c896904d09ca03520dcc5e30ac23cbc21685c3221609f41a5822d053607746a4833c831b3cbc3b881c10696413470890e701a905c62f18f2f1dc621ea06ac59910be035445641058b86178c797801301fe10bc02d40ff94da44b2075c1a30446032c0758155085e045453640eb8196088c24885bf0856108c76680ff044e217c07588ac81ff158c81940eb81fa34ea000c10f0bc6000c79780651dba0002032c079026e0ebc1f7842311050006000921100263cbc02dd0051eb60d2a022d18f02a90006087800300b6429408e8065002604142cc83430e3a088c11a828904ae317462381c5000203d456983a91dc607e40c680bd1256317a000c39518b6315c00080eb008a0f7c07f826d1e0610046304105800604747978011062222b206acb8b1a86006202dc5e31e5e170c293835b01aa037c209805b020a055424784230dfa088a0b4c81b10110416217848f022a2e3c3b7405b962e016c082411d821e000c08e8ee11e8e178c79781a3189e35cc6b883bb10be05c40b48d551a72401411185630edd047608785e300063cbc08e8fa7024e217c0d18c4f1ae605c40b48d551a7207347f441a3837204da08ecedd023a217c82a803100f2313c6b9817102d235548028d38823b415403c8d6f189e0ef46b9410f8006043c08e4189a16a0624766801d0062161c3f7413d8e92157c3f7410f94ba043c0018f2f00fe04f40f1823d1f4e047c7978251049a093c017815903450946656816d02c6321c62a8c6883c7288c0908904827b297403f810f0006004c7978fa703c601e41d88b17049a04f411e8251144504f658b813714ba170c0938cad0bfe458425d813d192605ec1498f7083c701fc2e18c5d097617fc567823d189e093c90181a38eca1662087ca8d04c2000e0018585021e2a3445390bf14ba01fc1878a1300ce48ec52e8b85114e2a345c98125096a0dcc62e91cd19a5043e00190bf03c6068c80f810f0696074c24941a38b0a068a0f1c58513d2004c1a185871606178c2c280ab20aa407c08791e90926078c0d490d90501096e3ab816d0445085610a8756847f08942ad41af86062c7a026c1af009a2a2a0d7c225047d024e0888010800742fc049901f035e000c087cf2f0bc627ec7b28155085e122c0e988290e75000e0d780030b0e2c0c1c585e3092647a40e981e321b2043a0f1c8290e7d043e2b38f2f034a0d2c2ab88cb130e1d5c42f810f0ad2049a0d7c567034702ac82a41118606041a055c5e31e5e170c16b842c8127159c04985c30c0e00840458f2f0066093427c82e10153161c28d87568127407c7d384f50b0e004c2b390bf14ba0ec480f84f905c23cbc2e18d1b0bfe412456e88d3024e2ddc11e8cd318ee2df4568404f80260d0c3ab877121b23d6c2cc4003802602340d1808f101a022c1a1800309ea00748b840298502013c12340139e5e43ec49d80130052024c0548a22812700a40098111127643ec797809312c6262c0288010812700a40bd893b1e5e13b401480131dd23cbc049825d11ce096c18940a9815625ba028c143073e12a49118de523f2365a014c1e30c0616dc49d90fb1e5e161c0d7805105c2115401491470e4613b43d140518152)))) (q (q (ReplayFast.packedGroup 6 0x3d848348541176249440c186ad235a0b2c172821d001209b401d898b0fd63aac64e828b054a1a54318867d04820914002806d13ba020201dc2bb007600f465b8dfb1c3239f46e38e83036e15a40b2814a807b277c12b828719061f746618ccb012e036201dc9df13ca3aac64e80950516095c3ee80d9198500de2c0851f075e29f42a1858c8033005444f8c7a802b1dd400a8ff511d50056063851f083100062c28fa70b0e004c01b838b002600dc00c800108b63cbc01d82e12092093c01e80450ee2436480f80470b32013c4da81d314821bc400a8c77195a090c15f8ac0808f08cc13680130ee2436479780372092093c000845b244646ac170801910be090c5bb81d3081a14944148c8f09ea011a022cf2f0002116c01b803b244641241278721003100f6000845b00260b840548018807746ac0ad40138b86416c0098fa9002600dc01d805d0ac6409a01dc5871e5e000422d8037002600ec3918a2f15f6166201dc94b006e2bec2c380130e46217c008806f0aea00dc00c800108b63cbc65791ab1db216140c4859f00a1004e03785750032000422d8f2f00f6004c01d88a100ca023c01e8587008901962ba845b114211542dd90670aca01146db8e53007a118402f8e50808b0044112891a807b328c7298e4d077a217a01dc0130032000422d8f2f007611548338fa7042a16643b28585049d00ee04785870076000422d8f2f23f20064037857500f600f46288045044a1cac54184a51131011658b8f2f127100ee58b80790002116c79791f9007500f6000845b1e5e05ec3c984a51bce050c47381e51c6200f40224051902a204c40b8a5f1011004e7a3807b002601bc2ba8065010a17fc2c28f2f0026000422d8051006e00642e191e5049e155c22380cd01ba1d94332818b0b324214450810708be05a43f382590f0101462e1857900a102160328f470032000422d87290e4101ee63a806f806e000422d901f09e22802028c24f01c2423a022c001002205ec252801908b602f43c98d0e807b0004008817b094a006422d8f2f0eca02f47fc86f70f2645544d54037a03e13ec27b8137075200dc008800108b63cbc01e92091dde011201ec1370022000422d8f2f007a177c68080bd008b3e9c2cc403d826e00440bd84a508b61e4c6cd804500de043201bc037217e00f491e80190002116c79782e1137a16140288d67008a0524407839f047a393c07c8e3680a308844188d7d04b2094c62e864b1ae500de2c380370002116c1d4923d007a3ea485f807b0bce48f401e90bf006e3ea4000845b0026146c70883a90b8617fc21a823700aa3b64797877102b20b8400c808504fa48145bb8050810b116c2918ce318ba31dc4508143008901ee000845b1e5e1dc40ac851b1c2243fc17083a900321da404c85230486014642f880f136a317201bc06704fe0ea485f803d247a000422d8f2f0b8600dc90485231dea2f0c7718051003200041a5872101822f32028ccab127100de000845b00263cbc02885830bfe0b8403d8037240a09ea01bc0190002116c54188a1006e15f41cf807f2446336a03dc0190002116c7978d011a0627ac390405198ea0064000845b00a2116c49b822505c2203c7298ca100fe2282037c45b084201bc499405180a2089439582e11b350146000845b1ad2359c450849f094a465201ed23d217e04da01dc0190002116c79787651e0209241d68720803300044108051003202ac08f80a71042000479780b50622050c4b8817b03ca11ac11481728033019404290b5007a09b405380131042000419f8019028600ec6a283430242417c6ed8dcd0f121e344b88289131615ac63b807b018605e47ab83fb1f15030e375814e816b0c444b1403b9a8a048401d8da8807b00f43fb40ab810a170c3f440a7807a35644614085807a004c410800108b63cbc09b81f11346021446288c311a2233c0a18f1b1f96351427f88d513e23022042c0011042268c01e81f1026e3cbc188882108b6258c0bd814303ca351462a8d5c80cb000422d8f2f15b900f64108001007a0146254898a807b48ec0328583217e20840008f2f00a200f44b1897712da050c22d898b06e6488c1cf8ebb1bca3c2c0ac403d931e000441080511e5e01942c18085055a00f2042c5d90bba261201ec1250f0a1b9c35082b90dca0c0c20e8551032216b4104803d028625f201ec30f024a1e1437386a10572198437186d902e605d4076803d045619dc33a863d0c5e029c8cc808480a301942c190bf1042000422d8f2f12d626044db89b3024a01444c54065a17e019491d838a80cb0194797800108b642fc56e85c31bc6416c0bf4065800220840a180199e5e3acc4b140018002000c4b783031321000e000800300320bba02dc373070d00660018195000600047978019217e016c2c18383131d016e410898b09763cbc581838b02fe41242c280ab1d7e093c4e090551cde15a475d40198002000c2e18ed50476208421b898b09760f741b987910dc61b241df83030032015e2c3838a8033262c1b983dd104212ec79790490b0a3afc12789990ad239ba001c0011042170c001801912d6053c2c2858712ee2c0c4ba896d0a7a02243d289708033000485f80038bc63cbc00181a30b0a0192001c0570c3a262c46185e310423cbc02d8003016a25b425a801901fa05c205ac423225a) (q (ReplayFast.packedGroup 6 0x1dc84f8f511a0d02562e28f1f235602ac1a682310b8a181c04a893500ee442c2a08fd7213e0cf407a84df045e1d52055c5c51e3e46ac1188fe8812b171478f8231031d01de05a910b0eea171403b889d213e051c583407780ee160404a85c50c0e48ec2c3892901860cc40c5877502ce05140c9922301ea32bc2a0909f23da351c7d483c71f16460c07b8d3b018a112c055876d024d03de4a480ab128903d6140861d2339025604a85c50c0e2d0427e40959fea1dd404a40b58eea171478f80958a8247b42c38f8b233d01de88585f301860c542c087750326171484f84c9160e051c0e885f70e5e1a8c04a8f9500ee3c5204ac5f303a217dc39786a306060254544804b13223c7455840959566264c78e8b2280ef01dc28080b480ef012c51b896f08ce288a025c1af1519005e2908b3b2465005600a801700ee351a00bc015213e0dac8d285410aca47b47e38e2902fa0f6a00ac541012a15944f982d9002a012c84f91a50a82005c04a8565041e439478b859b215a0fb204ad09f234a0f9c824901704d5012e2c384c4802f0cd42c382f5234a16047638009213e103c00b892900d2025200bc587009601a48d28581066a3b1c84f840f0be60bd40048ea71d5e15a400b4015a13e0dac8d285e920d200548f8829b03de249a075c92d1465002e07a85f70b9e002c0758775149503d6075800b0bee173c3ba830915cd03ae7d9800b094617ea005c0eb000a002c2fd84b901d6001459e40eb95be17ea043c08703910396043873281b7021c30f40d9810e193a06acaf5056e2bda063c4cd000a133a062c311151d030e3ba89f68183070c05ec37508b102de2818509159d02364b285c30de20a6c807827c8053023401440b5944a2a5c4b88467147102c600090dc81533e9c64c40a58c02000204fc09f0149029e6998d2a813f0c3c259409b88e2419a04cc16b104101060b581bd033203cc020830b1f45025e3b289ae812b2c747534087812a02a404340958612021e0438095012e17443d483030f91025604380951f66026c04c87c681371dd404f4099810e02547d980b0812f02542fb8086812b027c39880c1012e48b40538d990dae36543d285b1012a026418190ab0fa5026685587b2812b026c04a83e2812f1cc405a85c70e621bcc04b809b247602dc3ba80990fb21f8426c812a816f021c00680b6816b1bcc04b809b016a030c18180bc81871bcc3ea830301690306060873081331cc4181815f0de6025c04d87c709b202643de40c19b2a1bcc04b809b247608c405a83030faa02f626d87d8816b025c04d80b4816f1e1c18887c0816b1ed426d87bc81630c0c3f040ab8a023b1421085d9073e12842344087810e02aa057c125232902ae3cd87ad01530c043d540a78fb60c0c3e0409f8f9e0c0c3d64087814e027c04380a9015602bc1888303000202c43eb84c30fa902c6000845b098e48ec3bd40af8002125c04d87b509863b4c3dd40ab8002125c79480ab0022048c3bb80af217e1eca057c001092e026c04b86dd06e61ec2055c09b012e136c37a86e10ef20c0c3ae40a98f7a0c0c3ec40a78ffa06540a7409f813e021a04cc7a50131028e0f88820813f47cc6ca4099860e1dda043c7c506061f7a013c0af2476009a042c429084a109c2a786930069009e04288e5001a17cc5a5808701322d0c55c8b6f0ba2009c2fc8b490e621b5c5bc83e0813323940068555166e0f442894087801a17cc5a588e5168a144c8ca408586020c24472817b146600342aa8a48810313d405881b3014501ee28f925120d2339c134894e80eb01ec03a895c80f70c7403d823904da1544119407b80f609b43b1407b861e09b4005807b060a28e428185cb0d5228c203dc07b09ee01d46a780b680f709b40058893095e050203ac109063901ce64a8b0880df0ca445440658b8e06b202ec07500e6262a009c0050026442c44e80cb05f23fa41a6405398c609ea009c4c31dd2004c00282f280a33f3c140404f846e084c3e140479c3608da01ec34d05960d2a01dcb3311d5006611b827e800b006401d82b3000a48ec0994019800a01640298280800b00ec0028423010e008491691970b7a1632002c03b05620acc00285bd06ba1632002c03b05620acc002827f006a195447885bd0846171c4df892f244a130c4a988e1007a022c00c8047037e1622023c2dd059e0d1a00cc1fb05f600642c483ab0fd500f615982b104fe00d42de84730be200f430a82db0b1100f61b6841122b5001601d85bd014200ec2de82b1056600f402880350702011c0ea804f125e11cc1b6841100ba00148ad405d856208da027c03b05620acc0274051884613e491280510361011e01e803b05660ac42de84230e9a011c27c922516d601461ae82770b25013e1c48236808f00ec02382cf05ba0d1c475404780760ac415980350b7a17c4211849506c61632022c4bd14dd00f601d82b3056216f42f884230b8e027c01a803d03ae054c57981bf06b626fc912811a807b00ec15882b3013e00d40c384f91a5208da01dc03b098600f201dc0450076108c5c888ea807701142f887f10076150421185c7027209fc5c4813111d501160cd803d8fe2150469a858880771fc40a88f5f03c100de06d800e803321e40f440158032235c002c015003200dc8d2820b01fa03dc07d80e50b02116c2f585c50576) (ReplayFast.packedGroup 6 0x472c05e830319e1003e02f905f003217cc0488303001d024600c88e500161cc4048822513ae0064472800b0e6202441128ced11ca002c39886df0e3e2634019400f80d6003a00cc05f11d6017c472815f131a417c01980190252097a00cc15f0032002c39886df150a1c0c38f410393de1544192805f0ec503fe06a803281fb13a401940fb8e9a00ca07ccea11d3a134c6ff40f794ce1bc2039c00111d5014e2588072805b00b402940f5805a0b5a067c02d019d03be016851081d700b415e40d5805a1e92062c02d201d030e0169202815700b47ec40a7805a305a04fc02d225502760169178812f00b42a54087805a0862040c02d042101d601685c080d71acc48a812511d101a65b481570852115a032c02d0c0d016e2798032808b009c021c9550102010c006804500be014400c8bcf1d961cc436f805a808b00342f9805f05f22dc491d85f300a20e2c2678e9f008a278a02fc02d1da9016e5c680511176016c91d8ba2808700640068aa900a23ecc39886df00860202022c02d04be1e940194043805a181c91d87a509f629fc019835914e500ce05380450086000401983dd0bc6017c300834d068e06d47c54033805a010c019800120b6131a022c045008642fc019405f8086161c02f80330086014485f8065152a29bc4b883850e1e1b2c0348a7b002206ec0a7406980a2019454a805f008600cc05390bf14de0bc479f819705be2a1a032c03306062c84032923b1625019602180a71326000424b8051047e041a02fc0430b0a2a5c1818b2280b33aa402f8cc8809f057c256843c8087013c0218a4c809f0c041848a38808700b402c803300ca3b5454c8043001a002c3988551006608e4027821f0d260244181854480cb00b454c8043006648ec53d8103174a3b545374059805a2a64021855100663b541924043808601dc04f404396420c0c54a403986ee0142019c0330606342a019c917062228e2016cfa7172a00b41ce8be4805b00cc2e285c70072104c01680431822307c1c58c8d06b6149c83183dd17d634447088bf917e2035407a8c008087021c019402d807200cc2e185c7005a01d4608402d807200cc20986050b8a171c03283dd005a021c034848500d602741ca83eb088a159c2bc8beb1816095c0218c010466091c136805902321bb404b8598813b00cc01c8065010e30bc14583dd0b8a170c61583530b12159c31540698066021c2e385c50c0a00b420985af0b663bdc034828c810f170c2e3807588e61312032c051006613fc2e285c30b8e01d45a940398072019203acd9313c5019602885c50b8e0e2c1b88064807300e4028839d00c900e62e185c70072133c61240398b8e1714302802d13f20dc41ee80330c0a16bc2d98c11081a0f9c1f980ef18562fac01c8075051a124476f84d103fa196c0c88b2c80eb00cc206806b8b5e01a6055809d17b100ce30285c50b5e170c2e385b301d6014407b839d0066122c032838b07ce0fcc1ee84e900d230946158beb08060d54309872b019201d40c0871880cb1fcc1de83bb183900ce20580c5073a03dc028806501d618142e285af0b8e16cc019806b0c260d8c2748b95183e021c7f0872b18160ddc12b882c810f0314075839d00ca03dc205806b0b8a170c4ec406b8b5e170c2e385b3075a0ebc2478567166a03bc03085c3185e021c60d82d305f100ce062839d01ee03ac30285c50b8e0e2c1f98ee106b61ca41ee802d1a22384401980d501f2030c5f58bf10c4a0104141806b17f503e65ca8c00818b0e7402880eb0b8a171c60883bb018a303c1ad86fd17fe00cc06140d58af2035207bc5c30b8e03dc2678c2c81ef304c02880eb0b8a171c1de83bb1842309c1c583f308161bf48f183dd17da300c06a81f9034d01962e1806481eb09d45bf40eb8b86171c5ca84cf17c9035606a80eb17b6095c5fe40eb84b2285206acbdf17fe095460240c597be0ef460640c380a2171c55d890e81770584410409594ea0c0c5864073824a2472028c0730b0a0142039ca65167a01442c38b6300e6087c5228001092e1dc48618aa70e1e1c14027805500b21cfc0ef8539032d01ce4c58b3d0ace29140288587000209ec0148f61025d01465228b3d0176442c13680950c122a9c8c1807716c6003400580730e620144181817b14b6155452c40bba4762a9a04aca4523060064582407389f6460c0058f190c0e0254059890d050247b41ea8065068601ca04aca0d140a282485580bb140d014606a8a30802b02540288b3f002a006405ac19712aa29242aa80ad81d60c245744095803223aa028c01913dd005601d80148037006c821912f127e26ba00dc05100361622028c6f118ea43f419789ae803701dc00a4019803201dc00a8019812a00640fa8331018500663ba800d13ce025402880b5065e00642d785b51daa16348cb8c15004202b412391c080331dd404a80b5036a17cc2a7874700360062061c775069102d63ba88d88067384401940958eea0202028d22d00a2145c27f80950eea0034570852b1e2a065a055c615082e2f32040c00d096d014605580b501962db404a80ab016a0c940fb80ad00a2020205ac0b522222f3430c40b587ae1aac18f40aba24e003425b80958b8a1e9404a8762807700ec03bc17d23623e2c1a68077012a17147c5834b05aa0b2c4fa909e80ef161c4fb85c50c0e))) (q (q (ReplayFast.packedGroup 6 0x4dc01e810700d6231c03f8ceb18a500f6181801a806f021421781130929002e00a90bf002a161c081838b006e00f41a6856b03ea07dc0e9806f046602ac1a3800b033e09f407f829b182a27f402380f880df0e2c7228047193100f61a680150b0e005c01b821f007a0344081856b03a62254037850301fd01be1c58ea11992011e03f817e806f00542c38103071600ac41080371c8a00fc01ec34d01560a0201bc0150b0a3ea443f8e351981006e00a801b0206131c000401b803200dc009897712ea14f400a8103006e25b401c800102f6004424b801b118642fc07f808912d500de00a8587002e004403f8001006e11d423c84710c0216140238ceb199201bc5548aa51996182c036803d197d01be00a803702a600043008587020601dc66081f300ae314c85f875300de259203bc0150206030401c90bf082e10543db806f01c5011e00a8585000218042c3801100fe00dc23c85e30206298c06187a300da49345528a810072330201bc109002201dc03f80370ad600540fa80010bc61804086840b081a102424a8cc5008e10bc04289cc80ef3e9c00a80011892029408f8109033a069400a81f703be1e3c081896d000205ec24b889d021a25ec070891300ed029600a878f021200440bd85e3014a34b40fb810d113a102c206897b092a1bfc087c503008d043600a90bf1f15042608480a5814a0052084c347069a073c7f44061802a178c27f8503092a01841ca80fc815f02bc0bd410588920192081c015247600dc780923d1f1500de01b801480f701ec07c40f78b521a7a064c0c922fe22da064c509019103d66368cc300da118402540d5997e3a5404f80971d26447474840d380fe330a067ccbf1c86096473c405780ae005203dc9fd014201ea064c503114501ce00a84f900e5031e6638e9f01423a9a053c00d014d02f606e8f308173016c03b40b5993236cc0b08d6480f73aa470084d31d4901d60258509155d01160588d80800b3a440508e928007000c91d80448007130c001800505e63cfa002c00500ea130c00189ee80eb001403a4077808e00cc03b807b0a5102ce6368dd5013e374a015c02b110902c662980a11b0501ae0358106815b011c07e40a7809e03f2028c3c500a102861dc8050813f0eec028407d80fa014204bc3bd00a101fe03f8050812b12d40284091876e0142046c39f00a1021e2568050810b13447a2403389d600ca03dc515006501de28c803280c313d4019404f89e200ca023c42b0065010e0b58042807b00f42ab400ba03e002a001c45b0005010e030821a807b0a74067402b8aa20baa00dcce91e4647d200bc01b002e0cfc015923b1491006e00a80510b0e005c19f802b002647cc019841f0036255418c837712be384a00dc185002f005400d802b2476017c028803d07a203540198a49083e004c00b804314a6291c096804e8087010c709838710e5010e371870d06062bbc1548ae2807b161c4aa402b802e1dd447540299c42180471740198b0e005200bc015002e010c0148018802f00542ef80b10026147c015801708da184a015c0f5075d005e00a80430bbe161c00b803d0056023403d403d802a177c02180b1146a12540238013007a01442c38601046619fc7d387eb0f4626ec5018820808f005402380430b0e0e2c1f38bbe808f010c00a85df008e130c86e4047808600a400a80198bbe0062021c01b002900f604382c0807702040234029802a177c309851d0c2a0c7c01480f7066e006e00d803798920002014c0150bbe13740324019924e32243094015810a002c03a40138026161403a40138026161400540138b0a0212005c01300a201dc0058037099e2cd40338065005200ec09b8c5d00fe006400a8df106ee087c6c8828107ee0e2a014c013166a133c0338065006e014403b805f1a36010c669807f0121004e916923b002600143ba8523007a01dc0148051006e031c396809500fe338a009c9f7002633fc7a89162802748ec91680770026417c50083cc8017002c3a140958016223a048c00b11c502160058a5480eb002c14c404580161c02021c00b16b500f600580c88077002c3624019801625e200ac00b1385003e8a58032801b1094019400b801a00ec0058968801b00342f980b900310036042803b0ec5002e00685810086002c2c0805f0109002e2c0800b001a255483a84091f1600f2005c00b012217bc3d3400b8b02003c00581970122160400680150a0a1aba00ac0150b020112005c58100160244007800d0a563c4c0cb400f8a8e17bc03a800d001e12da048c091012a151c04f80330d02005405385ef00ea106c00587310dbe1604006809709f602cc5b5811f032e1c7c3b98ba2812f005439886f3001a254426a8196812b151c2c08681013e17bc03a841b012a003487540958a8e00cc00a800b0b0200343b989ec8123151c04f85ef00ea151c83a91ed06d100be017801d0062034a042c00d096d011600686b0803300344f3400f8b760284042400d8aa20114006800f12a648ec00c400d801a002c398870b043e15741ba8050801b024408180ad001a0064007910b010a02d404b8239043e377c04a40b5803202b4081800f0122442c04284f90aa2011c11c40ad801e23f400788ee804f26fc01940198032009a048c00f0159006600780190aa202d200cc05100161cc40078239043e) (ReplayFast.packedGroup 6 0x6e048847108f201c4002812b0f4603047b080eb0142412400d83e70b21007e00c809100e2000c22d80bf004a003c0608023014207cc00dc01f0035003e002812b001e08cc24a80810f9a3d84133814305cd008e03e807f00e2001415d809101ce1e8c61a80231ec204040748291018210143fd80e5019e00a46a989a6804f01c404880070006009c23c847320aa345c00c882100d601dc28d8d2d0dfe018405a80ab05022252013c02700ba2082013c071000e000c002802701422084018816502d600cc6e8804502a243645ae8e4500320a040004033804a0244001800500ae0fcc1f383f1006e11d40a98151026a00cc0568d851b1248545eb403780e202440478d2c80670014095809108ea054c09a80ad006e06aa018c02500e202440018005025600a402b83e707e2023c7118d2d08ea054c71380ad09a600dc6f64027800e116c00282bb0122009c23a8dd3004a3884076868302ca3f7a013c019000e00146398ea900e2000c0128e2100623a6c0bf8033004e2d7404c8044806701c400180410162017c09b4031804a3884048800303e60e2c1f98d83008234c2012c005004a04c2013cd2f014234c200fccc104b239ea00ec00501c205840a7401580aa1cea007c0050df643d42b6400d822e052401e4007800e024408284c6800f0244911800d098e001c2a8800f2366076c07d807b081200540ab806916d20fa45cb4015801a0244911800f03b646cc26380fb00f6032c6838064801f001400780bd025a053a007c091098e003c0278064801f003c002809124460034263812b0576005407581410052375c03a81690192020c0b34015a0be4122007c0050b762cc4077400d800a3f6c04580cd0196007c00e824b02ae047417340078032001c00788a5117622c40468505104200349118ea8801b0244263800502562c3c05e90c5001a013c01380eb0076330c8ac8008801f021404884c7000e003c090811f023601fc046850500b22c3c86280271985003e04884c7000a04ac0078b0f017a0034075812d06bd003e04884c7000e00140958497001e00c44e58bab01a201fc0f5800d01f6013c01380150076072c64c811702be04cc67a804c806302340b48505014e009c4e7839501a5003e0078e2703d6273c5d5807f011a0162007c56b026633241d9807f1d5202344e5400780962f2c0868bd5117207ac28289d100fe001c2b580a51991001e7138c8b076a3f6a002c091000e004c0188019002e1f2c09e8a63000a04a40618009001e055406e80cb03b246ac05c8043006607cc03640438026005c04b4033800e024453187cb0402005c021400f800a04a4003809114c6004c0618003027a08040188019002e042c3b889f90f460114014882100ee028c0b580af1962003a002c0070122298c09e87cb0402026c00980310032005c8fc91f702b248043b880090f46056c0218033000900c623c8030806703ec019805b071501b60ad80048087056c03b8e991d2e32fc6fe8d7f1c3a140c2858295008500c61d883b30062037c0ae403d82c6355a003c0131f4e001c01e806d00f22002030c10f00c101e600c8191012209b491d8065071605fc6608079179206a472c80f31a5d01e66e88cc101763602036cfa7007a00645de806d0a36005c82491ab20aa046404b406d9f4e00f45de87a2807b017c003cfa7002602440038117000600640448b1700f21134391824d076200a401e80090276058c12a806c8113045c6968092800f0064003406b826e045c051813b1aad001e08b806b1f4e001c044406b812204dc08b849700d604ec0a2800b0072110c6c086e31e8e1c3400380f7002100160028cbe812f002406b8083027d0246097809081070024041806d0ad2455a048cfa7012e04e400c8013020e16dc09592230122031c5de904900ae46ac81086bb0012046403984531f92057411b835d01aa03f405980f50f460afc04f8077016e3aa2063c013012e488c04883f100c903061068e7c812f025c0938106812f041c09585b702723e9c04b80772446031c0b6841507e20f9c1468ead018203f20b6cfa72446031c083812b012e04e45de904900ae46ac5ac807306ce04644ac8984812f45f43b48d508123024466180971d350246048809f198105060a082e682d31404284918682cf27240f5811e800300045014163800229a200accb50029058600088cc82bf000461b415b800225fa0a7c81d0029052e0008874828f00044f74145800212aa0a1c001235d05060009174827f000418b413d800236b209dc001104504e67748014826700048a0413180023e6a097d0fb002904b60008f328257179400a41298bc60052093c5e1002904960008b508247000449241218002269208fc001164904760008338823700045a7411980020cea08bc00103f504560008966822700045284111800221da086c00116a904263008014820f180c00a410380022d5a07cc00115d9038e000913881a32ed42818baa8183142428189c8814b000434b4051812a00e4028409d87660ebc0018d16811f24f40f980150bfa157c04e4089800207fc0084029802a125c3008029196a028470f40858002295a03bc00122f5009e7a3808f004d01be00088ea80d7000457f400b9492000600a80010c02002a023c125022100f6911801b9c8e39140508c988017006c18881030016)) (q (ReplayFast.packedGroup 4 0x4023800101c608946cf870f0e221b9435082b90b5600e4220400181c600640008ae5001900060a3800d061a05ec0008007001a0c0407f805f0a06002c5198087001100060038005002e00440038a850002154403f809502ee019c0018cd2801b003400c8112801b001c08a800b007200340a5855d0e1e1b2c008807f00a1003600c80070226004408a800b000200e403f809500ca019c6698d1b00dd00261bc9052800f00040398064800b00e400540018212005c000400380be0e2a000c013001a0244003845b00320054000847908e6000c007801d000a0aec04e83af00420d3c0458cc118da3324629804900c6071c080814d0cae036c102820700123d84659400f9932007453540038a3600741d74001802a001400c800d0122001c22d812b00023ea411989df198633040128ccb196e003c645840501e20a2c23a8471199200b40de8f6101b200243638d368003005400c800d000e0004001803f0151000e00c800300ce330400d802a8003005400c800d000e000c00f8fa7198232640bf80250f46322c7b0827b0001007e00680071f4e006464c80251916000400dc0c505010056003800300323414032400d800e0014013802f00e20244001812b0032007c09e847908e2006c86c82330a3643fc04080350f9a3d8400a80830019) (ReplayFast.packedGroup 1 0x41848003000a004c0924005802e004c003800b0006000408183110246044402980fe80070004001800500320c0c07c400586120002001c0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26260 : (runProg 6 (evenMask 217) (s26260,get4 s26260 0) p26260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h112 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4702,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5234 u93 93),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u7 Z1993 7),Z6386,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),(R Z7355 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z162,(R (R Z4841 u76 76) u100 100),Z162,Z162⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5377 u90 90),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2230,(R Z6768 u88 88),Z2230,Z2230⟩,⟨Z3505,(R (R Z7694 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R Z4954 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5527 u93 93) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,Z3759⟩,⟨⟨Z623,(R Z5091 u84 84),Z623,Z623⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7129 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R Z5317 u90 90),Z875,Z875⟩,⟨(R u57 Z2095 57),Z6618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z7446 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4868 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R (R Z5401 u90 90) u112 112),Z1193,Z1193⟩,⟨Z2247,Z6802,Z2247,Z2247⟩,⟨Z3570,(R Z7745 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z452,Z4981,Z452,Z452⟩,⟨Z1566,(R Z5560 u93 93),Z1566,Z1566⟩,⟨Z2446,Z6942,Z2446,Z2446⟩,Z3825⟩,⟨⟨Z683,(R Z5119 u84 84),Z683,Z683⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u57 Z2939 57),Z7188,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4790 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z5338 u90 90) u93 93),Z938,Z938⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6721 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z7518 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z308 7),(R Z4904 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1359,(R Z5453 u100 100),Z1359,Z1359⟩,⟨Z2264,(R Z6840 u28 28),Z2264,Z2264⟩,⟨Z3645,Z7827,Z3645,Z3645⟩⟩,⟨⟨Z499,Z5023,Z499,Z499⟩,⟨Z1614,(R Z5596 u100 100),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7045,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R Z5152 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1842 u52 52),(R Z5821 u112 112),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7223,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4815 u76 76) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1044,Z1044⟩,⟨Z2198,(R Z6747 u119 119),Z2198,Z2198⟩,⟨Z3439,(R Z7590 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z332 71),Z4927,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5509 u93 93) u100 100),Z1384,Z1384⟩,⟨Z2330,Z6870,Z2330,Z2330⟩,Z3710⟩,⟨⟨Z548,(R Z5072 u84 84),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5667 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z7083,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z761,(R Z5199 u90 90),Z761,Z761⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5990 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7266,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4736 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z821 1),(R (R Z5251 u100 100) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6422,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3211,Z7404,Z3211,Z3211⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4847 u76 76) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5383 u90 90) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2235,(R Z6782 u88 88),Z2235,Z2235⟩,⟨Z3517,(R Z7708 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z404 1),Z4960,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5534 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2413,(R Z6906 u88 88),Z2413,Z2413⟩,Z3775⟩,⟨⟨Z647,(R (R Z5102 u84 84) u93 93),Z647,Z647⟩,⟨Z1758,Z5738,Z1758,Z1758⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7134 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R Z5321 u90 90),Z885,Z885⟩,⟨(R u121 Z2119 121),(R Z6650 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z7461,Z3339,Z3339⟩⟩,⟨⟨Z269,(R Z4874 u76 76),Z269,Z269⟩,⟨(R Z1207 u56 56),(R Z5407 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2251,Z6810,Z2251,Z2251⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z460,(R Z4992 u100 100),Z460,Z460⟩,⟨Z1584,(R (R Z5567 u93 93) u112 112),Z1584,Z1584⟩,⟨(R Z2451 u112 112),Z6978,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3837⟩,⟨⟨Z696,(R (R Z5127 u84 84) u100 100),Z696,Z696⟩,⟨Z1791,Z5794,Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4794 u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z5342 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2173,Z6732,Z2173,Z2173⟩,⟨Z3385,(R Z7527 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z319 71),(R Z4908 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),Z5467,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6845 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3656⟩,⟨⟨Z517,Z5034,Z517,Z517⟩,⟨(R (R Z1655 u94 94) u128 128),Z5612,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z7055,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5158 u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,Z5837,Z1893,Z1893⟩,⟨Z3018,(R Z7240 u88 88),Z3018,Z3018⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5362 u90 90) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2210,Z6751,Z2210,Z2210⟩,⟨Z3446,(R (R Z7596 u28 28) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4938 u90 90) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R Z5513 u93 93),Z1389,Z1389⟩,⟨(R Z2342 u125 125),Z6885,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3716⟩,⟨⟨Z555,(R (R (R Z5076 u84 84) u90 90) u100 100),Z555,Z555⟩,⟨(R u65 Z1703 65),(R Z5678 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7092,Z2632,Z2632⟩,(R Z4014 u76 76)⟩,⟨⟨Z774,(R Z5203 u90 90),Z774,Z774⟩,⟨(R u104 Z1952 104),Z6074,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z3056 121),Z7293,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4742 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z6518 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7415,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4854 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5389 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z6790,Z2239,Z2239⟩,⟨Z3545,(R Z7733 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4967 u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5542 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2425,Z6919,Z2425,Z2425⟩,Z3783⟩,⟨⟨Z652,(R (R Z5106 u84 84) u93 93),Z652,Z652⟩,⟨(R Z1762 u100 100),Z5755,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z7148,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4774 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7483,Z3353,Z3353⟩⟩,⟨⟨Z290,(R (R Z4883 u76 76) u112 112),Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5422 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,(R Z6818 u88 88),Z2255,Z2255⟩,⟨Z3611,(R (R Z7767 u28 28) u119 119),Z3611,Z3611⟩⟩,⟨⟨Z484,(R Z5001 u100 100),Z484,Z484⟩,⟨Z1589,(R Z5576 u93 93),Z1589,Z1589⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6994 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3859⟩,⟨⟨(R Z703 u94 94),(R (R Z5137 u84 84) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1815 u100 100),(R Z5801 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2951 121),(R Z7204 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4802 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5346 u90 90),Z969,Z969⟩,⟨Z2183,(R Z6737 u88 88),Z2183,Z2183⟩,⟨Z3413,Z7549,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4914 u84 84) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5475,Z1372,Z1372⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,Z3665⟩,⟨⟨Z535,Z5046,Z535,Z535⟩,⟨(R u1 Z1663 1),(R Z5633 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7064,Z2560,Z2560⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5178 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u117 Z1903 117),(R Z5846 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3022 57),(R Z7249 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4825 u76 76) u93 93),Z141,Z141⟩,⟨Z1079,(R (R Z5366 u90 90) u112 112),Z1079,Z1079⟩,⟨Z2219,Z6756,Z2219,Z2219⟩,⟨Z3471,Z7614,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z342 7),(R Z4942 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5519 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2380 126),Z6889,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3733⟩,⟨⟨Z564,(R (R Z5080 u84 84) u90 90),Z564,Z564⟩,⟨Z1714,(R (R Z5687 u100 100) u112 112),Z1714,Z1714⟩,⟨(R u116 Z2642 116),Z7100,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4042 u76 76)⟩,⟨⟨Z782,(R (R Z5223 u93 93) u100 100),Z782,Z782⟩,⟨(R u104 Z1961 104),Z6154,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3060 121),Z7300,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4749 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5302,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z6554 u28 28),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z7434 u28 28) u88 88),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5395 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R Z6796 u28 28),Z2243,Z2243⟩,⟨Z3550,(R (R Z7740 u28 28) u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4972 u93 93) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5551 u93 93),Z1557,Z1557⟩,⟨Z2440,Z6932,Z2440,Z2440⟩,Z3818⟩,⟨⟨Z663,(R (R Z5110 u84 84) u93 93),Z663,Z663⟩,⟨Z1767,(R Z5769 u112 112),Z1767,Z1767⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7157 u119 119),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4786 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2145,Z6717,Z2145,Z2145⟩,⟨Z3372,(R Z7502 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z296,(R Z4889 u76 76),Z296,Z296⟩,⟨(R (R Z1312 u28 28) u58 58),Z5433,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2259,(R Z6830 u88 88),Z2259,Z2259⟩,⟨Z3635,Z7791,Z3635,Z3635⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5016,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1603 u93 93),(R Z5588 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7040,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R Z5148 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z5810,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7216 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4808 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5352 u90 90) u100 100),Z982,Z982⟩,⟨Z2188,Z6741,Z2188,Z2188⟩,⟨Z3425,(R Z7581 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z328 71),Z4922,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,(R Z5488 u112 112),Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),Z6863,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R Z543 u76 76),(R (R Z5061 u84 84) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5658 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7074,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5195 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1914 117),Z5962,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3032 57),Z7258,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z158,(R Z4836 u76 76),Z158,Z158⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5373 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2224,Z6761,Z2224,Z2224⟩,⟨Z3498,(R (R Z7688 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z365 71),(R Z4947 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5523 u93 93) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3752⟩,⟨⟨Z603,(R (R Z5086 u84 84) u90 90),Z603,Z603⟩,⟨Z1729,(R Z5696 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2649 116),(R (R Z7118 u28 28) u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5228 u93 93) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1975 u118 118),Z6218,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4654 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4733 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5241,Z811,Z811⟩,⟨(R u7 Z1995 7),Z6390,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),Z7370,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z163,(R (R (R Z4842 u76 76) u100 100) u112 112),Z163,Z163⟩,⟨Z1129,(R Z5380 u90 90),Z1129,Z1129⟩,⟨Z2232,(R Z6769 u28 28),Z2232,Z2232⟩,⟨Z3506,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z392 1),Z4956,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5530 u93 93) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2404,(R Z6900 u119 119),Z2404,Z2404⟩,Z3760⟩,⟨⟨Z629,(R Z5092 u84 84),Z629,Z629⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨(R u116 Z2694 116),(R Z7130 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4755 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z5318 u90 90),Z877,Z877⟩,⟨(R u121 Z2112 121),Z6630,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,(R Z7447 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4869 u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R (R Z5402 u90 90) u112 112),Z1203,Z1203⟩,⟨Z2248,Z6803,Z2248,Z2248⟩,⟨Z3572,(R (R Z7747 u28 28) u119 119),Z3572,Z3572⟩⟩,⟨⟨Z453,Z4985,Z453,Z453⟩,⟨Z1572,(R Z5561 u93 93),Z1572,Z1572⟩,⟨(R Z2448 u112 112),Z6955,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3830⟩,⟨⟨Z689,(R (R Z5120 u84 84) u112 112),Z689,Z689⟩,⟨Z1788,Z5778,Z1788,Z1788⟩,⟨(R u57 Z2940 57),(R Z7192 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4791 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5339 u90 90) u93 93),Z940,Z940⟩,⟨(R (R Z2162 u46 46) u58 58),Z6724,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7522 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4905 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1362 u28 28),Z5454,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2271,(R Z6841 u28 28),Z2271,Z2271⟩,Z3647⟩,⟨⟨Z503,Z5024,Z503,Z503⟩,⟨Z1638,Z5598,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z7046,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5155 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5827,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7224,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4816 u76 76) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5357 u90 90) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2200,Z6748,Z2200,Z2200⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z333 71),(R Z4930 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,(R Z5510 u93 93),Z1385,Z1385⟩,⟨Z2332,Z6878,Z2332,Z2332⟩,Z3712⟩,⟨⟨Z550,(R (R Z5073 u84 84) u90 90),Z550,Z550⟩,⟨(R u65 Z1698 65),(R Z5670 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),(R Z7084 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4006 u76 76)⟩,⟨⟨Z770,(R Z5200 u90 90),Z770,Z770⟩,⟨(R (R Z1949 u46 46) u54 54),Z6002,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7268,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4737 u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5256 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6434,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3231,Z7407,Z3231,Z3231⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4848 u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5384 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,(R Z6783 u28 28),Z2236,Z2236⟩,⟨Z3519,(R Z7714 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),Z4961,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5535 u93 93) u112 112),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2415,(R Z6907 u28 28),Z2415,Z2415⟩,Z3776⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1759 u100 100),Z5741,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2764 117),Z7141,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4762 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R Z5322 u90 90),Z887,Z887⟩,⟨(R u121 Z2121 121),Z6658,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,(R Z7467 u119 119),Z3341,Z3341⟩⟩,⟨⟨Z270,(R Z4875 u76 76),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z6811,Z2252,Z2252⟩,⟨Z3591,(R (R Z7753 u28 28) u119 119),Z3591,Z3591⟩⟩,⟨⟨Z461,(R Z4994 u100 100),Z461,Z461⟩,⟨Z1585,(R (R Z5570 u93 93) u112 112),Z1585,Z1585⟩,⟨(R Z2452 u112 112),(R Z6985 u88 88),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3840⟩,⟨⟨(R Z699 u94 94),(R (R Z5128 u84 84) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1805,(R Z5796 u112 112),Z1805,Z1805⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5343 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2175,Z6733,Z2175,Z2175⟩,⟨Z3386,(R (R Z7530 u28 28) u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4909 u84 84) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,Z5468,Z1368,Z1368⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6847 u28 28) u119 119),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3658⟩,⟨⟨Z518,(R Z5036 u112 112),Z518,Z518⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5615,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3899⟩,⟨⟨(R u71 Z733 71),(R Z5159 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1894 u53 53),(R Z5838 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3019 57),(R Z7241 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4820 u76 76) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5363 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2212,(R Z6753 u88 88),Z2212,Z2212⟩,⟨Z3449,Z7601,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z337 7),(R Z4939 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R (R Z5514 u93 93) u112 112),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z6886,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3719⟩,⟨⟨Z557,(R (R Z5077 u84 84) u90 90),Z557,Z557⟩,⟨(R u65 Z1704 65),(R Z5679 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,(R Z7096 u88 88),Z2633,Z2633⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z777,(R Z5206 u90 90),Z777,Z777⟩,⟨(R u104 Z1954 104),Z6086,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3057 121),Z7294,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4743 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5280,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z6522 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7416,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4859 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5390 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,Z6793,Z2240,Z2240⟩,⟨Z3546,(R Z7734 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),(R Z4968 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5543 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2426,Z6924,Z2426,Z2426⟩,Z3786⟩,⟨⟨Z653,(R (R Z5107 u84 84) u93 93),Z653,Z653⟩,⟨Z1763,Z5756,Z1763,Z1763⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7151 u119 119),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4778 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5329 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6714,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z293,(R (R Z4884 u76 76) u112 112),Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z5423 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6819 u28 28),Z2256,Z2256⟩,⟨Z3613,Z7769,Z3613,Z3613⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5012,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1597,(R Z5579 u93 93),Z1597,Z1597⟩,⟨(R (R Z2477 u46 46) u64 64),Z7009,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R Z704 u94 94),(R Z5138 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1816 u100 100),Z5802,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7205 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4803 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5347 u90 90),Z971,Z971⟩,⟨Z2185,(R Z6738 u28 28),Z2185,Z2185⟩,⟨Z3415,Z7561,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z325 71),(R Z4919 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,Z5476,Z1373,Z1373⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,Z3668⟩,⟨⟨Z538,(R (R Z5057 u84 84) u90 90),Z538,Z538⟩,⟨(R u1 Z1666 1),(R Z5636 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2570,Z7068,Z2570,Z2570⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5182 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u117 Z1905 117),(R Z5852 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3029 57),(R Z7250 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨Z155,(R (R Z4831 u76 76) u112 112),Z155,Z155⟩,⟨Z1082,(R Z5367 u90 90),Z1082,Z1082⟩,⟨Z2220,Z6757,Z2220,Z2220⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R Z4944 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5520 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z6890 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3735⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1723,(R (R Z5688 u100 100) u112 112),Z1723,Z1723⟩,⟨(R u116 Z2643 116),Z7103,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4046 u76 76)⟩,⟨⟨Z783,(R Z5224 u93 93),Z783,Z783⟩,⟨(R u104 Z1963 104),(R Z6194 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4750 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5313 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6586,Z2083,Z2083⟩,⟨Z3317,(R Z7437 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5396 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z6797,Z2244,Z2244⟩,⟨Z3564,(R Z7741 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z431 65),(R Z4973 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1558,(R (R Z5552 u93 93) u112 112),Z1558,Z1558⟩,⟨Z2441,Z6933,Z2441,Z2441⟩,Z3822⟩,⟨⟨(R u30 Z666 30),(R (R Z5113 u84 84) u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1770,(R Z5772 u112 112),Z1770,Z1770⟩,⟨(R (R Z2849 u53 53) u56 56),Z7167,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R (R (R Z5333 u90 90) u93 93) u112 112),Z919,Z919⟩,⟨Z2151,Z6718,Z2151,Z2151⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),(R Z4893 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2260,(R Z6832 u88 88),Z2260,Z2260⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩,⟨⟨(R Z491 u90 90),Z5019,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1604,(R (R Z5591 u100 100) u112 112),Z1604,Z1604⟩,⟨Z2507,(R Z7042 u88 88),Z2507,Z2507⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R Z5149 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z5816,Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4812 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5353 u90 90) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨Z3427,(R Z7584 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z329 71),(R Z4923 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6865,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R Z544 u76 76),(R Z5062 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5661 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7075,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5196 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,Z5974,Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z7261,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z4838 u76 76) u100 100),Z159,Z159⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5374 u90 90),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2225,Z6764,Z2225,Z2225⟩,⟨Z3500,(R (R Z7689 u28 28) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4950 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5524 u93 93) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩,⟨⟨Z609,(R (R Z5087 u84 84) u90 90),Z609,Z609⟩,⟨Z1734,(R Z5701 u100 100),Z1734,Z1734⟩,⟨Z2655,(R Z7121 u88 88),Z2655,Z2655⟩,(R Z4067 u93 93)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5229 u93 93),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7343 u28 28) u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4666 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4734 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5248 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R Z6406 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),Z7398,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z164,(R (R Z4843 u76 76) u100 100),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5381 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6779,Z2233,Z2233⟩,⟨Z3509,(R Z7701 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z398 1),Z4957,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5531 u93 93) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2407,Z6903,Z2407,Z2407⟩,Z3762⟩,⟨⟨Z632,(R Z5097 u84 84),Z632,Z632⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7131 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5319 u90 90),Z879,Z879⟩,⟨(R u121 Z2115 121),Z6638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7449 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z247,(R Z4870 u76 76),Z247,Z247⟩,⟨(R Z1205 u56 56),(R Z5403 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2249,(R Z6808 u28 28),Z2249,Z2249⟩,⟨Z3574,(R Z7748 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z456,Z4986,Z456,Z456⟩,⟨Z1574,(R Z5564 u93 93),Z1574,Z1574⟩,⟨(R Z2449 u112 112),(R Z6961 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3833⟩,⟨⟨Z691,(R Z5121 u84 84),Z691,Z691⟩,⟨Z1789,Z5790,Z1789,Z1789⟩,⟨(R u57 Z2941 57),Z7194,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R (R Z5340 u90 90) u100 100),Z942,Z942⟩,⟨Z2164,Z6727,Z2164,Z2164⟩,⟨Z3382,(R Z7523 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z317 7),(R Z4906 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),Z5458,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6842 u28 28),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3649⟩,⟨⟨Z514,Z5027,Z514,Z514⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5601 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u121 Z2542 121),Z7049,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R Z5156 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5830,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7227 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4817 u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5358 u90 90) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2207,Z6749,Z2207,Z2207⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨Z1386,(R Z5511 u93 93),Z1386,Z1386⟩,⟨Z2334,(R Z6880 u119 119),Z2334,Z2334⟩,Z3713⟩,⟨⟨Z551,(R (R (R Z5074 u84 84) u90 90) u93 93),Z551,Z551⟩,⟨(R u65 Z1700 65),(R Z5672 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),(R Z7085 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4010 u76 76)⟩,⟨⟨Z771,(R (R Z5201 u90 90) u112 112),Z771,Z771⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6014,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7274,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4738 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5257 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6502 u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7412 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4849 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5385 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,Z6786,Z2237,Z2237⟩,⟨Z3524,(R Z7715 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z418 65),Z4965,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5537 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2418,Z6909,Z2418,Z2418⟩,Z3780⟩,⟨⟨(R Z650 u93 93),(R (R Z5104 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1760 u100 100),Z5742,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z7145,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4768 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R Z5326 u90 90),Z897,Z897⟩,⟨(R u121 Z2123 121),Z6690,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩,⟨⟨Z287,(R (R Z4876 u76 76) u112 112),Z287,Z287⟩,⟨(R u57 Z1242 57),(R Z5411 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,Z6814,Z2253,Z2253⟩,⟨Z3608,(R Z7763 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z462,(R (R Z4995 u100 100) u112 112),Z462,Z462⟩,⟨Z1586,(R (R Z5571 u93 93) u112 112),Z1586,Z1586⟩,⟨Z2453,(R Z6988 u88 88),Z2453,Z2453⟩,Z3854⟩,⟨⟨(R Z701 u94 94),(R (R Z5132 u84 84) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5797 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7202,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4798 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5344 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2177,Z6734,Z2177,Z2177⟩,⟨Z3388,Z7543,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z321 71),(R Z4910 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5472,Z1369,Z1369⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6852,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3661⟩,⟨⟨Z519,(R Z5037 u112 112),Z519,Z519⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5631,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7060,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3931⟩,⟨⟨(R u71 Z736 71),(R Z5170 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1895 u53 53),(R Z5841 u112 112),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3020 57),(R Z7244 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4821 u76 76) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5364 u90 90),Z1076,Z1076⟩,⟨Z2216,(R Z6754 u28 28),Z2216,Z2216⟩,⟨Z3469,Z7605,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4940 u90 90) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z5515 u93 93),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3724⟩,⟨⟨Z559,(R (R Z5078 u84 84) u90 90),Z559,Z559⟩,⟨Z1706,(R (R Z5680 u100 100) u112 112),Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R Z7097 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4026 u76 76)⟩,⟨⟨Z779,(R Z5207 u90 90),Z779,Z779⟩,⟨Z1955,Z6090,Z1955,Z1955⟩,⟨(R u121 Z3058 121),(R Z7297 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4745 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5292 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6538 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7419,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5391 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z6794,Z2241,Z2241⟩,⟨Z3547,(R Z7737 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R Z4969 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5544 u93 93) u112 112),Z1553,Z1553⟩,⟨Z2438,Z6925,Z2438,Z2438⟩,Z3789⟩,⟨⟨Z654,(R (R (R Z5108 u84 84) u93 93) u112 112),Z654,Z654⟩,⟨(R Z1764 u100 100),Z5759,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z7152,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4784 u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5330 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2131,Z6715,Z2131,Z2131⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩,⟨⟨Z294,(R (R Z4887 u76 76) u112 112),Z294,Z294⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5424 u93 93) u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2257,Z6822,Z2257,Z2257⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩,⟨⟨(R Z488 u76 76),Z5013,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1598,(R Z5580 u93 93),Z1598,Z1598⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7031,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z705,(R Z5142 u84 84),Z705,Z705⟩,⟨Z1817,Z5806,Z1817,Z1817⟩,⟨(R u121 Z2955 121),Z7211,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4804 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z5350 u90 90),Z973,Z973⟩,⟨Z2186,Z6739,Z2186,Z2186⟩,⟨Z3422,(R Z7568 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),(R Z4920 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),Z6860,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R Z540 u76 76),(R (R Z5059 u84 84) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7069,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5193 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u117 Z1909 117),Z5856,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3030 57),(R Z7253 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨Z156,(R Z4832 u76 76),Z156,Z156⟩,⟨Z1088,(R Z5368 u90 90),Z1088,Z1088⟩,⟨Z2222,Z6758,Z2222,Z2222⟩,⟨Z3489,(R (R Z7633 u28 28) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4945 u90 90) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5521 u93 93) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),(R Z6891 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3737⟩,⟨⟨(R Z570 u28 28),(R (R Z5082 u84 84) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1724,(R (R Z5691 u100 100) u112 112),Z1724,Z1724⟩,⟨(R u116 Z2647 116),Z7104,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4050 u84 84)⟩,⟨⟨Z787,(R Z5225 u93 93),Z787,Z787⟩,⟨(R u104 Z1965 104),Z6202,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7307,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4751 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5315 u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7444 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5397 u90 90) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z6798,Z2245,Z2245⟩,⟨Z3568,(R Z7742 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z436,(R Z4977 u93 93),Z436,Z436⟩,⟨Z1560,(R Z5553 u93 93),Z1560,Z1560⟩,⟨Z2443,Z6938,Z2443,Z2443⟩,Z3823⟩,⟨⟨Z679,(R (R Z5114 u84 84) u93 93),Z679,Z679⟩,⟨Z1771,(R Z5773 u112 112),Z1771,Z1771⟩,⟨(R Z2850 u56 56),Z7180,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4788 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5334 u90 90) u93 93),Z926,Z926⟩,⟨(R (R Z2157 u46 46) u58 58),Z6719,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R (R Z7512 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),(R Z4896 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1352,(R Z5444 u100 100),Z1352,Z1352⟩,⟨Z2261,(R Z6835 u88 88),Z2261,Z2261⟩,⟨Z3642,(R Z7802 u119 119),Z3642,Z3642⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5020,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1605 u93 93),(R Z5592 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R Z5150 u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R Z5817 u112 112),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7219,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4813 u76 76) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5354 u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2194,Z6744,Z2194,Z2194⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z330 71),(R Z4925 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨Z2323,Z6866,Z2323,Z2323⟩,Z3707⟩,⟨⟨Z545,(R Z5063 u84 84),Z545,Z545⟩,⟨(R u65 Z1692 65),(R Z5663 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7078,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5197 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7262,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z160,(R (R Z4839 u76 76) u100 100),Z160,Z160⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5375 u90 90) u112 112),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2226,Z6765,Z2226,Z2226⟩,⟨Z3501,(R (R Z7690 u28 28) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4951 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1461,(R (R (R Z5525 u93 93) u100 100) u112 112),Z1461,Z1461⟩,⟨(R Z2396 u112 112),Z6895,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3756⟩,⟨⟨Z620,(R (R Z5088 u84 84) u93 93),Z620,Z620⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨Z2659,(R Z7124 u88 88),Z2659,Z2659⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z808 u112 112),(R Z5230 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3105 116),(R Z7353 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4667 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4735 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5250 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z7400 u88 88),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z166,(R (R Z4844 u76 76) u100 100),Z166,Z166⟩,⟨(R u7 Z1135 7),(R Z5382 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2234,Z6780,Z2234,Z2234⟩,⟨Z3512,(R Z7705 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z402 1),(R Z4959 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5532 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2412,Z6905,Z2412,Z2412⟩,Z3763⟩,⟨⟨(R Z646 u93 93),(R Z5101 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1756,(R Z5732 u112 112),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7133 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4758 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R (R Z5320 u90 90) u112 112),Z882,Z882⟩,⟨(R u121 Z2117 121),Z6642,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,(R Z7450 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z268,(R Z4871 u76 76),Z268,Z268⟩,⟨(R Z1206 u56 56),(R Z5406 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,Z6809,Z2250,Z2250⟩,⟨Z3577,(R Z7750 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨Z1579,(R (R Z5566 u93 93) u112 112),Z1579,Z1579⟩,⟨(R Z2450 u112 112),Z6964,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3835⟩,⟨⟨Z693,(R Z5126 u84 84),Z693,Z693⟩,⟨Z1790,Z5791,Z1790,Z1790⟩,⟨(R u57 Z2945 57),Z7195,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4793 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5341 u90 90),Z943,Z943⟩,⟨Z2171,Z6731,Z2171,Z2171⟩,⟨Z3384,(R Z7524 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4907 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),Z5464,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6844 u28 28),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3651⟩,⟨⟨Z515,Z5031,Z515,Z515⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5610 u112 112),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3883⟩,⟨⟨(R u7 Z723 7),(R Z5157 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7238 u28 28) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4818 u76 76) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5361 u90 90) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2209,Z6750,Z2209,Z2209⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R Z4937 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5512 u93 93),Z1388,Z1388⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,Z3715⟩,⟨⟨Z553,(R (R Z5075 u84 84) u90 90),Z553,Z553⟩,⟨(R u65 Z1701 65),(R (R Z5673 u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7091,Z2613,Z2613⟩,(R Z4012 u76 76)⟩,⟨⟨Z773,(R Z5202 u90 90),Z773,Z773⟩,⟨(R u104 Z1951 104),Z6030,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3055 121),Z7287,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4739 u76 76) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z6506 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4853 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5388 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,⟨Z3525,(R Z7727 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z421 65),(R Z4966 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5541 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2423,Z6918,Z2423,Z2423⟩,Z3782⟩,⟨⟨(R Z651 u93 93),(R (R Z5105 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1761 u100 100),(R Z5754 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z7146,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4770 u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5327 u90 90) u93 93),Z909,Z909⟩,⟨(R u121 Z2125 121),(R Z6698 u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z7470,Z3352,Z3352⟩⟩,⟨⟨Z289,(R Z4882 u76 76),Z289,Z289⟩,⟨(R u57 Z1248 57),(R (R Z5419 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6815,Z2254,Z2254⟩,⟨Z3610,(R (R Z7765 u28 28) u119 119),Z3610,Z3610⟩⟩,⟨⟨Z473,(R Z5000 u100 100),Z473,Z473⟩,⟨Z1588,(R Z5575 u93 93),Z1588,Z1588⟩,⟨Z2461,(R Z6993 u28 28),Z2461,Z2461⟩,Z3858⟩,⟨⟨(R Z702 u94 94),(R (R Z5133 u84 84) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5800 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4799 u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R (R Z5345 u90 90) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨Z3390,Z7548,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z322 71),(R Z4911 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z5474 u112 112),Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6853,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3663⟩,⟨⟨Z531,(R Z5040 u112 112),Z531,Z531⟩,⟨Z1659,(R Z5632 u112 112),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7061,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3973 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5172 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1897 u53 53),(R Z5842 u112 112),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3021 57),(R Z7245 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4824 u76 76) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5365 u90 90),Z1077,Z1077⟩,⟨Z2217,Z6755,Z2217,Z2217⟩,⟨Z3470,Z7608,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z340 7),(R Z4941 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5516 u93 93),Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3725⟩,⟨⟨Z561,(R (R Z5079 u84 84) u90 90),Z561,Z561⟩,⟨Z1712,(R Z5686 u100 100),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z7099,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4030 u76 76)⟩,⟨⟨Z780,(R Z5222 u93 93),Z780,Z780⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z7299,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5296 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6542 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7427,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4861 u76 76) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5392 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6795 u88 88),Z2242,Z2242⟩,⟨Z3548,(R Z7738 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z428 65),(R Z4971 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z5550 u93 93),Z1554,Z1554⟩,⟨Z2439,Z6928,Z2439,Z2439⟩,Z3792⟩,⟨⟨Z657,(R (R Z5109 u84 84) u93 93),Z657,Z657⟩,⟨Z1765,(R Z5768 u112 112),Z1765,Z1765⟩,⟨Z2842,Z7154,Z2842,Z2842⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4785 u76 76) u90 90) u93 93),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5331 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨Z3359,Z7497,Z3359,Z3359⟩⟩,⟨⟨Z295,(R (R Z4888 u76 76) u112 112),Z295,Z295⟩,⟨(R u30 Z1305 30),(R Z5426 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2258,(R (R Z6829 u28 28) u88 88),Z2258,Z2258⟩,⟨Z3633,Z7779,Z3633,Z3633⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5015,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),(R Z5587 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7038,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3862⟩,⟨⟨(R u7 Z707 7),(R Z5143 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1820,Z5809,Z1820,Z1820⟩,⟨(R u121 Z2956 121),Z7212,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4807 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5351 u90 90),Z976,Z976⟩,⟨Z2187,Z6740,Z2187,Z2187⟩,⟨Z3424,(R (R Z7578 u28 28) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z327 71),(R Z4921 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6862 u119 119),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3672⟩,⟨⟨(R Z541 u76 76),(R Z5060 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1674 1),Z5646,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7072 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z5194 u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1911 117),Z5958,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3031 57),(R Z7254 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z157,(R Z4833 u76 76),Z157,Z157⟩,⟨Z1108,(R Z5372 u90 90),Z1108,Z1108⟩,⟨Z2223,Z6760,Z2223,Z2223⟩,⟨Z3491,(R Z7639 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4946 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5522 u93 93) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3750⟩,⟨⟨Z599,(R (R Z5083 u84 84) u90 90),Z599,Z599⟩,⟨Z1726,(R (R Z5692 u100 100) u112 112),Z1726,Z1726⟩,⟨(R u116 Z2648 116),(R Z7107 u88 88),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4059 u90 90)⟩,⟨⟨Z798,(R Z5227 u93 93),Z798,Z798⟩,⟨Z1968,Z6206,Z1968,Z1968⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7309 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5316 u90 90),Z864,Z864⟩,⟨(R u57 Z2089 57),Z6614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7445 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4867 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,(R (R Z5398 u90 90) u112 112),Z1187,Z1187⟩,⟨Z2246,Z6799,Z2246,Z2246⟩,⟨Z3569,(R Z7744 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z440,(R Z4978 u93 93),Z440,Z440⟩,⟨Z1563,(R Z5554 u93 93),Z1563,Z1563⟩,⟨Z2444,Z6939,Z2444,Z2444⟩,Z3824⟩,⟨⟨Z682,(R Z5118 u84 84),Z682,Z682⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R Z2851 u53 53),Z7181,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4789 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R (R Z5335 u90 90) u93 93),Z928,Z928⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6720 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,(R Z7515 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z306 7),(R Z4897 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R Z5449 u100 100),Z1358,Z1358⟩,⟨Z2262,(R Z6839 u28 28),Z2262,Z2262⟩,⟨Z3644,(R Z7814 u119 119),Z3644,Z3644⟩⟩,⟨⟨Z493,Z5021,Z493,Z493⟩,⟨Z1606,(R Z5593 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z7044,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5151 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5818 u112 112),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2963 121),Z7220,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4814 u76 76) u93 93) u100 100),Z88,Z88⟩,⟨Z1023,(R (R Z5355 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2196,Z6745,Z2196,Z2196⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z331 71),Z4926,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨Z2326,(R Z6868 u119 119),Z2326,Z2326⟩,Z3708⟩,⟨⟨Z547,(R (R Z5066 u84 84) u112 112),Z547,Z547⟩,⟨(R u65 Z1694 65),(R (R Z5665 u100 100) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z7082,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z758,(R Z5198 u90 90),Z758,Z758⟩,⟨Z1931,(R Z5986 u88 88),Z1931,Z1931⟩,⟨(R u121 Z3045 121),Z7265,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z4840 u76 76) u100 100),Z161,Z161⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5376 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2228,Z6766,Z2228,Z2228⟩,⟨Z3503,(R (R Z7693 u28 28) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z387,(R Z4952 u93 93),Z387,Z387⟩,⟨(R Z1473 u61 61),(R (R Z5526 u93 93) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,Z3758⟩,⟨⟨Z621,(R Z5089 u84 84),Z621,Z621⟩,⟨Z1736,(R Z5710 u112 112),Z1736,Z1736⟩,⟨(R Z2665 u119 119),(R Z7128 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4082⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5233 u93 93),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u7 Z1992 7),(R Z6358 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),(R Z7354 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4670 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26260 ok26260)
